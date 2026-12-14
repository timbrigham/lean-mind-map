"""Axiom allow-list check for contributed arrows (and any other .lean files given).

Each file `<name>.lean` must have a metadata file `<name>.json` whose `theorem` field names the
arrow's theorem (see arrows/schema.json). The axioms of that theorem are computed, never read
from anything the arrow prints, in two steps:

  1. the arrow is compiled alone to an .olean with `lean` (LEAN_PATH must already point at a
     build of LeanMindMap and of the library the arrow imports). Whatever it prints is ignored;
     only a clean exit counts.
  2. the compiled program `lmm_axioms` (tools/LmmAxioms.lean) imports that .olean and runs
     `Lean.collectAxioms` on the named theorem. It does not run the arrow's code: it never
     enables initializers, so an `initialize` block in the arrow stays inert. First it sends
     every constant the arrow declares through the kernel again (`Lean.Kernel.Environment.replay`,
     on top of the arrow's own imports), so a declaration added with kernel checking switched
     off (`debug.skipKernelTC`) is rejected. A random nonce
     chosen after step 1 is passed to it and must come back on the one result line.
     Its location is `$LMM_AXIOMS_EXE`, else `.lake/build/bin/lmm_axioms` in this repository
     (build it with `lake build lmm_axioms`).

Every axiom in the list must be in the allow-list: `propext` and `Quot.sound`. An arrow that uses
`Classical.choice`, `sorryAx` or any other axiom fails, as does one that does not compile, one
with no metadata, and one whose named theorem does not exist.

Limit: this is a check on arrows that are also reviewed by a person, not a sandbox. Step 1 runs
the arrow's code (`#eval`, `initialize`, macros) with the runner's permissions, so a hostile arrow
could tamper with files on the runner, the measuring program included.

Exit codes: 0 every file passes; 1 a file failed (each failure printed); 2 cannot run.

Usage: python ci/check_axioms.py arrows/*.lean
"""

import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Quot.sound"}
MODULE = "LmmArrowUnderCheck"
HERE = os.path.dirname(os.path.abspath(__file__))


def exe_path():
    given = os.environ.get("LMM_AXIOMS_EXE")
    if given:
        return given
    base = os.path.join(HERE, "..", ".lake", "build", "bin", "lmm_axioms")
    return base + (".exe" if os.name == "nt" else "")


def axioms_of(arrow: str, theorem: str, exe: str):
    """Return (axiom names, None) or (None, why it could not be computed)."""
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copyfile(arrow, os.path.join(tmp, MODULE + ".lean"))
        env = dict(os.environ)
        env["LEAN_PATH"] = tmp + os.pathsep + env.get("LEAN_PATH", "")
        first = subprocess.run(
            ["lean", "--root=" + tmp, "-o", os.path.join(tmp, MODULE + ".olean"), os.path.join(tmp, MODULE + ".lean")],
            capture_output=True, text=True, encoding="utf-8", env=env)
        if first.returncode != 0:
            return None, f"lean exited {first.returncode}\n{(first.stdout + first.stderr).strip()}"
        nonce = secrets.token_hex(16)
        second = subprocess.run([exe, MODULE, theorem, nonce], capture_output=True, text=True,
                                encoding="utf-8", env=env)
        out = second.stdout + second.stderr
        lines = re.findall(r"^LMM-AXIOMS " + nonce + r" (\[[^\n]*\])$", second.stdout, re.M)
        if second.returncode != 0 or len(lines) != 1:
            return None, (f"could not compute the axioms of {theorem} (exit {second.returncode}, "
                          f"{len(lines)} result lines)\n{out.strip()}")
        try:
            names = json.loads(lines[0])
        except ValueError:
            return None, f"unreadable result line {lines[0]!r}"
        return set(names), None


def main() -> int:
    files = sys.argv[1:]
    if not files:
        print("nothing to check: no files given")
        return 2
    exe = exe_path()
    if not os.path.isfile(exe):
        print(f"cannot run: the measuring program {exe} does not exist (lake build lmm_axioms)")
        return 2
    failures = 0
    for f in files:
        meta = os.path.splitext(f)[0] + ".json"
        theorem = None
        if os.path.isfile(meta):
            try:
                with open(meta, encoding="utf-8") as fh:
                    theorem = json.load(fh).get("theorem")
            except (ValueError, AttributeError):
                theorem = None
        if not isinstance(theorem, str) or not theorem:
            print(f"FAIL {f}: no readable `theorem` field in the metadata file {meta}")
            failures += 1
            continue
        axioms, why = axioms_of(f, theorem, exe)
        if axioms is None:
            print(f"FAIL {f}: {why}")
            failures += 1
            continue
        extra = axioms - ALLOWED
        if extra:
            print(f"FAIL {f}: {theorem} uses {sorted(extra)} outside {sorted(ALLOWED)}")
            failures += 1
        else:
            print(f"ok   {f}: {theorem} uses {sorted(axioms) or 'no axioms'}")
    print(f"checked {len(files)} files, {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
