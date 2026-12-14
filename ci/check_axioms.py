"""Axiom allow-list check for contributed arrows (and any other .lean files given).

Each file must end in `#print axioms <theorem>`. The file is compiled with `lean` (LEAN_PATH
must already point at a build of LeanMindMap and of the library the file imports), and every
axiom Lean reports must be in the allow-list: `propext` and `Quot.sound`. An arrow that uses
`Classical.choice`, `sorryAx` or any other axiom fails, as does a file that compiles with an
error or prints no axiom report at all (silence is never a pass).

Exit codes: 0 every file passes; 1 a file failed (each failure printed); 2 nothing to check.

Usage: python ci/check_axioms.py arrows/*.lean
"""

import re
import subprocess
import sys

ALLOWED = {"propext", "Quot.sound"}
DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NONE = re.compile(r"'([^']+)' does not depend on any axioms")


def main() -> int:
    files = sys.argv[1:]
    if not files:
        print("nothing to check: no files given")
        return 2
    failures = 0
    for f in files:
        r = subprocess.run(["lean", f], capture_output=True, text=True, encoding="utf-8")
        out = r.stdout + r.stderr
        reports = [(m.group(1), {a.strip() for a in m.group(2).split(",") if a.strip()})
                   for m in DEPENDS.finditer(out)]
        reports += [(m.group(1), set()) for m in NONE.finditer(out)]
        if r.returncode != 0:
            print(f"FAIL {f}: lean exited {r.returncode}\n{out.strip()}")
            failures += 1
        elif not reports:
            print(f"FAIL {f}: no `#print axioms` report in the output")
            failures += 1
        else:
            for name, axioms in reports:
                extra = axioms - ALLOWED
                if extra:
                    print(f"FAIL {f}: {name} uses {sorted(extra)} outside {sorted(ALLOWED)}")
                    failures += 1
                else:
                    print(f"ok   {f}: {name} uses {sorted(axioms) or 'no axioms'}")
    print(f"checked {len(files)} files, {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
