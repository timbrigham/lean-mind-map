"""End-to-end test of the edge cache: a module changed after its cache job was built.

A cache job's key is checked when a price reads it, against the price's own imports. Inside one
`lake build` nothing changes between job and price, so `LeanMindMapTest/CacheUse.lean` cannot
test what matters most: an imported module that changes after its job was built. This script
copies the fixture project `ci/cache-e2e/` to a temporary directory, gives it a lakefile that
requires this repository by path (written here: `ci/check_repo.py` allows no second lakefile in
the repository) and this repository's toolchain, and runs each change in turn:

  1. baseline: the price reads every module from the cache;
  2. a price importing one module more refuses the cache;
  3. a theorem added to a module, the project rebuilt but not the cache: refused; after
     `lake build MindMapCache`, read again;
  4. a module rebuilt by Lake to identical files: still read;
  5. a module-system module whose change leaves its `.olean` unchanged (the body of a
     non-exposed definition: it changes `.olean.private` and `.olean.server`): refused, and the
     price from live mining then finds the answer that the stale cache would miss;
  6. a module rebuilt by hand (`lean -o`), so its `.olean` is newer than Lake's hash file:
     refused;
  7. a compiled file touched without a change (newer than its hash file, same bytes): still
     read, since its stamp is then computed from its bytes;
  8. a KNOWN LIMIT, checked so that a change to it is noticed: an older compiled module copied
     back with its old modification times (as `cp -p` or a restored backup does) beside newer
     hash files. Lake does not rebuild it, and the cache is read although live mining now finds
     another answer.

Each step prints what it ran and saw; the last line is the summary. Usage:
  python ci/run_cache_e2e.py [--keep]     (--keep: leave the temporary project for inspection)
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIXTURE = os.path.join(REPO, "ci", "cache-e2e")

LAKEFILE = """name = "cache_e2e"

[[require]]
name = "LeanMindMap"
path = REPO

[[lean_lib]]
name = "Proj"

[[lean_lib]]
name = "MindMapCache"

[[lean_lib]]
name = "Extra"
"""


def run(cwd, *args, check=True):
    print("$ " + " ".join(args), flush=True)
    p = subprocess.run(list(args), cwd=cwd, capture_output=True, text=True, encoding="utf-8",
                       errors="replace")
    out = p.stdout + p.stderr
    if check and p.returncode != 0:
        print(out)
        raise SystemExit(f"FAIL: `{' '.join(args)}` exited {p.returncode}")
    return out


def price(cwd, file):
    """The cache counts and the upper bounds' labels of the JSON price in `file`."""
    out = run(cwd, "lake", "env", "lean", file)
    js = [l for l in out.splitlines() if l.lstrip().startswith("{")]
    if not js:
        print(out)
        raise SystemExit(f"FAIL: no JSON price in the output of {file}")
    j = json.loads(js[-1])
    c = j.get("edge_cache", {})
    upper = [(u.get("principle"), u.get("chain")) for u in j.get("upper_bounds", [])]
    got = (c.get("modules_read", 0), c.get("modules_refused", 0), upper)
    print(f"  read {got[0]}, refused {got[1]}, upper bounds {got[2]}", flush=True)
    return got


def append(path, text):
    with open(path, "a", encoding="utf-8", newline="\n") as f:
        f.write(text)


def replace(path, old, new):
    with open(path, encoding="utf-8") as f:
        s = f.read()
    assert s.count(old) == 1, (path, old)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(s.replace(old, new))


def main():
    keep = "--keep" in sys.argv
    tmp = tempfile.mkdtemp(prefix="lmm-cache-e2e-")
    proj = os.path.join(tmp, "proj")
    shutil.copytree(FIXTURE, proj)
    with open(os.path.join(proj, "lakefile.toml"), "w", encoding="utf-8", newline="\n") as f:
        f.write(LAKEFILE.replace("REPO", json.dumps(REPO.replace("\\", "/"))))
    shutil.copy(os.path.join(REPO, "lean-toolchain"), proj)
    passed = []

    def expect(step, cond, what):
        if not cond:
            raise SystemExit(f"FAIL {step}: {what}")
        print(f"PASS {step}: {what}", flush=True)
        passed.append(step)

    try:
        print(f"== project in {proj}")
        run(proj, "lake", "build", "Proj", "Extra")
        print(run(proj, "lake", "exe", "mindmap-cache", "--target", "2", "Proj").strip())
        run(proj, "lake", "build", "MindMapCache")
        n = len([f for f in os.listdir(os.path.join(proj, "Proj"))]) + 1  # modules incl. root

        print("== 1. baseline")
        r = price(proj, "Price.lean")
        expect("1", r[0] == n and r[1] == 0, f"all {n} modules read from the cache")

        print("== 2. a price importing one module more")
        r = price(proj, "PriceExtra.lean")
        expect("2", r[0] == 0 and r[1] == n, f"all {n} entries refused")

        print("== 3. a theorem added to Proj/A.lean; only the project rebuilt")
        a = os.path.join(proj, "Proj", "A.lean")
        with open(a, encoding="utf-8") as f:
            a_orig = f.read()
        append(a, "theorem a_extra : 3 = 3 := rfl\n")
        run(proj, "lake", "build", "Proj")
        r = price(proj, "Price.lean")
        expect("3a", r[0] == 0 and r[1] == n, f"all {n} entries refused (one key for all)")
        run(proj, "lake", "build", "MindMapCache")
        r = price(proj, "Price.lean")
        expect("3b", r[0] == n and r[1] == 0, "read again after `lake build MindMapCache`")

        print("== 4. Proj/B rebuilt by Lake to identical files (its .olean deleted first)")
        olean_b = os.path.join(proj, ".lake", "build", "lib", "lean", "Proj", "B.olean")
        before = os.path.getmtime(olean_b)
        os.remove(olean_b)
        time.sleep(1.1)
        out = run(proj, "lake", "build", "Proj")
        after = os.path.getmtime(olean_b)
        print(f"  B.olean rewritten: {after > before}")
        r = price(proj, "Price.lean")
        expect("4", after > before and r[0] == n and r[1] == 0,
               "B.olean rewritten with the same content, and the cache still read")

        print("== 5. the body of a non-exposed definition changed in module-system Proj/M.lean")
        m = os.path.join(proj, "Proj", "M.lean")
        lib = os.path.join(proj, ".lake", "build", "lib", "lean", "Proj")

        def read(f):
            with open(os.path.join(lib, f), encoding="utf-8") as h:
                return h.read().strip()
        parts = ("M.olean.hash", "M.olean.server.hash", "M.olean.private.hash")
        hashes0 = tuple(read(p) for p in parts)
        replace(m, "public def D : Prop := True", "public def D : Prop := ∀ p : Prop, p ∨ ¬ p ∨ False")
        run(proj, "lake", "build", "Proj")
        hashes1 = tuple(read(p) for p in parts)
        for p, h0, h1 in zip(parts, hashes0, hashes1):
            print(f"  {p} {h0} -> {h1}")
        expect("5a", hashes0[0] == hashes1[0] and hashes0[2] != hashes1[2],
               "M.olean unchanged, M.olean.private changed")
        r = price(proj, "Price.lean")
        expect("5b", r[1] > 0 and ("LEM", ["dOfLem"]) in r[2],
               "refused, and live mining finds the upper bound LEM through dOfLem")

        print("== 6. Proj/A rebuilt by hand with `lean -o` (its .olean newer than Lake's hash)")
        run(proj, "lake", "build", "MindMapCache")
        r = price(proj, "Price.lean")
        expect("6a", r[0] == n and r[1] == 0, "baseline before the hand rebuild: all read")
        with open(a, "w", encoding="utf-8", newline="\n") as f:
            f.write(a_orig + "theorem a_by_hand : 4 = 4 := rfl\n")
        time.sleep(1.1)
        olean_a = os.path.join(lib, "A.olean")
        run(proj, "lake", "env", "lean", os.path.join("Proj", "A.lean"), "-o", olean_a)
        r = price(proj, "Price.lean")
        expect("6b", r[1] > 0, "the hand-rebuilt module refused")

        print("== 7. Proj/B.olean touched without a change")
        with open(a, "w", encoding="utf-8", newline="\n") as f:
            f.write(a_orig)
        run(proj, "lake", "build", "Proj", "MindMapCache")
        r = price(proj, "Price.lean")
        expect("7a", r[0] == n and r[1] == 0, "baseline: all read")
        later = time.time() + 5
        os.utime(olean_b, (later, later))
        r = price(proj, "Price.lean")
        expect("7b", r[0] == n and r[1] == 0, "touched without a change: still all read")

        print("== 8. KNOWN LIMIT: an older Proj/M copied back with its old times")
        # M is at the version of step 5 (D the LEM-like statement); keep its parts, times kept
        save = os.path.join(tmp, "saved")
        os.makedirs(save)
        mparts = ("M.olean", "M.olean.server", "M.olean.private")
        for p in mparts:
            shutil.copy2(os.path.join(lib, p), os.path.join(save, p))
        replace(m, "public def D : Prop := ∀ p : Prop, p ∨ ¬ p ∨ False", "public def D : Prop := True")
        time.sleep(1.1)
        run(proj, "lake", "build", "Proj", "MindMapCache")
        r = price(proj, "Price.lean")
        expect("8a", r[0] == n and r[2] == [], "D := True built and cached: all read, no bound")
        for p in mparts:
            shutil.copy2(os.path.join(save, p), os.path.join(lib, p))
        run(proj, "lake", "build", "Proj", "MindMapCache")

        def same(p):
            with open(os.path.join(save, p), "rb") as f1, open(os.path.join(lib, p), "rb") as f2:
                return f1.read() == f2.read()
        expect("8b", all(same(p) for p in mparts),
               "the old M parts copied back stay: Lake does not rebuild them")
        r = price(proj, "Price.lean")
        live = price(proj, "PriceLive.lean")
        expect("8c", r[0] == n and r[2] == [] and ("LEM", ["dOfLem"]) in live[2],
               "the cache is read (no bound) while live mining finds LEM through dOfLem")
    finally:
        if keep:
            print(f"kept {tmp}")
        else:
            shutil.rmtree(tmp, ignore_errors=True)
    print(f"summary: edge-cache end-to-end, {len(passed)} checks passed ({', '.join(passed)})")


if __name__ == "__main__":
    main()
