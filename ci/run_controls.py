"""Mutation controls: prove that each gate can go red.

For each control in ci/controls/defects.py, copy the repository (without the build output, the
generated top-level graph folder, the version-control folder and caches) into a temporary folder,
plant one defect, run the checker on the copy, and require the expected exit code: exactly 1 for
a "red" control, 2 for an "exit2" control (the checker could not run), 0 for a "green" control,
including the positive controls that an unmodified copy passes. A checker that could not run
exits 2, which never counts as red. A control that names the planted file also requires the
checker's output to name it: for check_repo a finding line for that file carrying the finding
code, for check_content the string the plant returned.

Exit codes: 0 every control behaved as required; 1 a control did not, or none ran.

A control's checker may carry flags after the script name (`check_repo.py --ci`).

Usage: python ci/run_controls.py [repo-root]
"""

import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ANYWHERE = {".g" + "it", "__pycache__", ".pytest_cache", "node_modules"}
TOP_ONLY = {".lake", "graph"}


def load_controls():
    spec = importlib.util.spec_from_file_location("defects", os.path.join(HERE, "controls", "defects.py"))
    mod = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(mod)
    return mod.CONTROLS


def main() -> int:
    root = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(HERE))

    def ignore(directory, names):
        skip = set(ANYWHERE)
        if os.path.abspath(directory) == root:
            skip |= TOP_ONLY
        return [n for n in names if n in skip]

    controls = load_controls()
    bad = 0
    ran = 0
    for name, checker, plant, expect, file, code in controls:
        with tempfile.TemporaryDirectory() as tmp:
            copy = os.path.join(tmp, "repo")
            shutil.copytree(root, copy, ignore=ignore)
            needle = plant(copy)
            script, *flags = checker.split()
            r = subprocess.run([sys.executable, os.path.join(HERE, script), *flags, copy],
                               capture_output=True, text=True, encoding="utf-8")
        ran += 1
        want = {"red": 1, "green": 0, "exit2": 2}[expect]
        last = (r.stdout.strip().splitlines() or [""])[-1]
        named = True
        what = ""
        if code:
            named = any(ln.startswith(file) and f"[{code}]" in ln for ln in r.stdout.splitlines())
            what = f"a [{code}] finding for {file}"
        elif needle:
            named = needle in r.stdout
            what = f"the planted file {needle}"
        if r.returncode != want:
            bad += 1
            how = "stayed green" if want != 0 and r.returncode == 0 else f"exit {r.returncode}"
            print(f"CONTROL {name}: FAILED: {how} (wanted exit {want}); last output: {last}")
            if r.stderr.strip():
                print(r.stderr.strip())
        elif not named:
            bad += 1
            print(f"CONTROL {name}: FAILED: exit {r.returncode} but the output has no mention of {what}")
        else:
            verdict = {"red": "red as required", "green": "green as required",
                       "exit2": "could not run, as required"}[expect]
            print(f"CONTROL {name}: {verdict}")
    print(f"run_controls: {ran} controls, {bad} failed")
    return 1 if bad or not ran else 0


if __name__ == "__main__":
    sys.exit(main())
