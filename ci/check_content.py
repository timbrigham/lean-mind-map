"""Content checks for the fact folders, run by CI before anything is built.

Every fact lives in its own file, named by the content hash of the file, so that two
contributions can never collide on a name and merges never conflict. This script checks that
the names still match the bytes, that every JSON file parses and matches its folder's schema,
and that every arrow has both halves (`<hash>.lean` and `<hash>.json`). Each of arrows/,
separations/, misses/, priorart/ and scans/ must hold at least one entry: an empty folder fails.

Exit codes: 0 all checks pass; 1 a check failed (each failure is printed); 2 the script could
not run (missing folder, schema or the `jsonschema` package).

Usage: python ci/check_content.py [repo-root]
"""

import hashlib
import json
import pathlib
import sys


def h16(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()[:16]


def main() -> int:
    root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
    try:
        import jsonschema
    except ImportError:
        print("cannot run: the jsonschema package is not installed (pip install jsonschema)")
        return 2

    failures: list[str] = []
    checked = 0

    # arrows/: <hash>.lean named by its own SHA-256, with a matching <hash>.json.
    arrows = root / "arrows"
    if not arrows.is_dir():
        print(f"cannot run: {arrows} is missing")
        return 2
    leans = sorted(arrows.glob("*.lean"))
    for f in leans:
        checked += 1
        want = h16(f)
        if f.stem != want:
            failures.append(f"arrows/{f.name}: name does not match content hash {want}")
        meta = f.with_suffix(".json")
        if not meta.exists():
            failures.append(f"arrows/{f.name}: no metadata file {meta.name}")
            continue
        try:
            m = json.loads(meta.read_text(encoding="utf-8"))
        except ValueError as e:
            failures.append(f"arrows/{meta.name}: not valid JSON ({e})")
            continue
        if m.get("hash") != f.stem:
            failures.append(f"arrows/{meta.name}: field hash={m.get('hash')!r}, file is {f.stem}")
    for meta in sorted(arrows.glob("*.json")):
        if meta.name == "schema.json":
            continue
        if not meta.with_suffix(".lean").exists():
            failures.append(f"arrows/{meta.name}: no matching .lean file")

    # arrows/, separations/, misses/, priorart/ and scans/: every entry validates against the folder's
    # schema. A folder without a schema cannot be checked, which is exit 2, never a silent pass.
    # Separation, miss, prior-art and scan entries are named by the hash of their own bytes; an arrow's
    # .json is named by the hash of its .lean, which the block above checks.
    for folder, hashed in (("arrows", False), ("separations", True), ("misses", True),
                           ("priorart", True), ("scans", True)):
        d = root / folder
        schema_path = d / "schema.json"
        if not schema_path.exists():
            print(f"cannot run: {schema_path} is missing")
            return 2
        schema = json.loads(schema_path.read_text(encoding="utf-8"))
        validator = jsonschema.Draft202012Validator(schema)
        entries = [f for f in sorted(d.glob("*.json")) if f.name != "schema.json"]
        # A floor per folder: zero entries in one folder is never a pass, whatever the others hold.
        if not entries:
            failures.append(f"{folder}/: no entries (each folder must hold at least one)")
        for f in entries:
            checked += 1
            try:
                entry = json.loads(f.read_text(encoding="utf-8"))
            except ValueError as e:
                failures.append(f"{folder}/{f.name}: not valid JSON ({e})")
                continue
            for err in validator.iter_errors(entry):
                failures.append(f"{folder}/{f.name}: {err.message}")
            if hashed and f.stem != h16(f):
                failures.append(f"{folder}/{f.name}: name does not match content hash {h16(f)}")

    if not leans:
        failures.append("arrows/: no .lean files (each folder must hold at least one entry)")

    for line in failures:
        print("FAIL", line)
    print(f"checked {checked} files, {len(failures)} failures")
    return 1 if failures or checked == 0 else 0


if __name__ == "__main__":
    sys.exit(main())
