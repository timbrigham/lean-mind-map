"""Planted defects for ci/run_controls.py.

Each control is (name, checker, plant, expect, file, code). `plant(root)` damages a COPY of the
repository at `root`, and may return a string that the checker's output must then contain (for a
check_content control, the path of the planted file). `expect` is "red" (the checker must exit 1),\n"green" (exit 0) or "exit2" (exit 2, the checker could not run). For a check_repo control that is
red, `file` and `code` name the planted file and the finding code, and the output must contain a
finding line for that file carrying that code. Strings that a gate looks for are built by
concatenation, so this file does not trip the gate it controls.
"""

import hashlib
import json
import os
import shutil

CHECK_REPO = "check_repo.py"
CHECK_REPO_CI = "check_repo.py --ci"
CHECK_CONTENT = "check_content.py"

LEAN = "LeanMindMap/Arrows.lean"
GRAPH_LEAN = "LeanMindMapTest/graph/Principles.lean"
MD = "AGENTS.md"
SEP = "separations"


def _read(root, rel):
    with open(os.path.join(root, rel), "rb") as f:
        return f.read()


def _write(root, rel, data):
    with open(os.path.join(root, rel), "wb") as f:
        f.write(data)


def _append(rel, line):
    def plant(root):
        data = _read(root, rel)
        if not data.endswith(b"\n"):
            data += b"\n"
        _write(root, rel, data + line.encode("utf-8") + b"\n")
    return plant


def _entries(root, folder, suffix):
    d = os.path.join(root, folder)
    return sorted(n for n in os.listdir(d) if n.endswith(suffix) and n != "schema.json")


def _dump(entry):
    return (json.dumps(entry, indent=2) + "\n").encode("utf-8")


def _hash16(data):
    return hashlib.sha256(data).hexdigest()[:16]


# ---- check_repo: encoding and text ----

def crlf(root):
    _write(root, MD, _read(root, MD).replace(b"\n", b"\r\n", 1))


def crlf_ps1(root):
    rel = "LeanMindMapTest/golden/run-slice.ps1"
    _write(root, rel, _read(root, rel).replace(b"\r\n", b"\n").replace(b"\n", b"\r\n"))


def crlf_arrow(root):
    rel = "arrows/" + _entries(root, "arrows", ".lean")[0]
    _write(root, rel, _read(root, rel).replace(b"\n", b"\r\n", 1))


def bom(root):
    _write(root, MD, b"\xef\xbb\xbf" + _read(root, MD))


def no_final_newline(root):
    _write(root, MD, _read(root, MD).rstrip(b"\n") + b" x")


def bad_utf8(root):
    _write(root, MD, _read(root, MD) + b"\xff\xfe\n")


def plant_extensionless(root):
    _append("lean-toolchain", "<" * 7 + " HEAD")(root)


def comments_and_strings_only(root):
    lines = [
        "-- sorry admit native_decide",
        "/- sorry /- nested admit -/ native_decide -/",
        'def plantedControlString : String := "sorry native_decide axiom x"',
        'def plantedInterpolation : String := s!"sorry {1 + 1} native_decide"',
    ]
    _append(LEAN, "\n".join(lines))(root)


# ---- check_content ----

def wrong_hash_name(folder):
    def plant(root):
        name = _entries(root, folder, ".json")[0]
        data = _read(root, f"{folder}/{name}")
        os.remove(os.path.join(root, folder, name))
        _write(root, f"{folder}/0000000000000000.json", data)
        return f"{folder}/0000000000000000.json"
    return plant


def rehash_json(folder, mutate):
    """Edit the first entry of `folder`, then rename it to the hash of its new bytes, so that only
    the schema, never the name check, can object."""
    def plant(root):
        name = _entries(root, folder, ".json")[0]
        entry = json.loads(_read(root, f"{folder}/{name}").decode("utf-8"))
        mutate(entry)
        data = _dump(entry)
        os.remove(os.path.join(root, folder, name))
        new = f"{folder}/{_hash16(data)}.json"
        _write(root, new, data)
        return new
    return plant


def unparseable(folder):
    def plant(root):
        data = b"{ not json\n"
        new = f"{folder}/{_hash16(data)}.json"
        _write(root, new, data)
        return new
    return plant


def arrow_metadata_unparseable(root):
    name = _entries(root, "arrows", ".json")[0]
    _write(root, f"arrows/{name}", b"{ not json\n")
    return f"arrows/{name}"


def arrow_lean_edited(root):
    name = _entries(root, "arrows", ".lean")[0]
    _write(root, f"arrows/{name}", _read(root, f"arrows/{name}") + b"\n")
    return f"arrows/{name}"


def arrow_without_metadata(root):
    name = _entries(root, "arrows", ".json")[0]
    os.remove(os.path.join(root, "arrows", name))
    return f"arrows/{name[:-5]}.lean"


def arrow_metadata_without_lean(root):
    name = _entries(root, "arrows", ".lean")[0]
    os.remove(os.path.join(root, "arrows", name))
    return f"arrows/{name[:-5]}.json"


def arrow_metadata_wrong_hash_field(root):
    name = _entries(root, "arrows", ".json")[0]
    entry = json.loads(_read(root, f"arrows/{name}").decode("utf-8"))
    entry["hash"] = "0" * 16
    _write(root, f"arrows/{name}", _dump(entry))
    return f"arrows/{name}"


def arrow_metadata_extra_property(root):
    name = _entries(root, "arrows", ".json")[0]
    entry = json.loads(_read(root, f"arrows/{name}").decode("utf-8"))
    entry["planted_extra_property"] = 1
    _write(root, f"arrows/{name}", _dump(entry))
    return f"arrows/{name}"


def empty_folder(folder):
    def plant(root):
        for name in _entries(root, folder, ".json"):
            os.remove(os.path.join(root, folder, name))
        return f"{folder}/: no entries"
    return plant


def empty_arrows(root):
    for name in _entries(root, "arrows", ".json") + _entries(root, "arrows", ".lean"):
        os.remove(os.path.join(root, "arrows", name))
    return "arrows/: no entries"


def missing_folder(folder):
    def plant(root):
        shutil.rmtree(os.path.join(root, folder))
        return f"{folder}"
    return plant


def missing_schema(folder):
    def plant(root):
        os.remove(os.path.join(root, folder, "schema.json"))
        return f"{folder}"
    return plant


def _replace(rel, old, new):
    def plant(root):
        data = _read(root, rel)
        assert old in data
        _write(root, rel, data.replace(old, new, 1))
    return plant


def raw_string_hides_hole(root):
    """`r"\"` ends at its second quote, so the lines after it are code; a scan that reads `\"` as an
    escape blanks them up to the quote in the trailing comment."""
    _append(LEAN, 'def plantedRaw : String := r"\\"\n'
                  "theorem planted_control : True := " + "sor" + "ry\n-- \"")(root)


def raw_hash_string_hides_hole(root):
    _append(LEAN, 'def plantedRaw : String := r#"a" b"#\n'
                  "theorem planted_control : True := " + "sor" + "ry\n-- \"#")(root)


def slash_dash_slash_dash_hides_hole(root):
    """Lean closes `/-/- -/` at its only `-/`: the character after `/-` is consumed first."""
    _append(LEAN, "/-/- -/\ntheorem planted_control : True := " + "sor" + "ry\n-- -/")(root)


def doc_opener_comment_only(root):
    """`/--/` does not close: hole words inside the comment that it opens are not code."""
    _append(LEAN, "/--/\nax" + "iom planted_control : False\n-/")(root)


def comments_and_raw_strings(root):
    doc_opener_comment_only(root)
    raw_strings_only(root)


def raw_strings_only(root):
    _append(LEAN, 'def plantedRaw1 : String := r"sor' + 'ry axiom"\n'
                  'def plantedRaw2 : String := r#"sor' + 'ry " axiom"#')(root)


def manifest_with_package(root):
    data = _read(root, "lake-manifest.json")
    assert b'"packages": []' in data
    pkg = b'"packages": [{"type": "path", "name": "dep", "dir": "vendor/dep", "manifestFile": "lake-manifest.json", "inherited": false, "configFile": "lakefile.toml"}]'
    _write(root, "lake-manifest.json", data.replace(b'"packages": []', pkg, 1))


def vendored_require(root):
    os.makedirs(os.path.join(root, "vendor", "dep"), exist_ok=True)
    _write(root, "vendor/dep/lakefile.toml",
           b'name = "dep"\n\n[[require]]\nname = "other"\npath = "../other"\n')


def vendored_plain(root):
    os.makedirs(os.path.join(root, "vendor", "dep"), exist_ok=True)
    _write(root, "vendor/dep/lakefile.toml", b'name = "dep"\n')


def committed_build(root):
    os.makedirs(os.path.join(root, ".lake", "build", "lib", "lean"), exist_ok=True)
    _write(root, ".lake/build/lib/lean/x.olean", b"olean")


def committed_empty_build(root):
    os.makedirs(os.path.join(root, ".lake"), exist_ok=True)


def no_refusal_in_a_job(root):
    data = _read(root, ".github/workflows/ci.yml").decode("utf-8")
    kept = [ln for ln in data.split("\n") if "test ! -e repo/.lake" not in ln]
    assert len(kept) < len(data.split("\n"))
    _write(root, ".github/workflows/ci.yml", "\n".join(kept).encode("utf-8"))


def lakefile_lean(root):
    os.makedirs(os.path.join(root, "vendor", "dep"), exist_ok=True)
    _write(root, "vendor/dep/lakefile.lean", b"import Lake\n")


def _lean_hole(label, line, rel=LEAN):
    return (label, CHECK_REPO, _append(rel, line), "red", rel, "hole")


CONTROLS = [
    ("positive: unmodified copy passes check_repo", CHECK_REPO, lambda root: None, "green", None, None),
    ("positive: unmodified copy passes check_content", CHECK_CONTENT, lambda root: None, "green", None, None),
    ("positive: a CRLF .ps1 stays green (.gitattributes declares eol=crlf)", CHECK_REPO, crlf_ps1, "green", None, None),
    ("positive: hole words in comments, string text and non-Lean prose stay green",
     CHECK_REPO, comments_and_strings_only, "green", None, None),
    ("CRLF line in a file not declared crlf", CHECK_REPO, crlf, "red", MD, "enc"),
    ("CRLF line in an arrow (only its final newline is exempt)", CHECK_REPO, crlf_arrow, "red", "arrows/", "enc"),
    ("byte-order mark", CHECK_REPO, bom, "red", MD, "enc"),
    ("missing final newline", CHECK_REPO, no_final_newline, "red", MD, "enc"),
    ("invalid UTF-8", CHECK_REPO, bad_utf8, "red", MD, "enc"),
    ("conflict marker", CHECK_REPO, _append(MD, "<" * 7 + " HEAD"), "red", MD, "marker"),
    ("finding in an extensionless file", CHECK_REPO, plant_extensionless, "red", "lean-toolchain", "marker"),
    ("private path", CHECK_REPO, _append(MD, "see ." + "claude-local/notes"), "red", MD, "leak"),
    ("private path, Linux home folder", CHECK_REPO, _append(MD, "see /" + "home/someone/x"), "red", MD, "leak"),
    ("private path, macOS home folder", CHECK_REPO, _append(MD, "see /" + "Users/someone/x"), "red", MD, "leak"),
    ("private identifier App" + "Data", CHECK_REPO, _append(MD, "see App" + "Data here"), "red", MD, "leak"),
    ("e-mail address", CHECK_REPO, _append(MD, "mail someone" + "@" + "example.org"), "red", MD, "leak"),
    ("broken relative link", CHECK_REPO,
     _append("README.md", "See [nothing](no/such/file.md) here."), "red", "README.md", "link"),
    ("broken reference-style link definition", CHECK_REPO,
     _append("README.md", "[ref]: no/such/file.md"), "red", "README.md", "link"),
    ("positive: a `/--/` doc-comment opener and raw strings hide hole words, as Lean reads them",
     CHECK_REPO, comments_and_raw_strings, "green", None, None),
    ("a hole after a `/-/- -/` comment, which Lean closes at its only `-/`",
     CHECK_REPO, slash_dash_slash_dash_hides_hole, "red", LEAN, "hole"),
    ("a hole after a raw string `r\"...\"` that ends at a backslash-quote",
     CHECK_REPO, raw_string_hides_hole, "red", LEAN, "hole"),
    ("a hole after a raw string `r#\"...\"#` that contains a quote",
     CHECK_REPO, raw_hash_string_hides_hole, "red", LEAN, "hole"),
    ("a package in lake-manifest.json", CHECK_REPO, manifest_with_package, "red", "lake-manifest.json", "deps"),
    ("a [[require]] in the lakefile", CHECK_REPO,
     _append("lakefile.toml", '[[require]]\nname = "dep"\npath = "vendor/dep"'), "red", "lakefile.toml", "deps"),
    ("a [[require]] in a vendored lakefile.toml", CHECK_REPO, vendored_require, "red",
     "vendor/dep/lakefile.toml", "deps"),
    ("a lakefile.lean in a vendored folder", CHECK_REPO, lakefile_lean, "red",
     "vendor/dep/lakefile.lean", "deps"),
    ("leanLibDir set in the lakefile", CHECK_REPO,
     _append("lakefile.toml", 'leanLibDir = "lib/lean"'), "red", "lakefile.toml", "deps"),
    ("buildDir set in the lakefile", CHECK_REPO,
     _append("lakefile.toml", 'buildDir = "out"'), "red", "lakefile.toml", "deps"),
    ("packagesDir set in the lakefile", CHECK_REPO,
     _append("lakefile.toml", 'packagesDir = "pkgs"'), "red", "lakefile.toml", "deps"),
    ("srcDir moved on a library: the coverage walk would check decoys", CHECK_REPO,
     _replace("lakefile.toml", b'name = "LeanMindMap"\n\n# The measuring',
              b'name = "LeanMindMap"\nsrcDir = "decoy"\n\n# The measuring'),
     "red", "lakefile.toml", "deps"),
    ("roots changed on a library", CHECK_REPO,
     _replace("lakefile.toml", b'name = "LeanMindMap"\n\n# The measuring',
              b'name = "LeanMindMap"\nroots = ["Decoy"]\n\n# The measuring'),
     "red", "lakefile.toml", "deps"),
    ("globs changed on a library", CHECK_REPO,
     _replace("lakefile.toml", b'name = "LeanMindMap"\n\n# The measuring',
              b'name = "LeanMindMap"\nglobs = ["Decoy.+"]\n\n# The measuring'),
     "red", "lakefile.toml", "deps"),
    ("srcDir of the measuring program changed", CHECK_REPO,
     _replace("lakefile.toml", b'srcDir = "tools"', b'srcDir = "decoy"'), "red", "lakefile.toml", "deps"),
    ("a second package: a lakefile.toml outside the root", CHECK_REPO, vendored_plain, "red",
     "vendor/dep/lakefile.toml", "deps"),
    ("positive: a clean tree passes check_repo --ci", CHECK_REPO_CI, lambda root: None, "green", "", ""),
    ("a committed .lake/build/lib/lean/x.olean under --ci", CHECK_REPO_CI, committed_build, "red",
     ".lake/build/lib/lean/x.olean", "build"),
    ("a committed but empty .lake folder under --ci", CHECK_REPO_CI, committed_empty_build, "red",
     ".lake", "build"),
    ("a job that runs lake without the .lake refusal step", CHECK_REPO, no_refusal_in_a_job, "red",
     ".github/workflows/ci.yml", "ci"),
    ("lake update without --keep-toolchain",
     CHECK_REPO, _replace(".github/workflows/ci.yml", b"lake update --keep-toolchain", b"lake update"),
     "red", ".github/workflows/ci.yml", "ci"),
    _lean_hole("skipKernelTC switched on", "set_option debug.skip" + "KernelTC true"),
    _lean_hole("sorry in LeanMindMap", "theorem planted_control : True := " + "sor" + "ry"),
    _lean_hole("sorry in LeanMindMapTest/graph (only the top-level graph folder is skipped)",
               "theorem planted_control : True := " + "sor" + "ry", GRAPH_LEAN),
    _lean_hole("sorry with its warning switched off, in the root test file",
               "set_option warn." + "sor" + "ry false in theorem planted_control : False := " + "sor" + "ry",
               "LeanMindMapTest.lean"),
    _lean_hole("axiom in the root test file", "ax" + "iom planted_control : False", "LeanMindMapTest.lean"),
    _lean_hole("axiom in the root core file", "ax" + "iom planted_control : False", "LeanMindMap.lean"),
    _lean_hole("sorry inside a string interpolation", 'def planted_control : String := s!"{(sor' + 'ry : Nat)}"'),
    _lean_hole("admit in LeanMindMap", "theorem planted_control : True := by ad" + "mit"),
    _lean_hole("axiom declaration in LeanMindMap", "ax" + "iom planted_control : False"),
    _lean_hole("indented axiom in LeanMindMap", "  ax" + "iom planted_control : False"),
    _lean_hole("axiom after a doc comment in LeanMindMap", "/-- doc -/ ax" + "iom planted_control : False"),
    _lean_hole("axiom after set_option ... in", "set_option maxHeartbeats 1 in ax" + "iom planted_control : False"),
    _lean_hole("noncomputable axiom in LeanMindMap", "noncomputable ax" + "iom planted_control : False"),
    _lean_hole("native_decide in LeanMindMap", "theorem planted_control : True := by native" + "_decide"),
    _lean_hole("decide +native in LeanMindMap", "theorem planted_control : True := by decide +native"),
    _lean_hole("implemented_by in LeanMindMap", "@[implemented" + "_by foo] def planted_control := 0"),
    _lean_hole("implemented_by after a nested bracket",
               "@[specialize #[1], implemented" + "_by foo] def planted_control := 0"),
    _lean_hole("extern in LeanMindMap", "@[ex" + "tern \"c\"] def planted_control := 0"),
    _lean_hole("attribute [extern] in LeanMindMap", "attribute [ex" + "tern \"c\"] planted_control"),
    _lean_hole("attribute [implemented_by] in LeanMindMap", "attribute [implemented" + "_by foo] planted_control"),
    ("separations file under a wrong hash", CHECK_CONTENT, wrong_hash_name(SEP), "red", None, None),
    ("separations file with an extra property", CHECK_CONTENT,
     rehash_json(SEP, lambda e: e.update(planted_extra_property=1)), "red", None, None),
    ("separations file that is not JSON", CHECK_CONTENT, unparseable(SEP), "red", None, None),
    ("misses file under a wrong hash", CHECK_CONTENT, wrong_hash_name("misses"), "red", None, None),
    ("misses file with an extra property", CHECK_CONTENT,
     rehash_json("misses", lambda e: e.update(planted_extra_property=1)), "red", None, None),
    ("misses file that is not JSON", CHECK_CONTENT, unparseable("misses"), "red", None, None),
    ("priorart file under a wrong hash", CHECK_CONTENT, wrong_hash_name("priorart"), "red", None, None),
    ("priorart file with an extra property", CHECK_CONTENT,
     rehash_json("priorart", lambda e: e.update(planted_extra_property=1)), "red", None, None),
    ("priorart file that is not JSON", CHECK_CONTENT, unparseable("priorart"), "red", None, None),
    ("priorart file with a short commit pin", CHECK_CONTENT,
     rehash_json("priorart", lambda e: e["source"].update(commit="8f8a64d4")), "red", None, None),
    ("priorart formal source with no commit", CHECK_CONTENT,
     rehash_json("priorart", lambda e: e["source"].pop("commit")), "red", None, None),
    ("priorart paper with no citation", CHECK_CONTENT,
     rehash_json("priorart", lambda e: e["source"].update(kind="paper")), "red", None, None),
    ("priorart entry with an empty location", CHECK_CONTENT,
     rehash_json("priorart", lambda e: e.update(located="")), "red", None, None),
    ("priorart entry with no read method", CHECK_CONTENT,
     rehash_json("priorart", lambda e: e.update(read="never read")), "red", None, None),
    ("priorart entry with no status", CHECK_CONTENT,
     rehash_json("priorart", lambda e: e["lean_mind_map"].pop("status")), "red", None, None),
    ("priorart entry with an unknown principle label", CHECK_CONTENT,
     rehash_json("priorart", lambda e: e["relation"].update(principles=["FAN_X"])), "red", None, None),
    ("empty priorart folder", CHECK_CONTENT, empty_folder("priorart"), "red", None, None),
    ("missing priorart schema: the check cannot run", CHECK_CONTENT, missing_schema("priorart"), "exit2", None, None),
    ("missing priorart folder: the check cannot run", CHECK_CONTENT, missing_folder("priorart"), "exit2", None, None),
    ("arrow metadata that is not JSON", CHECK_CONTENT, arrow_metadata_unparseable, "red", None, None),
    ("arrow whose Lean file no longer matches its name", CHECK_CONTENT, arrow_lean_edited, "red", None, None),
    ("arrow without its metadata file", CHECK_CONTENT, arrow_without_metadata, "red", None, None),
    ("arrow metadata without its Lean file", CHECK_CONTENT, arrow_metadata_without_lean, "red", None, None),
    ("arrow metadata naming the wrong hash", CHECK_CONTENT, arrow_metadata_wrong_hash_field, "red", None, None),
    ("arrow metadata with an extra property", CHECK_CONTENT, arrow_metadata_extra_property, "red", None, None),
    ("empty arrows folder", CHECK_CONTENT, empty_arrows, "red", None, None),
    ("missing arrows folder: the check cannot run", CHECK_CONTENT, missing_folder("arrows"), "exit2", None, None),
    ("missing misses folder: the check cannot run", CHECK_CONTENT, missing_folder("misses"), "exit2", None, None),
    ("missing separations schema: the check cannot run", CHECK_CONTENT, missing_schema(SEP), "exit2", None, None),
    ("empty separations folder", CHECK_CONTENT, empty_folder(SEP), "red", None, None),
    ("empty misses folder", CHECK_CONTENT, empty_folder("misses"), "red", None, None),
    ("missing separations folder: the check cannot run", CHECK_CONTENT, missing_folder(SEP), "exit2", None, None),
    ("missing arrows schema: the check cannot run", CHECK_CONTENT, missing_schema("arrows"), "exit2", None, None),
    ("missing misses schema: the check cannot run", CHECK_CONTENT, missing_schema("misses"), "exit2", None, None),
    ("scans file under a wrong hash", CHECK_CONTENT, wrong_hash_name("scans"), "red", None, None),
    ("scans file with an extra property", CHECK_CONTENT,
     rehash_json("scans", lambda e: e.update(planted_extra_property=1)), "red", None, None),
    ("scans file that is not JSON", CHECK_CONTENT, unparseable("scans"), "red", None, None),
    ("scans file with a short commit pin", CHECK_CONTENT,
     rehash_json("scans", lambda e: e.update(commit=e["commit"][:8])), "red", None, None),
    ("scans file for a Lean repository with no toolchain", CHECK_CONTENT,
     rehash_json("scans", lambda e: (e.update(language="lean"), e.pop("toolchain", None))), "red", None, None),
    ("scans file with no scorecard", CHECK_CONTENT,
     rehash_json("scans", lambda e: e.pop("scorecard")), "red", None, None),
    ("scans file with an unknown outcome", CHECK_CONTENT,
     rehash_json("scans", lambda e: e.update(outcome="looked")), "red", None, None),
    ("scans file claiming bridged with nothing bridged", CHECK_CONTENT,
     rehash_json("scans", lambda e: e.update(outcome="bridged")), "red", None, None),
    ("scans file with an impossible date", CHECK_CONTENT,
     rehash_json("scans", lambda e: e.update(scanned_on="2026-13-45")), "red", None, None),
    ("empty scans folder", CHECK_CONTENT, empty_folder("scans"), "red", None, None),
    ("missing scans schema: the check cannot run", CHECK_CONTENT, missing_schema("scans"), "exit2", None, None),
    ("missing scans folder: the check cannot run", CHECK_CONTENT, missing_folder("scans"), "exit2", None, None),
]
