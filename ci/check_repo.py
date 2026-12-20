"""Repository hygiene checks over every text file, run by CI in the hygiene job, which the build
jobs wait for.

Scope: every file under the repository root whatever its name or extension, except a file
containing a NUL byte (binary; a UTF-16 text file is skipped for that reason). Skipped at the top
level only: .lake and graph. Skipped at any depth: the version-control folder, __pycache__,
.pytest_cache and node_modules.

Checks (each finding prints one line `path:line: [code] message`):
  enc    valid UTF-8, no byte-order mark, no CR characters (LF only, except where .gitattributes
         declares eol=crlf), file ends with a newline (except arrows/*.lean, named by their hash)
  marker no merge-conflict markers (seven of <, = or > at line start, then a space or end of line)
  leak   no private paths or identifiers, and no e-mail address except noreply@anthropic.com;
         a case-sensitive check against a fixed string list, not a secret scanner
  hole   in the .lean files under LeanMindMap/ and LeanMindMapTest/ and the root files
         LeanMindMap.lean, LeanMindMapTest.lean and LeanMindMapGuards.lean: the words sorry,
         admit, axiom, native_decide, decide +native and skipKernelTC, and extern or
         implemented_by anywhere inside an attribute list, outside comments and string text
         (code inside a string's {...} interpolation is scanned). This is a TEXT MATCH and can be evaded by a metaprogram or by
         a lexing trick this scanner does not model; it is advisory. The authoritative checks are
         the kernel-level guards in LeanMindMapGuards.lean (which also check that every file is
         a loaded module, in Lean, and re-check every constant through the kernel); arrows/ has
         ci/check_axioms.py
  ci     a line-based text match: a line of a workflow file that has `lake update` with no
         --keep-toolchain on the same line is a finding. Options between lake and update
         (`lake -d env update`), line continuations and a flag that appears only in a comment are
         not seen
  deps   no dependency may enter the repository, and the lakefile is pinned: a lake-manifest.json
         that lists a package, a lakefile.lean or a lakefile.toml other than the root one, at any
         depth outside the skipped folders (vendor folders included), and a root lakefile.toml that
         differs in any key or value from its pinned shape, are findings. The guards classify
         a module as the toolchain's by its file and its name together, and a dependency could
         place files where they would be trusted. The mathlib job's own env/ project, which
         requires Mathlib, is generated at CI time outside the repository tree and is not scanned
  build  only with --ci: no path may exist under a top-level .lake folder. A committed build
         folder could carry a forged Lake trace that makes Lake reuse a clean build output for a
         changed source, so CI builds from scratch and refuses one. Without --ci, as on a
         developer's machine, .lake is skipped
  link   every relative Markdown link in a .md file resolves to an existing file or folder

Exit codes: 0 no findings; 1 a finding, or zero files checked (zero is never a pass);
2 the repository root is not a folder.

Usage: python ci/check_repo.py [--ci] [repo-root]
"""

import fnmatch
import json
import os
import re
import sys
import tomllib
from urllib.parse import unquote

# Skipped at any depth: the version-control folder and cache folders. Skipped at the top level only:
# .lake and graph, the build output and the generated graph (LeanMindMapTest/graph/ is source).
SKIP_ANYWHERE = {".g" + "it", "__pycache__", ".pytest_cache", "node_modules"}
SKIP_TOP = {".lake", "graph"}
LEAN_DIRS = ("LeanMindMap/", "LeanMindMapTest/")
LEAN_ROOT_FILES = ("LeanMindMap.lean", "LeanMindMapTest.lean", "LeanMindMapGuards.lean")

# Spelled by concatenation so that this file does not flag itself.
PRIVATE = [
    "." + "claude-local",
    "C:" + "\\Users",
    "C:" + "/Users",
    "App" + "Data",
    "zeroparadox" + "-b9",
    "/" + "home/",
    "/" + "Users/",
]
EMAIL = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}")
ALLOWED_EMAIL = {"noreply@anthropic.com"}
MARKER = re.compile(r"^(?:<{7}|={7}|>{7})(?: |$)")
LEAN_BANNED = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("decide +native", re.compile(r"\bdecide\s*\+\s*native\b")),
    ("skipKernelTC", re.compile(r"\bskipKernelTC\b")),
]
ATTR_START = re.compile(r"(?:@|\battribute\s*)\[")
ATTR_BANNED = [
    ("implemented_by attribute", re.compile(r"\bimplemented_by\b")),
    ("extern attribute", re.compile(r"\bextern\b")),
]
LINK = re.compile(r"\]\(\s*<?([^)\s>]+)>?(?:\s+(?:\"[^\"]*\"|'[^']*'))?\s*\)")
REFDEF = re.compile(r"^ {0,3}\[[^\]]+\]:\s*<?([^\s>]+)>?(?:\s.*)?$")
SCHEME = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*:")


RAW_OPEN = re.compile(r'r(#*)"')


def skip_third(text: str, i: int, out: list) -> int:
    """Blank the `/-` at `i` and also the character after it, which Lean consumes before it looks
    for `-/` or a nested `/-` (so `/--/` and `/-/- -/` close where a naive scan sees otherwise).
    Returns the index after them."""
    out.append("  ")
    i += 2
    if i < len(text):
        out.append("\n" if text[i] == "\n" else " ")
        i += 1
    return i


def lean_code_only(text: str) -> str:
    """Blank out comments (nested block comments and -- lines) and the literal text of strings,
    raw strings included,
    keeping every newline so line numbers survive. Code inside a string's `{...}` interpolation
    is kept, because it is elaborated."""
    out = []
    i, n, depth = 0, len(text), 0
    stack: list = []  # "str" while inside a string; an int brace depth inside an interpolation
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                i = skip_third(text, i, out)
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif stack and stack[-1] == "str":
            if c == "\\":
                out.append(" ")
                i += 1
                if i < n:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            elif c == '"':
                stack.pop()
                out.append(" ")
                i += 1
            elif c == "{":
                stack.append(0)
                out.append(" ")
                i += 1
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            i = skip_third(text, i, out)
        elif two == "--":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif c == "r" and RAW_OPEN.match(text, i) and (i == 0 or not re.match(r"[\w'.]", text[i - 1])):
            m = RAW_OPEN.match(text, i)
            end = text.find('"' + "#" * len(m.group(1)), m.end())
            stop = n if end < 0 else end + 1 + len(m.group(1))
            out.append("".join("\n" if ch == "\n" else " " for ch in text[i:stop]))
            i = stop
        elif c == '"':
            stack.append("str")
            out.append(" ")
            i += 1
        elif c == "'" and re.match(r"'(?:\\.|[^\\'\n])'", text[i:i + 6]):
            m = re.match(r"'(?:\\.|[^\\'\n])'", text[i:i + 6])
            out.append(" " * len(m.group(0)))
            i += len(m.group(0))
        elif stack and c == "{":
            stack[-1] += 1
            out.append(c)
            i += 1
        elif stack and c == "}":
            if stack[-1] == 0:
                stack.pop()
                out.append(" ")
            else:
                stack[-1] -= 1
                out.append(c)
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def attribute_holes(code: str):
    """Yield (position, name) for `extern` or `implemented_by` anywhere inside an attribute list,
    `@[...]` or `attribute [...]`, with brackets nested inside the list matched."""
    for m in ATTR_START.finditer(code):
        i, depth = m.end(), 1
        while i < len(code) and depth:
            depth += (code[i] == "[") - (code[i] == "]")
            i += 1
        body = code[m.end():i]
        for name, rx in ATTR_BANNED:
            for k in rx.finditer(body):
                yield m.end() + k.start(), name

def md_link_targets(text: str):
    """Yield (line, target) for Markdown links outside code fences and inline code."""
    fenced = False
    for no, line in enumerate(text.split("\n"), 1):
        s = line.lstrip()
        if s.startswith("```") or s.startswith("~~~"):
            fenced = not fenced
            continue
        if fenced:
            continue
        d = REFDEF.match(line)
        if d:
            yield no, d.group(1)
        line = re.sub(r"`[^`]*`", "", line)
        for m in LINK.finditer(line):
            yield no, m.group(1)


_CRLF_CACHE: dict = {}


def crlf_patterns(root: str) -> list:
    """Patterns the repository's own .gitattributes declares `eol=crlf`."""
    if root not in _CRLF_CACHE:
        pats = []
        p = os.path.join(root, ".gitattributes")
        if os.path.isfile(p):
            for raw in open(p, encoding="utf-8").read().split("\n"):
                parts = raw.split("#", 1)[0].split()
                if len(parts) >= 2 and "eol=crlf" in parts[1:]:
                    pats.append(parts[0])
        _CRLF_CACHE[root] = pats
    return _CRLF_CACHE[root]


def allows_cr(root: str, rel: str) -> bool:
    for pat in crlf_patterns(root):
        target = rel if "/" in pat.strip("/") else rel.rsplit("/", 1)[-1]
        if fnmatch.fnmatchcase(target, pat.lstrip("/")):
            return True
    return False


def line_of(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def collect(root: str):
    files = []
    for d, ds, fs in os.walk(root):
        skip = SKIP_ANYWHERE | (SKIP_TOP if d == root else set())
        ds[:] = sorted(x for x in ds if x not in skip)
        for f in sorted(fs):
            files.append(os.path.join(d, f))
    return files


def is_binary(path: str) -> bool:
    """A NUL byte marks a file as binary; everything else is scanned as text."""
    with open(path, "rb") as fh:
        return b"\0" in fh.read()


def check_file(root: str, path: str, findings: list):
    rel = os.path.relpath(path, root).replace("\\", "/")

    def add(line, code, msg):
        findings.append(f"{rel}:{line}: [{code}] {msg}")

    data = open(path, "rb").read()
    if data.startswith(b"\xef\xbb\xbf"):
        add(1, "enc", "byte-order mark")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as e:
        add(1, "enc", f"not valid UTF-8 ({e.reason} at byte {e.start})")
        return
    if "\r" in text and not allows_cr(root, rel):
        add(line_of(text, text.index("\r")), "enc", "CR character (LF only)")
    # arrows/*.lean are named by the hash of their exact bytes, so a newline cannot be added.
    exempt_newline = rel.startswith("arrows/") and rel.endswith(".lean")
    if data and not data.endswith(b"\n") and not exempt_newline:
        add(text.count("\n") + 1, "enc", "no newline at end of file")

    for no, line in enumerate(text.split("\n"), 1):
        if MARKER.match(line.rstrip("\r")):
            add(no, "marker", "merge-conflict marker")
        for p in PRIVATE:
            if p in line:
                add(no, "leak", f"private path or identifier {p!r}")
        for m in EMAIL.finditer(line):
            if m.group(0) not in ALLOWED_EMAIL:
                add(no, "leak", f"e-mail address {m.group(0)!r}")

    if rel.endswith(".lean") and (rel.startswith(LEAN_DIRS) or rel in LEAN_ROOT_FILES):
        code = lean_code_only(text)
        for name, rx in LEAN_BANNED:
            for m in rx.finditer(code):
                add(line_of(code, m.start()), "hole", f"{name} (a hole in what the kernel checks)")
        for pos, name in sorted(set(attribute_holes(code))):
            add(line_of(code, pos), "hole", f"{name} (a hole in what the kernel checks)")

    if rel.endswith(".md"):
        here = os.path.dirname(path)
        for no, target in md_link_targets(text):
            if target.startswith("#") or SCHEME.match(target):
                continue
            t = unquote(re.split(r"[#?]", target, maxsplit=1)[0])
            if not t:
                continue
            base = root if t.startswith("/") else here
            if not os.path.exists(os.path.normpath(os.path.join(base, t.lstrip("/")))):
                add(no, "link", f"relative link does not resolve: {target}")


# The lakefile is PINNED to its current shape: the parsed root lakefile.toml must equal this
# document exactly (an allow-list of keys and of their values, not a list of refused keys). Lake
# has many keys that move where sources or outputs live or what is passed to the compiler:
# package level (srcDir, buildDir, leanLibDir, nativeLibDir, binDir, irDir, packagesDir,
# manifestFile, lakeDir, require, extraDepTargets, moreLeanArgs, weakLeanArgs, leanOptions,
# moreGlobalServerArgs, platformIndependent, precompileModules, testDriver, lintDriver) and, per
# lean_lib and lean_exe, (srcDir, roots, root, globs, libName, exeName, needs, extraDepTargets,
# moreLeanArgs, weakLeanArgs, leanOptions, moreLinkArgs, supportInterpreter, defaultFacets and the
# rest). A change to any key or value fails here; a deliberate change is made in this table too.
PINNED_LAKEFILE = {
    "name": "LeanMindMap",
    "version": "0.0.1",
    "defaultTargets": ["LeanMindMap", "LeanMindMapTest", "LeanMindMapGuards", "lmm_axioms",
                       "mindmap-cache"],
    "lean_lib": [
        {"name": "LeanMindMap"},
        {"name": "LeanMindMapTest", "needs": ["separations"]},
        {"name": "LeanMindMapGuards", "needs": ["core_files", "test_files", "tool_files"]},
    ],
    "lean_exe": [{"name": "lmm_axioms", "srcDir": "tools", "root": "LmmAxioms"},
                 {"name": "mindmap-cache", "srcDir": "tools", "root": "LmmCacheGen"}],
    "input_dir": [
        {"name": "separations", "path": "separations", "text": True},
        {"name": "core_files", "path": "LeanMindMap", "text": True,
         "filter": {"extension": ["lean"]}},
        {"name": "test_files", "path": "LeanMindMapTest", "text": True,
         "filter": {"extension": ["lean"]}},
        {"name": "tool_files", "path": "tools", "text": True,
         "filter": {"extension": ["lean"]}},
    ],
}


def toml_diff(got, want, path=""):
    """The places where the parsed document `got` differs from the pinned `want`."""
    if isinstance(want, dict) and isinstance(got, dict):
        out = []
        for k in sorted(set(got) | set(want)):
            here = f"{path}.{k}" if path else k
            if k not in want:
                out.append(f"{here} is not in the pinned shape")
            elif k not in got:
                out.append(f"{here} is missing")
            else:
                out += toml_diff(got[k], want[k], here)
        return out
    if isinstance(want, list) and isinstance(got, list) and len(want) == len(got) and \
            any(isinstance(w, dict) for w in want):
        out = []
        for i, (g, w) in enumerate(zip(got, want)):
            out += toml_diff(g, w, f"{path}[{i}]")
        return out
    if got != want or type(got) is not type(want):
        return [f"{path} is {got!r}, pinned to {want!r}"]
    return []


def check_deps(root: str, files: list, findings: list):
    """No dependency enters the repository, and the lakefile keeps its pinned shape (fail closed
    on a file that cannot be read). Applies to every path in `files`, vendor folders included; the
    mathlib job's generated env/ project lies outside the tree and is not among them."""
    for path in files:
        rel = os.path.relpath(path, root).replace("\\", "/")
        name = os.path.basename(path)

        def add(msg):
            findings.append(f"{rel}:1: [deps] {msg}")

        if name == "lake-manifest.json":
            try:
                with open(path, encoding="utf-8") as fh:
                    pkgs = json.load(fh).get("packages")
            except (OSError, ValueError, AttributeError):
                add("cannot be read as a manifest")
                continue
            if not isinstance(pkgs, list) or pkgs:
                add("the manifest lists a package (dependencies are refused)")
        elif name == "lakefile.lean":
            add("a lakefile.lean can declare dependencies and is not read (use lakefile.toml)")
        elif name == "lakefile.toml":
            if rel != "lakefile.toml":
                add("only the root lakefile.toml is allowed, and no other package may exist")
                continue
            try:
                with open(path, "rb") as fh:
                    doc = tomllib.load(fh)
            except (OSError, ValueError):
                add("cannot be parsed as TOML")
                continue
            for d in toml_diff(doc, PINNED_LAKEFILE):
                add(f"lakefile.toml is pinned to its current shape: {d}")


def check_build_folder(root: str, findings: list):
    """With --ci: any path under a top-level .lake folder (a committed build output)."""
    d = os.path.join(root, ".lake")
    if not os.path.lexists(d):
        return
    seen = False
    if os.path.isdir(d) and not os.path.islink(d):
        for base, dirs, names in os.walk(d):
            for n in sorted(names):
                seen = True
                rel = os.path.relpath(os.path.join(base, n), root).replace("\\", "/")
                findings.append(f"{rel}:1: [build] a committed build folder is refused; CI builds "
                                "from scratch")
    if not seen:
        findings.append(".lake:1: [build] a committed build folder is refused; CI builds from scratch")


JOB_RE = re.compile(r"^  ([A-Za-z0-9_-]+):\s*$")
LAKE_RE = re.compile(r"\blake\s+(build|update|exe|env)\b")
REFUSAL_RE = re.compile(r"test\s+!\s+-e\s+(\S*/)?\.lake\b")


def check_workflows(root: str, findings: list):
    """Line-based text matches: `lake update` on a line without --keep-toolchain, and a job that
    runs lake with no `test ! -e .lake` refusal line in it."""
    d = os.path.join(root, ".github", "workflows")
    if not os.path.isdir(d):
        return
    for name in sorted(os.listdir(d)):
        if not name.endswith((".yml", ".yaml")):
            continue
        with open(os.path.join(d, name), encoding="utf-8") as fh:
            text = fh.read().split("\n")
        jobs = {}
        cur = None
        injobs = False
        for no, line in enumerate(text, 1):
            if line.startswith("jobs:"):
                injobs = True
            elif injobs and line and not line.startswith((" ", "#")):
                injobs = False
            m = JOB_RE.match(line) if injobs else None
            if m:
                cur = m.group(1)
                jobs[cur] = [no, False, False]
            elif cur and not line.lstrip().startswith("#"):
                if LAKE_RE.search(line):
                    jobs[cur][1] = True
                if REFUSAL_RE.search(line):
                    jobs[cur][2] = True
        for job, (no, lakes, refuses) in jobs.items():
            if lakes and not refuses:
                findings.append(f".github/workflows/{name}:{no}: [ci] job {job} runs lake with no "
                                "`test ! -e .lake` step refusing a committed build folder")
        for no, line in enumerate(text, 1):
            if line.lstrip().startswith("#"):
                continue
            if re.search(r"\blake\s+update\b", line) and "--keep-toolchain" not in line:
                findings.append(f".github/workflows/{name}:{no}: [ci] `lake update` without "
                                "--keep-toolchain can move the toolchain")


def main() -> int:
    args = [a for a in sys.argv[1:] if a != "--ci"]
    ci = len(args) != len(sys.argv) - 1
    root = os.path.abspath(args[0] if args else ".")
    if not os.path.isdir(root):
        print(f"cannot run: {root} is not a folder")
        return 2
    files = [p for p in collect(root) if not is_binary(p)]
    findings: list[str] = []
    for p in files:
        check_file(root, p, findings)
    check_workflows(root, findings)
    check_deps(root, files, findings)
    if ci:
        check_build_folder(root, findings)
    for line in findings:
        print(line)
    print(f"check_repo: {len(files)} files checked, {len(findings)} findings")
    if not files:
        return 1
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
