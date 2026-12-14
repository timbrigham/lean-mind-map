"""`contribute`: turn a proposed fact into files in the user's fork checkout, checked locally.

It validates, kernel-checks and names the files, then writes them and returns the git commands
and pull-request text for a HUMAN to run. It never runs git: what leaves the machine is the
contributor's decision, made by them.

Kinds:
  separation  payload = the entry object; validated against separations/schema.json and named
              by the first 16 hex digits of the SHA-256 of its bytes
  miss        payload = the entry object; validated against misses/schema.json and named by the
              first 16 hex digits of the SHA-256 of its bytes (the statement is a field, so two
              misses on one statement do not collide)
  arrow       payload = {"lean": <source>, "meta": <object>}; the source is filtered, compiled
              with `lake env lean`, and its `#print axioms` must stay within the base axioms;
              named by the hash of the source, with meta["hash"] set to match
  bridge      payload = {"project": <Name>, "lean": <source>}; filtered, compiled and
              axiom-checked like an arrow; written to bridges/<Project>.lean
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

from .config import Config
from .sandbox import Refused

AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")

# Commands a contributed Lean file may contain. Anything else is refused before compiling,
# because compiling a Lean file runs whatever commands it holds.
ALLOWED_COMMANDS = {"import", "open", "namespace", "section", "end", "theorem", "lemma",
                    "variable", "universe", "set_option", "#print", "@[simp]", "/--", "/-!", "--"}
# Tokens that execute code, define syntax or reach outside the kernel.
REFUSED_TOKENS = ["#eval", "#exit", "#reduce", "run_cmd", "run_tac", "run_elab", "run_meta",
                  "elab", "macro", "syntax", "notation", "infix", "prefix", "postfix",
                  "initialize", "builtin_initialize", "unsafe", "implemented_by", "extern",
                  "native_decide", "IO.", "IO ", "System.", "Lean.Elab", "Lean.Meta", "axiom",
                  "opaque", "partial", "instance", "attribute", "@["]


def h16(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()[:16]


def _strip(src: str) -> str:
    """The source with comments and string literals blanked, so tokens are matched in code only."""
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    src = re.sub(r"--[^\n]*", " ", src)
    return re.sub(r'"(\\.|[^"\\])*"', '""', src)


def filter_lean(src: str, max_chars: int = 20000) -> None:
    if len(src) > max_chars:
        raise Refused(f"Lean source is {len(src)} characters; the limit is {max_chars}")
    code = _strip(src)
    for tok in REFUSED_TOKENS:
        pattern = re.escape(tok) if not tok[0].isalpha() else r"(?<![\w.])" + re.escape(tok)
        if tok[-1].isalnum():
            pattern += r"(?![\w])"   # `axiom` must not match `#print axioms`
        if re.search(pattern, code):
            raise Refused(f"contributed Lean source contains {tok.strip()!r}, which is not accepted")
    for line in code.splitlines():
        if line and not line[0].isspace():
            word = line.split()[0]
            if word not in ALLOWED_COMMANDS:
                raise Refused(f"top-level command {word!r} is not accepted in a contributed file "
                              f"(allowed: {sorted(ALLOWED_COMMANDS)})")
    if "#print axioms" not in code:
        raise Refused("the file must end with `#print axioms <theorem>`")


def kernel_check(cfg: Config, src: str, timeout: float) -> list[dict]:
    """Compile `src` against the project and return one {name, axioms} per `#print axioms`."""
    with tempfile.TemporaryDirectory(prefix="lmm-contrib-") as d:
        f = Path(d) / "Contribution.lean"
        f.write_bytes(src.encode("utf-8"))
        try:
            r = subprocess.run(["lake", "env", "lean", str(f)], cwd=cfg.project_root,
                               capture_output=True, text=True, encoding="utf-8", timeout=timeout)
        except subprocess.TimeoutExpired:
            raise Refused(f"compiling the contribution took longer than {timeout:.0f} s")
    out = r.stdout + r.stderr
    if r.returncode != 0:
        raise Refused(f"the contribution does not compile:\n{out.strip()[:4000]}")
    reports = [{"name": m.group(1), "axioms": sorted(a.strip() for a in m.group(2).split(",") if a.strip())}
               for m in AXIOMS.finditer(out)]
    reports += [{"name": m.group(1), "axioms": []} for m in NO_AXIOMS.finditer(out)]
    if not reports:
        raise Refused("no `#print axioms` report in the compiler output")
    for rep in reports:
        extra = set(rep["axioms"]) - set(cfg.base_axioms)
        if extra:
            raise Refused(f"{rep['name']} uses {sorted(extra)}, outside the base axioms {cfg.base_axioms}")
    return reports


def _validate(checkout: Path, folder: str, entry: object) -> None:
    import jsonschema
    schema = json.loads((checkout / folder / "schema.json").read_text(encoding="utf-8"))
    errs = sorted(jsonschema.Draft202012Validator(schema).iter_errors(entry), key=lambda e: list(e.path))
    if errs:
        raise Refused("; ".join(f"{'/'.join(map(str, e.path)) or '(entry)'}: {e.message}" for e in errs[:10]))


def _entry_bytes(entry: object) -> bytes:
    return (json.dumps(entry, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def _write(checkout: Path, rel: str, data: bytes) -> str:
    p = checkout / rel
    if p.exists() and p.read_bytes() != data:
        raise Refused(f"{rel} already exists with different content")
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(data)
    return rel


def contribute(cfg: Config, kind: str, payload: dict) -> dict:
    if cfg.checkout is None:
        raise Refused("no checkout configured: set `checkout` to your fork's working copy")
    co = cfg.checkout
    if not (co / "separations" / "schema.json").exists():
        raise Refused(f"{co} does not look like a lean-mind-map checkout")
    written: list[str] = []
    axioms: list[dict] = []
    if kind == "separation":
        _validate(co, "separations", payload)
        data = _entry_bytes(payload)
        written.append(_write(co, f"separations/{h16(data)}.json", data))
        title = f"separations: {payload['from']} does not imply {payload['to']}"
    elif kind == "miss":
        _validate(co, "misses", payload)
        data = _entry_bytes(payload)
        written.append(_write(co, f"misses/{h16(data)}.json", data))
        title = f"misses: {payload['statement']}"
    elif kind == "arrow":
        src, meta = payload.get("lean"), payload.get("meta")
        if not isinstance(src, str) or not isinstance(meta, dict):
            raise Refused('an arrow payload is {"lean": <source>, "meta": <object>}')
        filter_lean(src)
        axioms = kernel_check(cfg, src, cfg.query_timeout * 5)
        data = src.encode("utf-8")
        h = h16(data)
        meta = {**meta, "hash": h, "axioms": axioms[0]["axioms"]}
        written.append(_write(co, f"arrows/{h}.lean", data))
        written.append(_write(co, f"arrows/{h}.json", _entry_bytes(meta)))
        title = f"arrows: {meta.get('from_statement', h)} to {meta.get('to', '?')}"
    elif kind == "bridge":
        project, src = payload.get("project"), payload.get("lean")
        if not isinstance(project, str) or not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", project):
            raise Refused("a bridge needs a project name such as \"MyProject\"")
        if not isinstance(src, str):
            raise Refused('a bridge payload is {"project": <Name>, "lean": <source>}')
        filter_lean(src)
        axioms = kernel_check(cfg, src, cfg.query_timeout * 5)
        written.append(_write(co, f"bridges/{project}.lean", src.encode("utf-8")))
        title = f"bridges: {project}"
    else:
        raise Refused("kind must be one of: arrow, miss, separation, bridge")
    branch = "contrib/" + re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")[:60]
    return {
        "written": written,
        "axioms": axioms,
        "git": [f"git -C {co} switch -c {branch}",
                f"git -C {co} add " + " ".join(written),
                f'git -C {co} commit -m "{title}"',
                f"git -C {co} push -u origin {branch}"],
        "pr_title": title,
        "pr_body": (f"{title}\n\nFiles: " + ", ".join(written) + "\n\n"
                    "Checked locally by the lean-mind-map server: schema-valid"
                    + ("; compiled, with axioms within " + ", ".join(cfg.base_axioms) if axioms else "")
                    + ".\n\nAI assistance: <say whether an AI assistant drafted this, and which>"),
        "note": "Nothing was committed or pushed. Review the files, then run the git commands yourself.",
    }
