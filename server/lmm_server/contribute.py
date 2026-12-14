"""`contribute`: turn a proposed fact into files in the user's fork checkout.

It validates and names the files, writes them, and returns the git commands and pull-request text
for a HUMAN to run. It never runs git, and it never compiles or runs contributed Lean code:
compiling a Lean file runs whatever code the file contains, and no text filter can make that
safe (measured 2026-12-14: a filter of refused tokens and allowed first words was bypassed by an
indented `elab_rules` that wrote a file during compilation). Contributed Lean is compiled and
axiom-checked by the repository's CI on the pull request (ci/check_axioms.py), on GitHub's
machines, not on the contributor's.

Kinds:
  separation  payload = the entry object; validated against separations/schema.json and named
              by the first 16 hex digits of the SHA-256 of its bytes
  miss        payload = the entry object; validated against misses/schema.json and named the
              same way (the statement is a field, so two misses on one statement do not collide)
  arrow       payload = {"lean": <source>, "meta": <object>}; meta, with "hash" set to the
              source's hash, is validated against arrows/schema.json; written as
              arrows/<hash>.lean and arrows/<hash>.json. Not compiled here.
  bridge      payload = {"project": <Name>, "lean": <source>}; written to bridges/<Project>.lean.
              Not compiled here, and not by CI either (it needs the target project): reviewed by
              hand in the pull request.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from .config import Config
from .sandbox import Refused

MAX_LEAN_CHARS = 20000


def h16(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()[:16]


def _lean_source(src: object) -> str:
    if not isinstance(src, str) or not src.strip():
        raise Refused("the Lean source must be a non-empty string")
    if len(src) > MAX_LEAN_CHARS:
        raise Refused(f"Lean source is {len(src)} characters; the limit is {MAX_LEAN_CHARS}")
    return src


def _shell_word(s: str) -> str:
    """`s` as one POSIX shell word. The git commands are copied into a shell by a person, and the
    title comes from payload fields, so it must never be able to end the quoting."""
    return "'" + s.replace("'", "'\\''") + "'"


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
        src, meta = _lean_source(payload.get("lean")), payload.get("meta")
        if not isinstance(meta, dict):
            raise Refused('an arrow payload is {"lean": <source>, "meta": <object>}')
        data = src.encode("utf-8")
        h = h16(data)
        meta = {**meta, "hash": h}
        _validate(co, "arrows", meta)
        written.append(_write(co, f"arrows/{h}.lean", data))
        written.append(_write(co, f"arrows/{h}.json", _entry_bytes(meta)))
        title = f"arrows: {meta['from_statement']} to {meta['to']}"
    elif kind == "bridge":
        project, src = payload.get("project"), _lean_source(payload.get("lean"))
        if not isinstance(project, str) or not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", project):
            raise Refused("a bridge needs a project name such as \"MyProject\"")
        written.append(_write(co, f"bridges/{project}.lean", src.encode("utf-8")))
        title = f"bridges: {project}"
    else:
        raise Refused("kind must be one of: arrow, miss, separation, bridge")
    branch = "contrib/" + re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")[:60]
    lean = kind in ("arrow", "bridge")
    return {
        "written": written,
        "git": [f"git -C {_shell_word(str(co))} switch -c {branch}",
                f"git -C {_shell_word(str(co))} add " + " ".join(written),
                f"git -C {_shell_word(str(co))} commit -m {_shell_word(title)}",
                f"git -C {_shell_word(str(co))} push -u origin {branch}"],
        "pr_title": title,
        "pr_body": (f"{title}\n\nFiles: " + ", ".join(written) + "\n\n"
                    + ("The Lean file was NOT compiled by the server; CI compiles it and checks its "
                       "axioms on this pull request. Paste your own `#print axioms` output here.\n\n"
                       if lean else "Schema-valid when written by the lean-mind-map server.\n\n")
                    + "AI assistance: <say whether an AI assistant drafted this, and which>"),
        "note": ("Nothing was committed or pushed, and no Lean code was compiled or run. "
                 "Review the files, then run the git commands yourself."),
    }
