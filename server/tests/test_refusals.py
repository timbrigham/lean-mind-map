"""Refusal controls, as the server spec requires: each must REFUSE, and the accepting cases must
pass, so a check that refuses everything cannot read as a working sandbox.

The Lean tests drive the real REPL against the repository's own Lake project and are skipped
(with the reason shown) when the REPL has not been built: run `lmm-server setup` first.
"""

import asyncio
from pathlib import Path

import json
import shutil
import subprocess

import pytest

from lmm_server import sandbox
from lmm_server.config import load
from lmm_server.contribute import contribute
from lmm_server.http_guard import Guard
from lmm_server.repl import Repl
from lmm_server.app import build

ROOT = Path(__file__).resolve().parents[2]


# -- Python half -----------------------------------------------------------------------------

def test_oversized_input_refused():
    with pytest.raises(sandbox.Refused, match="characters"):
        sandbox.bound("True ∧ " * 1000 + "True", 2000, 64)


def test_deeply_nested_input_refused():
    with pytest.raises(sandbox.Refused, match="nests"):
        sandbox.bound("(" * 100 + "True" + ")" * 100, 2000, 64)


def test_control_characters_refused():
    with pytest.raises(sandbox.Refused, match="control"):
        sandbox.bound("True\x00", 2000, 64)


def test_lean_string_escapes_quote_backslash_and_controls():
    # U+202E (right-to-left override) is a format character and must be escaped, not passed raw
    s = sandbox.lean_string('a"b\\c\n∀ ‮')
    assert s == '"a\\"b\\\\c\\n∀ \\u202e"'


def test_lean_string_refuses_astral_control():
    with pytest.raises(sandbox.Refused):
        sandbox.lean_string("x\U000E0001")


@pytest.mark.parametrize("bad", ["foo bar", "x; #eval 1", "a\nb", "", "1abc", "Nat)"])
def test_constant_name_refused(bad):
    with pytest.raises(sandbox.Refused):
        sandbox.constant_name(bad)


@pytest.mark.parametrize("bad", ["Mathlib.Order #eval", "mathlib", "A..B", "A\nB"])
def test_scope_refused(bad):
    with pytest.raises(sandbox.Refused):
        sandbox.scope([bad])


# -- contribute: writes files, never compiles or runs Lean -----------------------------------

ARROW = (ROOT / "arrows" / "d7234bce72b2a07e.lean").read_text(encoding="utf-8")
ARROW_META = json.loads((ROOT / "arrows" / "d7234bce72b2a07e.json").read_text(encoding="utf-8"))

# The review's working exploit against the old text filter (2026-12-14): an indented elab_rules
# that writes a file when the source is compiled.
EXPLOIT = ARROW + (
    '\n  elab_rules : tactic | `(tactic| decide) => do '
    'let _ ← (_root_.IO.FS.writeFile "probe_written.txt" "ran" : _root_.IO Unit)\n')


@pytest.fixture
def checkout(tmp_path, monkeypatch):
    for d in ("separations", "misses", "arrows"):
        shutil.copytree(ROOT / d, tmp_path / d)
    cfg = load(None, ROOT)
    cfg.checkout = tmp_path

    def no_process(*a, **k):
        raise AssertionError("contribute started a process")
    monkeypatch.setattr(subprocess, "run", no_process)
    monkeypatch.setattr(subprocess, "Popen", no_process)
    monkeypatch.chdir(tmp_path)
    return cfg


def test_arrow_is_written_and_never_compiled(checkout):
    meta = {k: v for k, v in ARROW_META.items() if k != "hash"}
    r = contribute(checkout, "arrow", {"lean": EXPLOIT, "meta": meta})
    lean = [w for w in r["written"] if w.endswith(".lean")][0]
    assert (checkout.checkout / lean).read_text(encoding="utf-8") == EXPLOIT
    assert not (checkout.checkout / "probe_written.txt").exists()
    assert "NOT compiled" in r["pr_body"]


def test_arrow_meta_must_match_the_schema(checkout):
    meta = {k: v for k, v in ARROW_META.items() if k not in ("hash", "toolchain")}
    with pytest.raises(sandbox.Refused, match="toolchain"):
        contribute(checkout, "arrow", {"lean": ARROW, "meta": meta})


def test_payload_text_never_enters_a_shell_line(checkout):
    """Commands are argv lists and the title is one whole argument, so no shell (bash,
    PowerShell or cmd) ever parses payload text."""
    meta = {k: v for k, v in ARROW_META.items() if k != "hash"}
    meta["from_statement"] = "x'; Write-Output INJECTED; echo \"$(touch pwned)\" '"
    r = contribute(checkout, "arrow", {"lean": ARROW + "\n", "meta": meta})
    title = f"arrows: {meta['from_statement']} to {meta['to']}"
    assert r["commit_message"] == title
    assert all(isinstance(cmd, list) and all(isinstance(a, str) for a in cmd) for cmd in r["git_argv"])
    commit = [cmd for cmd in r["git_argv"] if "commit" in cmd][0]
    assert commit[-2:] == ["-m", title]
    assert "git" not in r, "a shell-line form must not come back"
    for cmd in r["git_argv"]:
        if "commit" not in cmd:
            assert not any(meta["from_statement"] in a for a in cmd), cmd


# -- HTTP gate -------------------------------------------------------------------------------

def _call(guard, headers):
    sent = []

    async def receive():
        return {"type": "http.request", "body": b""}

    async def send(msg):
        sent.append(msg)

    scope = {"type": "http", "headers": [(k.encode(), v.encode()) for k, v in headers.items()]}
    asyncio.run(guard(scope, receive, send))
    return sent[0]["status"] if sent else None


async def _ok_app(scope, receive, send):
    await send({"type": "http.response.start", "status": 200, "headers": []})
    await send({"type": "http.response.body", "body": b"ok"})


GOOD = {"host": "127.0.0.1:8020", "authorization": "Bearer tok"}


def test_guard_accepts_token_and_local_host():
    assert _call(Guard(_ok_app, "tok", 8020), GOOD) == 200


def test_guard_refuses_foreign_origin():
    assert _call(Guard(_ok_app, "tok", 8020), {**GOOD, "origin": "https://evil.example"}) == 403


def test_guard_refuses_rebound_host():
    assert _call(Guard(_ok_app, "tok", 8020), {**GOOD, "host": "evil.example:8020"}) == 421


def test_guard_refuses_missing_or_wrong_token():
    assert _call(Guard(_ok_app, "tok", 8020), {"host": "127.0.0.1:8020"}) == 401
    assert _call(Guard(_ok_app, "tok", 8020), {**GOOD, "authorization": "Bearer nope"}) == 401


# -- Lean half, through the real REPL --------------------------------------------------------

@pytest.fixture(scope="module")
def tools():
    cfg = load(None, ROOT)
    if not cfg.repl_binary.exists():
        pytest.skip(f"REPL not built at {cfg.repl_binary}; run `lmm-server setup --project {ROOT}`")
    repl = Repl(cfg)
    mcp = build(cfg, repl)
    fns = {t.name: t.fn for t in mcp._tool_manager.list_tools()}
    yield fns
    repl.stop()


def test_elaborate_accepts_a_principle_statement(tools):
    r = tools["elaborate"]("∀ a : Nat → Bool, (∃ n, a n = true) ∨ ∀ n, a n = false")
    assert r["ok"] and r["is_prop"], r


@pytest.mark.parametrize("text, reason", [
    ("by run_tac pure ()", "byTactic"),
    ("(by trivial)", "byTactic"),
    ('True\n#eval IO.Process.spawn {cmd := "sh"}', "not a single term"),
    ("IO.Process.spawn", "refused"),
    ("_root_.IO.Process.spawn", "refused"),
    ("∀ p : Prop, p ∨ (_root_.IO.FS.writeFile \"x\" \"y\" = pure ())", "refused"),
    ("unsafe (True)", "unsafe"),
    ("(" * 100 + "True" + ")" * 100, "nests"),
])
def test_elaborate_refuses(tools, text, reason):
    r = tools["elaborate"](text)
    assert r["ok"] is False and reason in r["reason"], r


def test_unknown_identifier_is_an_error_not_sorry(tools):
    r = tools["elaborate"]("fooBarNotAThing = 1")
    assert r["ok"] is False and "Unknown identifier" in r["reason"], r


# -- price and graph against the core's JSON entry points ------------------------------------

def test_price_by_name_and_by_statement_agree(tools):
    by_name = tools["price"](name="LeanMindMap.WLPO")
    by_stmt = tools["price"](statement="∀ a : Nat → Bool, (∀ n, a n = false) ∨ ¬ ∀ n, a n = false")
    assert by_name["lmm_schema"] == 1 and by_name["exact"] == ["WLPO"]
    assert by_stmt["exact"] == ["WLPO"]


def test_price_refuses_tactic_statement(tools):
    with pytest.raises(Exception, match="byTactic"):
        tools["price"](statement="by trivial")


def test_price_refuses_bad_name(tools):
    with pytest.raises(Exception, match="not a constant name"):
        tools["price"](name="x; #eval 1")


def test_graph_has_principles_and_separations(tools):
    g = tools["graph"]()
    assert g["lmm_schema"] == 1 and len(g["principles"]) >= 10 and g["separations"]


def test_base_axioms_setting_reaches_the_report():
    """The configured `base_axioms` must reach the core: the report echoes the base set it used."""
    cfg = load(None, ROOT)
    if not cfg.repl_binary.exists():
        pytest.skip("REPL not built: run `lmm-server setup` first")
    cfg.base_axioms = ["propext", "Quot.sound", "Classical.choice"]
    repl = Repl(cfg)
    try:
        fns = {t.name: t.fn for t in build(cfg, repl)._tool_manager.list_tools()}
        r = fns["price"](name="LeanMindMap.WLPO")
        assert sorted(r["base_axioms"]) == ["Classical.choice", "Quot.sound", "propext"], r["base_axioms"]
    finally:
        repl.stop()
