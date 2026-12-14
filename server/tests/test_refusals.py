"""Refusal controls, as the server spec requires: each must REFUSE, and the accepting cases must
pass, so a check that refuses everything cannot read as a working sandbox.

The Lean tests drive the real REPL against the repository's own Lake project and are skipped
(with the reason shown) when the REPL has not been built: run `lmm-server setup` first.
"""

import asyncio
from pathlib import Path

import pytest

from lmm_server import sandbox
from lmm_server.config import load
from lmm_server.contribute import filter_lean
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


# -- contributed Lean source -----------------------------------------------------------------

ARROW = (ROOT / "arrows" / "d7234bce72b2a07e.lean").read_text(encoding="utf-8")


def test_existing_arrow_passes_the_filter():
    filter_lean(ARROW)


@pytest.mark.parametrize("snippet", [
    '#eval IO.Process.spawn {cmd := "sh"}',
    "run_cmd pure ()",
    "theorem t : True := by native_decide",
    "@[implemented_by foo] def bar := 1",
    "initialize pure ()",
    "axiom cheat : False",
    "elab \"x\" : term => pure (Lean.mkConst ``True)",
    "def helper := 1",
])
def test_code_executing_contribution_refused(snippet):
    with pytest.raises(sandbox.Refused):
        filter_lean(ARROW + "\n" + snippet + "\n")


def test_contribution_without_axiom_report_refused():
    with pytest.raises(sandbox.Refused, match="print axioms"):
        filter_lean(ARROW.replace("#print axioms", "-- "))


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
