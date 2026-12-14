"""The MCP tools. Every Lean command is composed HERE from checked pieces; user text only ever
reaches Lean as the contents of a string literal (`#lmm_elab`, `#lmm_check_term`) or, after the
Lean-side check has accepted it as exactly one allowed term, inside parentheses.
"""

from __future__ import annotations

import json
from typing import Any

from mcp.server.fastmcp import FastMCP
from mcp.types import ToolAnnotations

from . import sandbox
from .config import Config
from .contribute import contribute as do_contribute
from .repl import Repl, ReplError

INSTRUCTIONS = """Lean Mind Map: price a Lean statement against standard constructive principles
(LEM, WLEM, LPO, WLPO, LLPO, MP, FAN_D, BI_D, ACC, DC).

START HERE: elaborate(statement) to see how Lean reads a statement, then price(name=...) or
price(statement=...). graph() returns the principle graph for the loaded environment.
contribute(kind, payload) writes a checked arrow, miss, separation or bridge into your fork
checkout and returns git commands for YOU to run; it never commits or pushes.

Input is a single Lean TERM only. Tactic blocks (`by`), commands (`#eval`, `def`, ...),
`unsafe`, IO and any notation with its own elaborator are refused before elaboration.
Every refusal says what was refused."""

READ = ToolAnnotations(readOnlyHint=True, destructiveHint=False, idempotentHint=True, openWorldHint=False)


class ToolRefused(Exception):
    pass


def build(cfg: Config, repl: Repl, **fastmcp_kwargs) -> FastMCP:
    mcp = FastMCP("lean-mind-map", instructions=INSTRUCTIONS, **fastmcp_kwargs)

    def one_json(reply, key: str) -> dict[str, Any]:
        if reply.errors():
            raise ToolRefused("Lean reported: " + " | ".join(reply.errors())[:4000])
        found = []
        for text in reply.infos():
            try:
                obj = json.loads(text)
            except ValueError:
                continue
            if isinstance(obj, dict) and key in obj:
                found.append(obj)
        if len(found) != 1:
            raise ToolRefused(f"expected exactly one {key} reply from Lean, got {len(found)}")
        return found[0]

    # The configured base axioms reach the core as its own option, so `base_axioms` decides
    # which edges a report may use, exactly as `set_option mindmap.baseAxioms` does in a file.
    base = ",".join(sandbox.constant_name(a) for a in cfg.base_axioms)

    def run(cmd: str):
        try:
            return repl.run(f"set_option maxHeartbeats {cfg.heartbeats} in\n"
                            f"set_option mindmap.baseAxioms {sandbox.lean_string(base)} in\n{cmd}")
        except ReplError as e:
            raise ToolRefused(str(e))

    def checked_term(statement: str) -> str:
        s = sandbox.bound(statement, cfg.max_input_chars, cfg.max_nesting)
        r = one_json(run(f"#lmm_check_term {sandbox.lean_string(s)}"), "lmm_check")
        if not r.get("ok"):
            raise ToolRefused(f"refused: {r.get('reason')}")
        return s

    def scope_suffix(scope: list[str] | None) -> str:
        prefixes = sandbox.scope(scope) or cfg.default_scope
        return (" in " + " ".join(prefixes)) if prefixes else ""

    @mcp.tool(title="Elaborate a statement", annotations=READ)
    def elaborate(statement: str) -> dict[str, Any]:
        """Elaborate one Lean term (usually a Prop) and return how Lean reads it:
        {ok, reason, term, type, is_prop}. Refused input returns ok=false with the reason."""
        try:
            s = sandbox.bound(statement, cfg.max_input_chars, cfg.max_nesting)
        except sandbox.Refused as e:
            return {"lmm_elab": 1, "ok": False, "reason": str(e)}
        return one_json(run(f"#lmm_elab {sandbox.lean_string(s)}"), "lmm_elab")

    @mcp.tool(title="Price a statement", annotations=READ)
    def price(name: str | None = None, statement: str | None = None,
              scope: list[str] | None = None) -> dict[str, Any]:
        """Price a named constant (name=...) or a statement term (statement=...) against the
        principles. Returns the core's JSON report: floor, upper bounds, exact, witness chains
        with their axioms, cited separations with provenance, search nulls and budget warnings.
        scope: module prefixes to mine (default: the configured scope)."""
        if (name is None) == (statement is None):
            raise ToolRefused("give exactly one of name= or statement=")
        suffix = scope_suffix(scope)
        if name is not None:
            cmd = f"#mindmap_price_json {sandbox.constant_name(name)}{suffix}"
        else:
            cmd = f"#mindmap_price_json_type (\n{checked_term(statement)}\n){suffix}"
        return one_json(run(cmd), "lmm_schema")

    @mcp.tool(title="Principle graph", annotations=READ)
    def graph(scope: list[str] | None = None) -> dict[str, Any]:
        """The principle graph for the loaded environment: principles, kernel-checked arrows
        with witnesses and axioms, and cited separations with provenance."""
        return one_json(run(f"#mindmap_graph_json{scope_suffix(scope)}"), "lmm_schema")

    @mcp.tool(title="Prepare a contribution",
              annotations=ToolAnnotations(readOnlyHint=False, destructiveHint=False,
                                          idempotentHint=True, openWorldHint=False))
    def contribute(kind: str, payload: dict[str, Any]) -> dict[str, Any]:
        """Validate and write a contribution into your fork checkout. kind: arrow | miss |
        separation | bridge. Separations, misses and arrow metadata are checked against the
        repository's schemas. Lean source is written as given and NEVER compiled or run here:
        CI compiles it and checks its axioms on the pull request. Returns the files written and
        the git commands and PR text for you to use. Never commits, never pushes."""
        try:
            return do_contribute(cfg, kind, payload)
        except sandbox.Refused as e:
            raise ToolRefused(f"refused: {e}")

    @mcp.tool(title="Server status", annotations=READ)
    def status() -> dict[str, Any]:
        """Configuration and Lean process state: project, toolchain, imports, limits."""
        return {"project_root": str(cfg.project_root), "toolchain": cfg.toolchain,
                "imports": cfg.imports, "default_scope": cfg.default_scope,
                "base_axioms": cfg.base_axioms, "checkout": str(cfg.checkout) if cfg.checkout else None,
                "lean_running": repl.proc is not None and repl.proc.poll() is None,
                "import_seconds": repl.import_seconds,
                "limits": {"query_timeout_s": cfg.query_timeout, "heartbeats": cfg.heartbeats,
                           "memory_mb": cfg.memory_mb, "max_input_chars": cfg.max_input_chars,
                           "max_nesting": cfg.max_nesting}}

    return mcp
