"""lmm-server: setup | serve [--stdio]

    lmm-server setup --project DIR          build the Lean REPL for DIR's toolchain (once)
    lmm-server serve --project DIR [--config FILE] [--port N] [--stdio]

HTTP (the default) listens on 127.0.0.1 only and requires the token it prints at startup, sent
as `Authorization: Bearer <token>`. --stdio speaks MCP over stdin/stdout instead.
"""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

from . import config as config_mod
from .app import build
from .http_guard import Guard, new_token
from .repl import Repl

REPL_URL = "https://github.com/leanprover-community/repl"


def setup(cfg: config_mod.Config) -> int:
    d = cfg.repl_binary.parents[3]
    if not d.exists():
        d.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "--depth", "1", "--branch", cfg.repl_tag, REPL_URL, str(d)], check=True)
    want = cfg.toolchain
    have = (d / "lean-toolchain").read_text(encoding="utf-8").strip()
    if have != want:
        print(f"REPL checkout at {d} is for {have}, the project needs {want}", file=sys.stderr)
        return 1
    subprocess.run(["lake", "build"], cwd=d, check=True)
    print(f"REPL ready: {cfg.repl_binary}")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="lmm-server")
    ap.add_argument("command", choices=["setup", "serve"])
    ap.add_argument("--project", type=Path)
    ap.add_argument("--config", type=Path)
    ap.add_argument("--port", type=int, default=8020)
    ap.add_argument("--stdio", action="store_true")
    a = ap.parse_args(argv)
    cfg = config_mod.load(a.config, a.project)
    if a.command == "setup":
        return setup(cfg)

    repl = Repl(cfg)
    if a.stdio:
        build(cfg, repl).run("stdio")
        return 0

    import uvicorn
    from mcp.server.transport_security import TransportSecuritySettings

    sec = TransportSecuritySettings(
        enable_dns_rebinding_protection=True,
        allowed_hosts=[f"127.0.0.1:{a.port}", f"localhost:{a.port}"],
        allowed_origins=[f"http://127.0.0.1:{a.port}", f"http://localhost:{a.port}"])
    mcp = build(cfg, repl, host="127.0.0.1", port=a.port, transport_security=sec)
    token = new_token()
    print(f"lean-mind-map MCP on http://127.0.0.1:{a.port}/mcp", file=sys.stderr)
    print(f"token (send as 'Authorization: Bearer <token>'): {token}", file=sys.stderr)
    uvicorn.run(Guard(mcp.streamable_http_app(), token, a.port), host="127.0.0.1", port=a.port,
                log_level="warning")
    return 0


if __name__ == "__main__":
    sys.exit(main())
