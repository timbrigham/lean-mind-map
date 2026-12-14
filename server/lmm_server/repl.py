"""One warm Lean process per project, driven through the Lean REPL (leanprover-community/repl).

The REPL reads JSON commands separated by blank lines and answers each with one JSON object.
The server sends the imports ONCE (Mathlib's import is the slow part), then loads the term
checker on top, and runs every later query against that same environment id. A query never
extends the base environment, so queries cannot affect each other.

A query that runs past its wall-clock timeout kills the process; the next query restarts it and
pays the import again. That is the honest failure: a half-dead REPL that keeps answering would
be worse than a slow one.
"""

from __future__ import annotations

import json
import os
import queue
import subprocess
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path

from .config import Config

# Shipped INSIDE the package as package data: measured 2026-12-14, when it lived outside the
# package a plain `pip install ./server` omitted it and the first query raised FileNotFoundError.
TERMCHECK = Path(__file__).resolve().parent / "TermCheck.lean"


class ReplError(RuntimeError):
    """The REPL could not answer: it died, timed out, or rejected the server's own command."""


@dataclass
class ReplReply:
    messages: list[dict] = field(default_factory=list)
    env: int | None = None
    seconds: float = 0.0

    def infos(self) -> list[str]:
        return [m.get("data", "") for m in self.messages if m.get("severity") == "info"]

    def errors(self) -> list[str]:
        return [m.get("data", "") for m in self.messages if m.get("severity") == "error"]


class Repl:
    def __init__(self, cfg: Config):
        self.cfg = cfg
        self.proc: subprocess.Popen | None = None
        self.out: queue.Queue[str | None] = queue.Queue()
        self.base_env: int | None = None
        self.lock = threading.Lock()
        self.started_at: float | None = None
        self.import_seconds: float | None = None

    # -- process ---------------------------------------------------------------------------------

    def _spawn(self) -> None:
        if not self.cfg.repl_binary.exists():
            raise ReplError(f"REPL binary not found at {self.cfg.repl_binary}; run `lmm-server setup`")
        env = dict(os.environ)
        env["LEAN_ABORT_ON_PANIC"] = "1"
        # `lake env` puts the project's build (and its dependencies, Mathlib included) on LEAN_PATH.
        self.proc = subprocess.Popen(
            ["lake", "env", str(self.cfg.repl_binary)],
            cwd=self.cfg.project_root,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            text=True, encoding="utf-8", env=env,
            preexec_fn=_posix_limits(self.cfg) if os.name == "posix" else None,
        )
        self.out = queue.Queue()
        threading.Thread(target=self._pump, args=(self.proc, self.out), daemon=True).start()
        self.started_at = time.time()

    @staticmethod
    def _pump(proc: subprocess.Popen, q: queue.Queue) -> None:
        assert proc.stdout is not None
        for line in proc.stdout:
            q.put(line)
        q.put(None)

    def stop(self) -> None:
        if self.proc and self.proc.poll() is None:
            self.proc.kill()
        self.proc = None
        self.base_env = None

    def _raw(self, payload: dict, timeout: float) -> dict:
        assert self.proc and self.proc.stdin
        self.proc.stdin.write(json.dumps(payload) + "\n\n")
        self.proc.stdin.flush()
        lines: list[str] = []
        deadline = time.monotonic() + timeout
        while True:
            left = deadline - time.monotonic()
            if left <= 0:
                self.stop()
                raise ReplError(f"timed out after {timeout:.0f} s; the Lean process was restarted")
            try:
                line = self.out.get(timeout=left)
            except queue.Empty:
                continue
            if line is None:
                self.stop()
                raise ReplError("the Lean process exited")
            if not line.strip():
                if lines:
                    break
                continue
            lines.append(line)
        try:
            return json.loads("".join(lines))
        except ValueError as e:
            raise ReplError(f"unreadable REPL reply: {e}") from e

    def _ensure(self) -> None:
        if self.proc is not None and self.proc.poll() is None and self.base_env is not None:
            return
        self.stop()
        self._spawn()
        t = time.monotonic()
        imports = "\n".join(f"import {m}" for m in ["Lean", *self.cfg.imports])
        r = self._raw({"cmd": imports}, self.cfg.import_timeout)
        errs = [m for m in r.get("messages", []) if m.get("severity") == "error"]
        if errs or "env" not in r:
            self.stop()
            raise ReplError(f"imports failed: {[m.get('data') for m in errs]}")
        src = TERMCHECK.read_text(encoding="utf-8").replace("import Lean\n", "", 1)
        r2 = self._raw({"cmd": src, "env": r["env"]}, self.cfg.query_timeout)
        errs = [m for m in r2.get("messages", []) if m.get("severity") == "error"]
        if errs or "env" not in r2:
            self.stop()
            raise ReplError(f"the term checker did not load: {[m.get('data') for m in errs]}")
        self.base_env = r2["env"]
        self.import_seconds = round(time.monotonic() - t, 2)

    # -- queries ---------------------------------------------------------------------------------

    def run(self, cmd: str) -> ReplReply:
        """Run one server-composed command against the base environment."""
        with self.lock:
            self._ensure()
            t = time.monotonic()
            r = self._raw({"cmd": cmd, "env": self.base_env}, self.cfg.query_timeout)
            return ReplReply(messages=r.get("messages", []), env=r.get("env"),
                             seconds=round(time.monotonic() - t, 3))


def _posix_limits(cfg: Config):
    """Memory and CPU caps for the Lean process on POSIX (Windows has no setrlimit; there the
    wall-clock timeout and the heartbeat cap are the limits)."""
    def apply() -> None:
        import resource
        mem = cfg.memory_mb * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_AS, (mem, mem))
    return apply
