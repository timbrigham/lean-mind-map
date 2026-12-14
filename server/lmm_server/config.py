"""Server configuration: one TOML file, every field with a default except the project root.

    project_root   the user's Lean project (a Lake package that depends on LeanMindMap)
    checkout       the user's checkout of their fork of lean-mind-map, where `contribute`
                   writes files (the server never runs git in it)
    imports        modules imported once into the warm environment
    default_scope  module prefixes `price` and `graph` search when none is given
"""

from __future__ import annotations

import os
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

REPL_TAG_PREFIX = "v"


def cache_dir() -> Path:
    base = os.environ.get("LOCALAPPDATA") or os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(base) / "lean-mind-map"


@dataclass
class Config:
    project_root: Path
    checkout: Path | None = None
    imports: list[str] = field(default_factory=lambda: ["LeanMindMap"])
    default_scope: list[str] = field(default_factory=list)
    base_axioms: list[str] = field(default_factory=lambda: ["propext", "Quot.sound"])
    import_timeout: float = 300.0
    query_timeout: float = 60.0
    heartbeats: int = 400000
    memory_mb: int = 8192
    max_input_chars: int = 2000
    max_nesting: int = 64
    repl_binary: Path = Path()

    @property
    def toolchain(self) -> str:
        return (self.project_root / "lean-toolchain").read_text(encoding="utf-8").strip()

    @property
    def repl_tag(self) -> str:
        return self.toolchain.split(":", 1)[-1]

    def default_repl_binary(self) -> Path:
        exe = "repl.exe" if os.name == "nt" else "repl"
        return cache_dir() / f"repl-{self.repl_tag}" / ".lake" / "build" / "bin" / exe


def load(path: Path | None, project_root: Path | None = None) -> Config:
    data: dict = {}
    if path is not None:
        data = tomllib.loads(path.read_text(encoding="utf-8"))
    root = project_root or (Path(data["project_root"]) if "project_root" in data else None)
    if root is None:
        raise SystemExit("no project_root: pass --project or set project_root in the config file")
    cfg = Config(project_root=root.resolve())
    for k, v in data.items():
        if k == "project_root":
            continue
        if not hasattr(cfg, k):
            raise SystemExit(f"unknown config key {k!r}")
        setattr(cfg, k, Path(v) if k in ("checkout", "repl_binary") else v)
    if not (cfg.project_root / "lean-toolchain").exists():
        raise SystemExit(f"{cfg.project_root} has no lean-toolchain: not a Lean project")
    if cfg.repl_binary == Path():
        cfg.repl_binary = cfg.default_repl_binary()
    return cfg
