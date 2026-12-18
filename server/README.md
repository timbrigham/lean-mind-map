# Lean Mind Map server

A local [MCP](https://modelcontextprotocol.io) server that lets an AI assistant ask which
principles of constructive reverse mathematics (excluded middle, LPO, WLPO and the others listed
in the main [README](../README.md)) a Lean 4 proposition provably implies, and which imply it.
The project calls that report a statement's *price*. The server runs Lean Mind Map's JSON
commands in the REPL from
[leanprover-community/repl](https://github.com/leanprover-community/repl) and returns their
reports as structured results.

It runs on your machine and listens only on `127.0.0.1`. It sends no telemetry; `setup`
downloads the REPL source once.

Lean Mind Map is an independent project and is not affiliated with or endorsed by the Lean FRO.
Lean is a trademark of Lean Focused Research Organization (FRO), LLC.

## Tools

| Tool | What it does |
|---|---|
| `elaborate(statement)` | Checks a statement (see below) and returns the elaborated term, its type and whether it is a `Prop`. |
| `price(name=…)` or `price(statement=…)` | The report for a declared constant, or for a statement given as a term: floor, upper bounds and exact answers with their witness chains and axioms, and cited separations with their sources. Optional `scope`: module prefixes to mine. |
| `graph(scope=…)` | The principles, the proved arrows between them, and the cited separations. `scope` is optional. |
| `contribute(kind, payload)` | Writes a separation, miss, arrow or bridge file into your fork's checkout. It never runs git and never compiles or runs Lean code (see below). It returns the git commands as argument lists, the commit message, and a pull-request description for you to use. |
| `status()` | The configuration, the limits, and whether the Lean process is running. |

`price` and `graph` return exactly the JSON that the Lean commands `#mindmap_price_json`,
`#mindmap_price_json_type` and `#mindmap_graph_json` print, so the server adds no answers of its
own. Floor, upper-bound and exact answers are checked by the Lean kernel; separations are cited,
not checked, as in the main README.

## What the server checks

**Statements.** A statement is untrusted input. Python first bounds its length, control
characters and bracket nesting (`max_input_chars`, `max_nesting`). The Lean process then parses
it as exactly one term and checks every syntax node against an allow-list, after macro
expansion, before elaborating it: no tactic blocks and no commands. Identifiers written under `IO`,
`EIO`, `BaseIO` and `Lean` are refused, including when written with `_root_`. A statement is
only elaborated, never run, so this last check is defence in depth. An unknown name is an error,
never a silent `sorry`. Each query runs under a heartbeat limit and a timeout, and a query that
times out restarts the Lean process.

**Contributions.** `contribute` checks a separation or a miss against its folder's schema, and
an arrow's metadata against `arrows/schema.json`. It writes Lean source (an arrow or a bridge)
as given and does **not** compile it: compiling a Lean file can run code the file contains, and
no text filter makes that safe. The repository's CI compiles each contributed arrow and checks
its axioms on the pull request; maintainers should also check that a pull request does not
change `ci/` or the workflow, since CI runs the pull request's own copy of both. A bridge needs
its target project to build, so CI does not build it; its pull request should include the
`#print axioms` output instead. Read any Lean source before you compile it yourself.

The git commands come back as lists of arguments (`git_argv`), so text from a payload is never
part of a shell command line. Run them with a tool that starts a program without a shell (on
Windows, make sure `git` resolves to `git.exe`, not a `.cmd` or `.bat` wrapper, which hands its
arguments to cmd). To commit by hand, save `commit_message` to a file and run
`git commit -F <file>`. `commit_message`, `pr_title` and `pr_body` all carry text from the
payload: never paste any of them into a shell command line, for example as
`gh pr create --title …`; pass them through a file (`--body-file`) instead. No single quoting
rule is safe in bash, PowerShell and cmd alike.

**HTTP.** Each request must carry the token the server prints at start-up, in an
`Authorization: Bearer <token>` header (or `X-LMM-Token: <token>`). Requests whose `Host` or
`Origin` is not the local address are refused. The token is new at every start. With `--stdio`
there is no token and no HTTP check: the client that starts the process is the only caller.

**Memory.** On Linux and other POSIX systems the Lean process runs under an address-space limit
(`memory_mb`). This has not been tested on macOS. Windows has no such limit.

## Install and run

Needs:

- Python 3.11 or later;
- a built copy of this repository, or of a project that depends on LeanMindMap, with its Lean
  toolchain installed through elan, and `lake` on the PATH;
- `git` and network access for `setup`, which clones leanprover-community/repl at the tag that
  matches your `lean-toolchain`. A release-candidate or nightly toolchain may have no matching
  tag.

```
pip install ./server
lmm-server setup --project .     # builds the REPL for the project's toolchain, once
lmm-server serve --project .     # HTTP on 127.0.0.1:8020; prints the URL and the token
lmm-server serve --project . --stdio
```

`setup` builds the REPL in a cache directory: `%LOCALAPPDATA%\lean-mind-map` on Windows,
otherwise `$XDG_CACHE_HOME/lean-mind-map` or `~/.cache/lean-mind-map`. `--port` changes the
port.

To connect an MCP client over HTTP, give it the URL `http://127.0.0.1:8020/mcp` and the header
`Authorization: Bearer <token>`, using the token printed at start-up. Update the token in the
client after each restart. A client that starts servers itself can run
`lmm-server serve --project <path> --stdio` instead.

To price a project's own theorems, point `--project` at that project (it must depend on
LeanMindMap and be built), and list its modules in `imports` in a config file. Keep
`"LeanMindMap"` in that list.

## Configuration

`--config file.toml` sets any of these keys; `--project` overrides `project_root`. Relative
paths are read from the working directory, not from the config file's folder.

| Key | Default | Meaning |
|---|---|---|
| `project_root` | none | the Lean project the REPL runs in |
| `imports` | `["LeanMindMap"]` | modules imported once at start-up; setting it replaces the default |
| `default_scope` | `[]` | module prefixes mined when a query gives none (empty: everything outside the toolchain) |
| `checkout` | none | your fork's working copy, for `contribute`; without it, `contribute` refuses |
| `base_axioms` | `["propext", "Quot.sound"]` | the axioms an edge's witness may use; passed to every query as `set_option mindmap.baseAxioms` |
| `import_timeout`, `query_timeout` | `300`, `60` | seconds |
| `heartbeats` | `400000` | Lean heartbeat limit per query |
| `memory_mb` | `8192` | address-space limit for the Lean process (POSIX only) |
| `max_input_chars`, `max_nesting` | `2000`, `64` | input bounds |
| `repl_binary` | in the cache directory | a REPL built elsewhere |

An unknown key is an error.

## Tests

```
pip install "./server[test]"
cd server && python -m pytest -q
```

The tests cover the input bounds, the allow-list (including attempts to bring in a tactic block,
a command, or `IO` with and without `_root_`), the HTTP checks, and `contribute`: it must write
a known code-running payload without ever starting a process, check arrow metadata against the
schema, and keep payload text out of every command except as one whole argument. They also run `price` and `graph`
end to end. The Lean tests are skipped unless `lmm-server setup` has been run. Running from
`server/` tests the source tree; the install steps above are what a user runs.
