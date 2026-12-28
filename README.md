# Lean Mind Map

Lean Mind Map reports which principles of constructive reverse mathematics a Lean 4 proposition
provably implies and which imply it, with kernel-checked chains. It reads the theorems in a Lean
environment as implications between statements and searches them; the report on one statement
is called its price, after the command `#mindmap_price`. The Lean package is `LeanMindMap`.

Lean Mind Map is an independent project and is not affiliated with or endorsed by the Lean FRO.
Lean is a trademark of Lean Focused Research Organization (FRO), LLC.

## Who this is for

People who write Lean and care which non-constructive principles their results depend on: whether
a lemma needs excluded middle, or only something weaker such as LPO or Markov's principle. That is
a narrow group, on purpose.

A worked result: `LeanMindMap/Examples/CReal.lean` defines choice-free real numbers and four
statements about them (trichotomy, decidable equality, the sign split, and "nonzero implies
apart"). The tool reports each one as exactly equivalent to LPO, WLPO, LLPO and MP, and `lake build`
checks all four in the tests.

It is a framework, not a finished tool. Most of the rules it needs (implications proved between
statements and principles, and cited non-implications) are not written yet:
[GAPS.md](GAPS.md) lists them, and [CONTRIBUTING.md](CONTRIBUTING.md) says how to add one or
report a wrong result. This repository was written with an AI coding assistant (Claude), under
the maintainer's direction; CONTRIBUTING.md says what that means for checking it.

## What a report says

```lean
import LeanMindMap
import MyProject

#mindmap_price MyProject.someTheorem in MyProject
```

The report has these parts:

- **floor**: principles the statement implies (a chain `S → … → P` was located);
- **upper bounds**: principles that imply the statement (a chain `P → … → S`);
- **exact**: a principle that is both. This is claimed only when both chains were composed into
  proof terms and the assembled `S ↔ P` passed the Lean kernel. A pair of principles can be exact
  too: two principles that the statement implies and that together imply it, with `S ↔ P ∧ Q`
  checked the same way. A pair can be listed next to a single principle that it is equivalent to;
- **proof axioms**: `#print axioms` for the named proof, and for any outright proofs located;
- **conditional** floor and upper bounds: chains that need a side hypothesis, which is printed;
- the **witness chain** behind each answer (theorem names, with `.mp`/`.mpr` for iff steps),
  plus the axioms that chain uses;
- **separations (CITED, not kernel-checked)**: principles the statement does not imply, or that
  do not imply it, derived from the cited non-implications in `separations/` (see below);
- **carrier**: the axioms of the statement's own type (not of any proof), with one line per
  constant they come through when they go outside the base; the JSON's `carrier` object lists the
  same. The report's last line is a summary: floor, upper bounds, exact, and the carrier verdict,
  with a `CARRIER:` call-out when the type goes outside the base. A statement over Mathlib's
  `ℝ`, or over core `Rat` on this toolchain, uses `Classical.choice` in the statement itself, so
  a search null for it may reflect the carrier rather than the statement.
  `LeanMindMap/Examples/CReal.lean` is an example of a carrier that stays within the base.

Floor, upper-bound and exact answers are kernel-checked: each comes from a composed proof term
that the kernel accepts. The separations section is cited, never checked: each derived
non-implication rests on one cited entry plus kernel-checked arrows, and holds over that entry's
base theory only if those arrows are valid there. The arrows may use the base axioms
(`propext` and `Quot.sound` by default, or the set `mindmap.baseAxioms` names instead) and Lean's
impredicative `Prop`; under `mindmap.allowOutsideBase true`, arrows that use `Classical.choice`
also feed the derivation. A chain that does not compose is printed as `FAILED to check`, never as a result. An empty answer is printed as
`search null (no path located in N edges; …)`: no path was found within the search bounds, which
is not a proof that no path exists.

## How it works

1. **Mining.** Each theorem `∀ x₁ … xₙ, C` in scope gives one edge per split into hypotheses no
   later binder depends on, `H₁ → … → Hₖ → C`. An `Iff` gives an edge in each direction. Data
   hypotheses (a function into `Bool`, a subtype) are kept as hypotheses.
   A theorem that first quantifies over types is also **instantiated** at the types the
   principles mention (`Prop`, `Bool`, `Nat`, `Nat → Bool`, plus the closed types in each
   registered principle's statement); its instance arguments are synthesized under a budget.
   An instantiated edge is labelled with its instance, for example `(instantiated α := Prop)`,
   and its answer holds for that instance only. The statement being priced is instantiated in
   the same way: an instance's floor transfers to the statement (it implies the instance), an
   instance's upper bound never does, and the report prices each instance on its own line.
   `set_option mindmap.instantiate false` turns this off.
   Instantiation is most of the mining cost, so mined theorems are instantiated only when at
   most `mindmap.instantiateMinedMax` theorems are in scope (20000 by default; 0 for no limit).
   Above that (for example `in … Mathlib`), mined theorems are mined as stated only. The statement
   being priced is still instantiated. The report then opens with a warning that its search
   nulls may be incomplete, and its summary line says so; the slice header and the JSON
   (`budget_warnings`, of price and graph) say so too. The limit counts all theorems in
   scope; the cost is in the type-quantified ones.
2. **Matching.** Two statements match when they are definitionally equal at default transparency,
   each read at fresh universe levels. A project's own statement of a principle is found either by
   this unfolding or through a **bridge** (see `bridges/`).
3. **Search.** A breadth-first search runs forward and backward from the statement over the
   single-hypothesis edges, bounded by `set_option mindmap.maxDepth` and `mindmap.maxNodes`.
   Edges are visited in a fixed order (by witness name, after any found through a pair or a given
   principle), so the reported chain does not depend on how the environment was enumerated. A
   **shape-key index** skips pairs that cannot be definitionally equal. The key is the binder count
   and the head of the body, taken after unfolding at default transparency. Every remaining pair is
   still decided by definitional matching. `set_option mindmap.index false` turns the index off (the
   reference path), and the tests check that both paths print identical reports.
   Each match, each theorem mined and each instance synthesis runs under its own heartbeat
   budget (`mindmap.matchHeartbeats`); the command as a whole has no global limit. A step that
   exhausts its budget is counted, and the report opens with a warning that its search nulls
   may be incomplete. `#mindmap_table` gives no such warning. A definition that is very slow to
   unfold can use the whole budget at every step that tries it, so a report that meets one can
   take many minutes; a smaller budget shortens that, and may miss matches.
4. **The base-axiom rule.** In a classical library excluded middle is itself a theorem
   (`Classical.em`, from `Classical.choice`), so `A → LEM` can be proved for any `A` by ignoring
   `A`. Such an edge says nothing about `A`. An edge is therefore used only when its witness's
   axioms lie within the base set, `set_option mindmap.baseAxioms "propext,Quot.sound"` by
   default. An edge whose witness uses anything else is never traversed; when the search matches
   one, the report lists it under "matched edges NOT used", with the axioms that excluded it.
   `mindmap.allowOutsideBase true` lifts the rule, and the tests show that doing so makes LEM
   "exact" for an arbitrary statement. Each answer prints the chain's axioms (the union over its
   witnesses) and the composed term's axioms.
5. **Checking.** Each located chain is composed into a term, then sent to the kernel as an
   auxiliary declaration, which is not kept. When a chain specializes the statement's universe
   parameters (for example, a theorem over `Type u` that reaches a principle stated at `Type`),
   the report names the specialization.
6. **Separations.** The cited entries in `separations/` are loaded and validated against
   `separations/schema.json` (a file that does not validate is an error naming the file), then
   closed under two sound rules over the proved arrows. R1: `X → Y` proved and `X ↛ Z` cited
   give `Y ↛ Z`. R2: `X ↛ Z` cited and `W → Z` proved give `X ↛ W`. A derived fact that
   contradicts a proved arrow stops the command with `CONFLICT`. An entry with non-empty
   `conditions`, and everything derived from it, is reported in a separate conditional section
   and never used unconditionally. The folder is found next to the LeanMindMap package, so it
   works from a downstream project; `set_option mindmap.separationsDir "<dir>"` overrides it (a
   relative path is read from the working directory). A report that could not find the folder
   says `not loaded`.

Scope: with no `in …` clause, every module outside the toolchain (`Init`, `Lean`, `Std`, `Lake`)
and outside the tool's own implementation is mined. The principles, the arrows and the current
file are always mined. Out-of-scope modules are skipped before any of their constants is looked
at. `set_option mindmap.profile true` adds per-stage timings to the report.
`set_option mindmap.logFile "<file>"` appends timings to a file while a price or table command runs:
one line when each stage or table row starts and one when it ends, with its time in milliseconds. A
stage that is still running, that failed or that was stopped has a start line and no end line. The
report does not change, and the time to print it is not included. A log line that cannot be
written (a missing folder, or a file that other programs keep locked for about a second in all) ends
the log of that command. The command goes on, and gives one warning when it finishes; if it fails, only
its own error is shown. The other commands are not logged.

## Principles

`LeanMindMap/Principles.lean` states fifteen principles, all in `Prop`: LEM, WLEM, LPO, WLPO,
LLPO, Markov's principle, disjunctive Markov's principle (MP∨), the decidable fan theorem (FAN_D),
the fan theorem for c-bars (FAN_C), decidable bar induction, countable choice, dependent choice,
unique choice (AC!), unique choice into `Bool` (AC!_Bool) and choice on `Bool` (AC_Bool). LEM and
WLEM quantify over propositions; LPO, WLPO, LLPO, the two Markov principles and the fan theorems
over `Nat → Bool`; bar induction over `Nat → Nat`; the choice principles over types in `Type`
(choice on `Bool` over predicates on `Bool`). The forms of the first six, of MP∨, of countable and
dependent choice, and of the fan theorems (introduction to chapter 3, page 51, with Bool-valued
bars) follow Diener's *Constructive Reverse Mathematics* (arXiv:1804.05495); decidable bar induction
follows Kawai (arXiv:1808.04082, section 5.1); unique choice is functional relation reification
as in the Rocq standard library's `Logic/ChoiceFacts.v`. A project can register its own
principle with `mindmap_principle "label" Its.Decl`.

`LeanMindMap/Arrows.lean` proves a basic set of implications among them, none using
`Classical.choice`; `LeanMindMapTest/Arrows.lean` locks each footprint with `#print axioms`.

`LeanMindMap/Fan.lean` adds the fan family: FAN_C implies FAN_D; FAN_D is equivalent to uniform
continuity of every Boolean test on Cantor space that is constant past a decidable bar
(`UCDecBarred`, a Boolean form of Berger's MUC equivalence); and FAN_C implies uniform
continuity of every pointwise continuous Boolean test (`UCBool`), which implies FAN_D. `UCBool`
is listed as equivalent to FAN_C in the literature (Diener, Proposition 3.4.1), and is equivalent
to its ℕ-valued form `UCNat`. `UCBool → FAN_C` is proved only given unique choice from Cantor
space to ℕ (`fanC_of_ucBool_of_uniqueChoice`, which the tool reports as a conditional answer), so
the tool reports `UCBool` with floor FAN_D, upper bound FAN_C and no exact principle. The
earlier proofs these follow or cite are in `priorart/`.

## Running it

```
lake build                 # builds the tool and runs the tests
```

To use it on a project, add LeanMindMap as a dependency, import it with the project's modules in
a scratch file, and call `#mindmap_price`. The core depends only on Lean itself: no Mathlib and
no Batteries. `#mindmap_graph "graph/edges.json"` writes the principle-to-principle edges in scope.
`#mindmap_price_json`, `#mindmap_price_json_type (<term>)` and `#mindmap_graph_json` print the
same reports as one JSON object each, for programs (the MCP server in `server/` uses them,
driving Lean through the Lean REPL, leanprover-community/repl).

`#mindmap_table S₁ S₂ … (in Mod …)?` prints one row per statement: floor, upper bounds, exact,
an **exact pair** `S ↔ P ∧ Q` when one is proved, and, for each principle in the option
`mindmap.tableGiven` (default `LEM,AC!_Bool,AC!`), **what is left once that principle is free**:
`free`, `exact Q` (with the weakest residue first and equivalent ones after it), `between`, or `not
located`. Under a principle `P`, each answer is kernel-checked as `P → (S → Q)`, `P → (Q → S)` or
`P → (S ↔ Q)`; principles `P` proves on its own are left out of the floor, since every statement
would carry them. The option `mindmap.tableExclude` names theorems the table must not use, to check
whether a row is derived from its pieces rather than read off its own iff. A lemma that matched but
was refused, because its witness uses axioms outside the base, is named with those axioms: under the
row whose search met it, or under the header if it was met while working out what a given principle
implies (not if it was met while ordering the principles among themselves). `#mindmap_table_json`
prints the same rows as JSON. Details and limits: the module note of `LeanMindMap/Table.lean`.

`#mindmap_price_at S (in Mod …)?` prices a statement about every type, `S : ∀ (α : Type) [insts],
body` (or a family `(α : Type) → … → Prop`), at a **fixed but arbitrary carrier** `α`, against
**operators** at `α`: decided, weakly decided and `¬¬`-stable equality, and per-type LPO and WLPO
(`LeanMindMap/Operators.lean`), plus any registered with `mindmap_operator "label" decl`. The local
price is lifted to a global one through **witness carriers**, types built from a proposition `q`
with a proved calibration `Op (C q) → Φ q` (registered with `mindmap_witness`). Every hypothesis of
the statement must be proved at `C q` inside the composed term; when one is not, the report says
`no lift … is not shown to satisfy …`, and nothing is lifted. Local answers are checked as
`∀ α [insts], body → Op α` and the converse; global ones as `S → P` and `P → S`. Details and limits:
the module note of `LeanMindMap/PriceAt.lean`.

`#mindmap_slice Some.Prefix to "file"` prices a whole library slice from the principles' side:
for each principle, the statements located that imply it and that it implies, with chains, plus
edge counts split by witness footprint. Its output has no timings, so it serves as a **golden
baseline**. `LeanMindMapTest/golden/run-slice.ps1` re-runs the `Mathlib.Order` slice against a
Mathlib build and prints how many lines were added, removed and changed against
`LeanMindMapTest/golden/MathlibOrder.golden`. Any change in the answers is a finding: either a
regression, or an improvement to accept with `-Update`. Cases the slice exposes become named
tests in `LeanMindMapTest/Regressions.lean`.

### Large scopes: the edge cache

Mining a large scope is slow because of instantiation (about 9 ms a theorem over Mathlib), so
above `mindmap.instantiateMinedMax` theorems it is skipped (see above). An **edge cache** brings
it back: the mining is done once, in parallel build jobs, and stored in `.olean` files.

```
lake exe mindmap-cache MyProject      # writes MindMapCache.lean and MindMapCache/J1.lean, …
lake build MindMapCache               # mines; rebuilds a job when anything it imports changes
```

The generator takes the modules the price files import, counts the theorems in each module, and
writes job files of up to 20000 theorems each (`--target N`; a larger module gets a job of its
own), plus the library's root `MindMapCache.lean`. Add the library to the lakefile once
(`[[lean_lib]] name = "MindMapCache"`; the generator prints this), commit the generated files,
and import `MindMapCache` in price files next to the same imports. Each job holds the whole import
set in memory; to limit memory, build a few jobs at a time first
(`lake build MindMapCache.J1 MindMapCache.J2`).

A price reads a module's edges from the cache only when they were mined in the same context: the
same imported modules, with the same compiled files (`.olean`, `.olean.server` and
`.olean.private`, each by its content hash: the one Lake keeps beside it, or computed the same way
from the file's bytes when that hash file is older than the file), the same instances (including those the price file declares or
opens), the same reducibility changes made outside a constant's own module, and the same
instantiation types and unification and budget options. Otherwise the entry is refused and the
module mined live, and the report says how many modules it read from the cache and how many it
refused. So when any imported module's compiled files change, every job is refused until
`lake build MindMapCache` rebuilds it, and since every job imports the whole project, that
re-mines every job. The other remedies, which the report also names: `lake lean` instead of
`lake env lean` when the lakefile sets options; regenerating the jobs when the price file imports
other modules. A compiled file touched or copied without a change keeps its stamp.
Instances, options and `open`s of the price file itself always refuse the cache: put them in an
imported module. `set_option mindmap.useCache false` mines everything live.
`ci/run_cache_e2e.py` changes a fixture project after its cache was built and checks each case.

Not covered by the key: unification hints declared in the price file, options outside the list
in `cacheKeyOptions`, and an older compiled file copied back into the build folder with its old
modification time kept (`cp -p`, a restored backup), which Lake's own hash files miss too. Near
the per-step budget, whether a theorem exhausts it can depend on what was mined before it, so a
cached result can differ from live mining there.

Measured on one Mathlib-wide price (ZeroParadox plus Mathlib, about 163,000 theorems), before
the key covered compiled files and the price file's own context: 24 s from the cache with every
theorem instantiated, against 31 s live without instantiation. Computing the key over the
6,209 modules such a file imports took 1.2 to 1.6 s in repeated runs, and 32 s in one run made
about two hours after the previous run of that size. The cache was eight jobs of 2.4 to 11.6 minutes each (41 minutes in all), and 1.7 GB of
`.olean` files.

## Layout

| Path | Contents |
|---|---|
| `LeanMindMap/Principles.lean` | the principles (the `principles/` of the design) |
| `LeanMindMap/Arrows.lean` | proved implications between them (the `arrows/` of the design) |
| `LeanMindMap/Fan.lean` | the fan family: FAN_C → FAN_D, FAN_D ↔ `UCDecBarred`, FAN_C → `UCBool` → FAN_D, `UCBool` ↔ `UCNat`, `UCBool` → FAN_C given unique choice, all mined like the arrows |
| `LeanMindMap/Mine.lean` | the miner, matcher, principle registry and options |
| `LeanMindMap/Separations.lean` | loads and validates `separations/` (`mindmap.separationsDir`) |
| `LeanMindMap/CacheGen.lean` | the edge-cache jobs: `#mindmap_cache_modules`, `#mindmap_cache_root`, and the plan `lake exe mindmap-cache` (`tools/LmmCacheGen.lean`) writes |
| `LeanMindMap/Price.lean` | `#mindmap_price`, `mindmap_principle`, `#mindmap_graph`, the R1/R2 closure, and the JSON commands `#mindmap_price_json`, `#mindmap_price_json_type`, `#mindmap_graph_json` |
| `LeanMindMap/Table.lean` | `#mindmap_table` and `#mindmap_table_json`: one row per statement, with exact pairs and prices under a hypothesis |
| `LeanMindMap/Operators.lean` | operators at one carrier, the witness carriers `BoolQ q` and `PLift q` with their calibrations, and the arrows the lifts use |
| `LeanMindMap/PriceAt.lean` | `#mindmap_price_at`, `mindmap_operator`, `mindmap_witness`: pricing at one carrier, and the lift to a global price |
| `LeanMindMap/Examples/CReal.lean` | a worked example, not imported by `LeanMindMap`: four statements about choice-free constructive reals (trichotomy, decidable equality, the sign split, apartness from nonzero), each proved equivalent to LPO, WLPO, LLPO or MP; priced with `in LeanMindMap.Examples` |
| `LeanMindMapTest/` | tests: principles priced against each other, plus controls and regressions |
| `LeanMindMapTest/golden/` | golden slice reports and the script that diffs a re-run against them |
| `bridges/` | per-project iff files translating a project's principles into ours |
| `separations/` | cited non-implications, one JSON file each (`separations/schema.json`), read by the price report |
| `misses/` | reported wrong or missing answers, one JSON file each (`misses/schema.json`); a resolved one points at its arrow |
| `arrows/` | contributed reductions (a library statement to a principle), `<hash>.lean` plus `<hash>.json` provenance |
| `priorart/` | earlier proofs of relations the tool knows, in formal libraries (pinned commit, declarations, license) and papers, one JSON file each (`priorart/schema.json`); not read by the price report |
| `graph/` | generated output (`principles.json`, built by CI and uploaded as an artifact); not tracked |
| `server/` | a local MCP server over the JSON commands (elaborate, price, graph, contribute), built on the Lean REPL (leanprover-community/repl) |
| `ci/` | content and axiom checks run by CI |
| `AGENTS.md` | instructions for an AI coding agent writing a bridge |

## CI gates

The hygiene, content and core jobs run on every pull request and on every push to main, the core
job waits for hygiene, and the mathlib job runs after all three when they pass; drift runs on a
schedule. A failing run marks the pull request red; whether that blocks merging depends on the
repository's branch protection settings.

- **hygiene** scans every file in the repository whatever its name or extension (`.gitattributes`,
  `.gitignore`, `lean-toolchain`, `LICENSE` and the `.golden` files included), outside `.lake/`
  and `graph/` at the top level only, and outside the version control folder and the cache folders
  `__pycache__`, `.pytest_cache` and `node_modules` at any depth. A file that contains a NUL byte
  is treated as binary and skipped. A text file in UTF-16 contains NUL bytes and is therefore
  skipped, not flagged. Each scanned file must be valid UTF-8 without a byte-order mark, use LF
  line endings (CR is allowed only where `.gitattributes` declares `eol=crlf`) and end with a
  newline. The Lean files in `arrows/` are exempt from the final-newline rule only, because their
  names are the hash of their exact bytes. No file may contain a merge-conflict marker, one of a
  fixed list of private path and identifier strings, or an e-mail address other than the Anthropic
  no-reply one. The leak check is case-sensitive and runs against a fixed string list; it is not a
  secret scanner. Every relative link in a Markdown file, in the `[text](target)` or reference
  form, must resolve to an existing file or folder; link targets that contain spaces are not
  checked. In the Lean files under `LeanMindMap/` and `LeanMindMapTest/` and in the root files
  `LeanMindMap.lean`, `LeanMindMapTest.lean` and `LeanMindMapGuards.lean`, a text pattern match
  rejects the words `sorry`, `admit`, `axiom`, `native_decide`, `decide +native` and
  `skipKernelTC`, and `extern` or `implemented_by` anywhere inside an attribute list, outside
  comments and string text; code inside a string's `{...}` interpolation is scanned. This scan is
  a text match and can be evaded: by a metaprogram, and by lexing tricks that it does not model.
  It models nested block comments, the character that Lean consumes after `/-`, and raw strings
  (`r"..."` and `r#"..."#`), and no more. Its findings still fail the job, but it is advisory. The
  authoritative checks are the kernel-level guards written in Lean, in `LeanMindMapGuards.lean`,
  which the **core** job runs through `lake build`. It is a library of its own because it imports
  both roots, `LeanMindMap` and `LeanMindMapTest`, and it checks every loaded module that does not
  come from the Lean toolchain, the two root modules included. A module counts as the toolchain's
  only when both hold: its `.olean` file lies under the toolchain's own library folder, and its
  root is one of the fixed toolchain roots (`Init`, `Std`, `Lean`, `Lake` and `LeanExport`). That
  list is a deliberate subset of what the toolchain's folder holds, so importing any other
  toolchain root, such as `LeanChecker`, fails the build until the list is widened on purpose. The
  place alone is not trusted, because a package can be made to build into that folder, and the
  name alone is not trusted either. A loaded module whose `.olean` lies in that folder under any
  other root fails the build, and so does a module that has a toolchain root but whose file lies
  elsewhere. A loaded module that is not the toolchain's and whose first name component is neither
  `LeanMindMap` nor `LeanMindMapTest` fails the build as an unguarded local module root, so a new
  local library cannot be imported unwalked. Every local module must also be loaded from this
  repository's own build output, the file `.lake/build/lib/lean/<module path>.olean`. The
  build-output check rules out a copy loaded from outside the build folder; a decoy source
  directory is ruled out by the pinned lakefile (hygiene), not by the guard. The hygiene scan
  refuses dependencies outright for now (finding code `deps`): a `lake-manifest.json` that lists a
  package, a `lakefile.lean`, and any `lakefile.toml` other than the root one, at any depth
  outside the skipped folders, vendor folders included. The root `lakefile.toml` is pinned to its
  current shape, key by key and value by value. The `env/` project that the mathlib job generates
  at CI time, which requires Mathlib, lies outside the repository tree and is not scanned. The
  guard's classification is not part of Lake's build trace, so after a dependency move a local
  rebuild needs a clean build (`lake clean`, or remove `.lake/build`). CI builds from scratch: the
  hygiene job runs the scan with `--ci`, which fails on any path under a top-level `.lake/`
  (finding code `build`), and every job that runs Lake starts by failing if `.lake` exists, so a
  committed build folder, with a forged trace that would make Lake reuse a clean output for a
  changed source, fails the run. A text check (code `ci`) fails a workflow job that runs Lake
  without that step. Axioms: no constant may be an axiom declared there, or depend on any axiom
  other than `propext`, `Classical.choice` and `Quot.sound`. That catches `sorryAx`, and the
  auxiliary axiom that `native_decide` declares for its result. A test that needs an axiom or a
  `sorry` on purpose has to build it inside `withoutModifyingEnv`, as the controls in
  `LeanMindMapGuards.lean` do. Replay: every safe, non-partial constant is re-checked by the
  kernel (constructors and recursors by comparison with the regenerated ones); unsafe and partial constants are skipped, and no safe
  declaration can refer to them in the kernel. All local modules are replayed in one pass, on top
  of a single import of the toolchain's modules (`Lean.Kernel.Environment.replay`), so that memory
  does not grow with the number of modules; a constant that refers to a name found neither in the
  toolchain nor among the local constants is rejected, and a declaration that was added with
  kernel checking switched off (`debug.skipKernelTC`) is rejected for real, not only by the text
  scan. The count that the guard prints is of the constants actually replayed. The guard also
  fails on any unsafe or partial constant declared in the core or the tests that is not on an
  explicit allow-list of names, and on a stale entry in that list; the list holds the compiler's
  `_unsafe_rec` companions of the `partial def`s, and the guard reports how many there are.
  `implemented_by` can still route compiled code to them, which only the text scan sees, and the
  list fixes names, not bodies. Coverage: every `.lean` file under `LeanMindMap/`,
  `LeanMindMapTest/` and `tools/`, at any depth, must be the source of a loaded module, or be
  named in a list of standalone drivers by its exact relative path (never by folder: the golden
  and graph drivers and the measuring program are listed one by one). A file is matched to a
  module by the path that Lean derives from the module name, and not by comparing names, so a file
  such as `Arrows.leanx.lean` is not taken for `Arrows`; the loaded modules are the ones Lean
  resolved from the import lines, so no comment or string trick in a source file can hide a file.
  A stale or loaded entry in the standalone list is a failure, and `LeanMindMapGuards/` must hold
  no `.lean` file at all. The library's build trace includes the three source folders, so a new
  file anywhere in them makes the guard run again. Outside the walk and the replay are the
  standalone drivers and `LeanMindMapGuards.lean` itself. Limit: the guards test what is declared
  and imported, not what a metaprogram does outside the environment. The attributes `extern` and
  `implemented_by` change compiled code, not what the kernel checks, so only the text scan looks
  for them. The mathlib job runs `lake update` with `--keep-toolchain`, so a Mathlib pin cannot
  move it off the repository's toolchain. The scan of the workflow files is a line-based text
  match: it reports a line with `lake update` and no `--keep-toolchain`, and it does not see
  options between `lake` and `update`, line continuations, or a flag that appears only in a
  comment. Finally, hygiene plants one defect of each kind in a copy of the repository and
  requires the checker to fail on it, and to name the planted file. The hygiene controls cover
  each finding type of the hygiene checker: encoding, conflict markers, leaks, each banned Lean
  word and attribute (including in the root files, in a nested `graph/` folder and inside a string
  interpolation), the comment and raw-string cases above, links of both forms, and `lake update`
  without the flag, plus a clean copy and comment-only and string-only text that must stay green.
  The Lean guards carry their own controls, which run in the same build: a planted axiom, a
  planted `sorryAx` proof, a theorem resting on a planted axiom, a false theorem added with kernel
  checking switched off (which the replay must reject, while a correct one is accepted and
  counted), an unsafe and a partial constant (which are not counted and must be reported unless
  allow-listed), and a tree of source files that nothing imports, including `Arrows.leanx.lean`
  and unlisted files in folders named `golden` and `graph` (which the coverage walk must report),
  a file under `LeanMindMapGuards/` (reported), and a module list with `LeanMindMapGuards.Evil`
  and `LmmAxioms` (both of which the root check must report), and a planted scratch toolchain
  folder (a package built into it under another root, and a module that only borrows a toolchain
  root, must both be refused; the real module list must classify with no problem). The `deps`
  controls plant a package in the manifest, a `[[require]]` in the lakefile and in a vendored one,
  a vendored `lakefile.lean` and `lakefile.toml`, and changes to the pinned lakefile
  (`leanLibDir`, `buildDir`, `packagesDir`, and `srcDir`, `roots` or `globs` on a library). A
  local module loaded from a decoy copy, or with no file in the build output, is a planted case of
  the guard. The content controls cover, in each of the four folders where it applies, a wrong
  file name, a missing or orphaned half of an arrow, a wrong `hash` field, JSON that does not
  parse, a schema violation, an empty folder, and a missing folder or schema. A check that can no
  longer go red is itself a failure.
- **content** requires every Lean file in `arrows/` to be named by the hash of its own bytes, and
  to have a metadata file of the same name whose `hash` field names that hash. It requires every
  JSON entry in `arrows/`, `separations/`, `misses/` and `priorart/` to validate against that
  folder's `schema.json`, and every entry in `separations/`, `misses/` and `priorart/` to be named
  by the hash of its own bytes. Each of the four folders must contain at least one entry, and a
  missing folder or schema stops the check.
- **core** builds the Lean core, which has no Mathlib, and its tests with the pinned toolchain,
  fails on any warning, and builds the core graph. The kernel-level guards above run as part of
  that build, which also builds the `lmm_axioms` program.
- **mathlib** runs after the three above. For each contributed arrow, the metadata file names its
  theorem. The arrow is compiled alone, and its printed output is ignored. A separate compiled
  program, `lmm_axioms`, built from `tools/LmmAxioms.lean`, then imports the result and computes
  the axioms of the named theorem with `Lean.collectAxioms`. It never enables initializers, so the
  arrow's own code, including an `initialize` block, is not run in the measuring process, and a
  printed or forged report is never read. Before it computes the axioms it sends every constant
  that the arrow declares through the kernel again (`Lean.Kernel.Environment.replay`, on top of
  the arrow's own imports), so a declaration added with kernel checking switched off is rejected;
  as above, unsafe and partial constants are skipped by that replay, so the named constant must be
  a theorem declared in the arrow's own module, and the program exits with an error for anything
  else. The axioms must be only `propext` and `Quot.sound`. A file that fails to compile, has no
  metadata, or names a theorem that does not exist fails. This check examines the named theorem
  only. It is not a sandbox and does not make a report unforgeable: compiling the arrow still runs
  its code (`#eval`, `initialize` blocks and macros) with the runner's permissions, so a hostile
  arrow could tamper with files on the runner, including the measuring program. Arrows are also
  reviewed by a person. A control step runs probe arrows through the same check: a clean theorem
  must pass, and a theorem proved with `Classical.em`, a theorem proved with the placeholder
  proof, a missing theorem, a clean theorem elsewhere in the file, forged reports (a printed
  sentence, and a printed result line), an `initialize` block that forges a result line or calls
  `IO.Process.exit 0`, and a false theorem added by a metaprogram with kernel checking switched
  off, a partial definition added that way and named as the statement, a theorem that uses it, an
  unsafe definition named as the statement, and a library theorem (`Nat.add_comm`) that the arrow
  does not declare must each fail, while a correct theorem added the same way must pass. Last, the
  golden slice is re-run against the pinned Mathlib. It fails when a line is added, removed or
  changed relative to the committed baseline, and on a missing baseline. Lines are matched by the
  statement they report, so moving a statement's lines elsewhere is not reported; the several
  lines under one statement are compared in order. The comparison is case-sensitive.
- **drift** runs weekly and can also be started by hand. It blocks nothing. It builds the core
  and its tests with the pinned toolchain and again with the current stable Lean, and writes
  which of the two passed, with the exact Lean version each used, to the run summary.

## Prior art

- **Constructive reverse mathematics.** H. Diener, *Constructive Reverse Mathematics*,
  arXiv:1804.05495, classifies theorems by the principles (LPO, WLPO, LLPO, MP, fan theorems)
  they are equivalent to over Bishop-style mathematics. The principle forms here follow it.
- **The Reverse Mathematics Zoo** (D. Dzhafarov, rewritten by E. Astor) records implications
  and non-implications between principles of classical reverse mathematics, each with a
  mandatory citation, and derives further relations from them. LeanMindMap's `separations/`
  follows its rule that every non-implication carries a source, and the R1/R2 closure is the
  Zoo's derivation of new non-implications from cited ones and proved implications.
- **T. Kawai**, *Principles of bar induction and continuity on Baire space* (arXiv:1808.04082),
  section 5.1, is the source of the decidable bar induction form used here.
- **Rocq's `ChoiceFacts.v`** (standard library, `Logic/ChoiceFacts.v`) states choice and
  description principles in intuitionistic logic and proves implications and equivalences among
  them. `Arrows.lean` is the same kind of artifact, for a different set of principles.
- **Mechanised constructive reverse mathematics in Rocq (formerly Coq).** Y. Forster, D. Kirst
  and G. Smolka (CPP 2019, doi:10.1145/3293880.3294091) prove Post's theorem equivalent to
  Markov's principle; Forster, Kirst and D. Wehr (J. Logic Comput. 2021, arXiv:2006.04399)
  connect completeness theorems for first-order logic to Markov's principle and Weak König's
  Lemma; and Forster (CSL 2021, arXiv:2009.00416) relates Church's thesis to several classes of
  axioms in Coq's type theory. The `theories/CRM/principles.v` file of the synthetic computability
  library (github.com/uds-psl/coq-synthetic-computability) defines LEM, LPO, WLPO, LLPO, variants
  of Markov's principle and others, with hand-proved implications among them; it is the closest
  counterpart to `Arrows.lean` we found.
- **L. Cohen, Y. Forster, D. Kirst, B. da Rocha Paiva and V. Rahli**, *Separating Markov's
  Principles* (LICS 2024, doi:10.1145/3661814.3662104), show that, over variants of
  Martin-Löf type theory, Markov's principle for decidable predicates is strictly stronger than
  for Boolean functions, which is strictly stronger than for primitive recursive Boolean
  functions, with the equivalences checked in Coq and the separations in Agda; `MP` here is stated over Boolean sequences, `Nat → Bool`, so it is one
  choice among them.
- **`#print axioms` and `Lean.collectAxioms`** report which axioms a proof uses. That is a
  ceiling on the proof's cost. LeanMindMap adds the other side: what the statement itself
  implies, whatever its proof uses.
- **Automated search.** The Rocq and Agda formalisations above prove their equivalences and separations by hand, one
  theorem or principle at a time. A tool that searches a proof library automatically for the
  principles a given statement implies, or is implied by, was not located as of 2026-12-14, in
  English-language web search and GitHub code search over Lean, Coq/Rocq, Agda and Isabelle.

## Limits

- **A search null is not a separation.** No path within the bounds says nothing about whether
  the implication holds. Known non-implications come only from the cited entries in
  `separations/`, and are reported as cited, not checked.
- **Coverage is only as good as the edges.** A theorem stated with dependent hypotheses, inside a
  structure, or as an existential the miner cannot split, contributes no usable edge. A theorem
  that quantifies over types is used only at the instantiation types, never in general. A
  classical library also proves its theorems
  rather than recording what they imply, so a statement that implies excluded middle by a short
  argument still gets a null floor until that argument is a declaration (see `misses/` and
  `arrows/`; the golden slice imports the arrows).
- **Matching is definitional unfolding.** Two statements that are equivalent but not
  definitionally equal match only through a proved bridge.
- **Conditional answers are listed, not searched,** in `#mindmap_price`: side hypotheses are
  printed and never discharged. `#mindmap_table` discharges them from one given principle at a
  time, from the statements reached forward from it (three rounds at most): an edge with two or
  more hypotheses outside those statements is not used. The search for an exact pair is an exception
  in both commands (see Conjunctions below).
- **Pricing at one carrier lifts only through a registered witness.** A local price with no
  witness, or whose witness is not shown to satisfy the statement's hypotheses, is not lifted, and
  the global "not located" there is a search null: a missing witness, not a fact about the
  statement. A statement that is a registered operator is reported locally as that operator, not as
  a local price; its global price is still lifted through the operator's witnesses. Carriers range
  over `Type` (not a tape or a point), and a local answer names one operator, never a pair of them.
- **Conjunctions.** A statement that is (or unfolds to) `A ∧ B` gives `A` and `B` in the search.
  The converse, reaching `A ∧ B` from `A` and `B`, is used by `#mindmap_table` (its pairs, and
  conjunction hypotheses in its cells under a given principle), and by both commands to look for an
  exact pair when no single principle is exact. If such a pair is found to be equivalent to one
  principle, that principle is reported as exact (`WLPO ∧ MP` is `LPO`, and `LPO ∧ WLPO` is `LPO`).
  Limits: two principles only, never three; not for the instances that `#mindmap_price` lists; and
  what a pair `P ∧ Q` implies (the statement, or the one principle it is equivalent to) is searched
  from the conjunction and from lemmas whose two hypotheses are `P` and `Q` themselves. When the
  lemma needs a consequence of `P` or `Q` instead, `#mindmap_price` can miss the answer.
  `#mindmap_table` may find it when `P` or `Q` is a given principle, depending on which one is given.
  A lemma that uses one principle twice (`P → P → S`) is not combined by `#mindmap_price`.
  Proving both `P` and `Q` does not by itself make a principle an upper bound in the report, unless
  the pair is found to be equivalent to that principle.
- **Universe specialization** is reported, not avoided: a statement over `Type u` priced through
  a principle over `Type` is priced at that instance.
- **Without an edge cache, only axiom footprints are cached.** They are memoized per process, and
  each query mines its scope again. With a project-sized prefix that is cheap. Without one, over
  all of Mathlib, mining and keying the edges dominate each query; the edge cache (see "Large
  scopes: the edge cache") stores mined edges on disk for that case.

- **The checks trust their own machinery.** These checks assume the workflow files, the pinned
  lakefile and the checkers themselves are unchanged; a change to any of them is reviewed by a
  person, since such a change could switch the checks off.

## Credit

If a report from this tool leads you to change a proof or a statement, please say so where you
record the change, for example in the commit message or the pull request, with a link to this
repository. If you use the tool in a paper, please cite it: [CITATION.cff](CITATION.cff) has the
details. There is no numbered release yet, so give the commit you used.

This is a request, not a condition. The licence is Apache-2.0, and this section adds nothing to
its terms.

## Licence and contributions

Apache-2.0. AI-assisted contributions are welcome, with disclosure in the pull request.
Misses and new separations are added by pull request; an issue is a welcome way to report one
first. The tool sends no telemetry. See
[CONTRIBUTING.md](CONTRIBUTING.md) and [GAPS.md](GAPS.md).
