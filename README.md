# Lean Mind Map

Lean Mind Map reports which principles of constructive reverse mathematics a Lean 4 proposition
provably implies and which imply it, with kernel-checked chains. It reads the theorems in a Lean
environment as implications between statements and searches them; the report on one statement
is called its price, after the command `#mindmap_price`. The Lean package is `LeanMindMap`.

Lean Mind Map is an independent project and is not affiliated with or endorsed by the Lean FRO.
Lean is a trademark of Lean Focused Research Organization (FRO), LLC.

```lean
import LeanMindMap
import MyProject

#mindmap_price MyProject.someTheorem in MyProject
```

The report has these parts:

- **floor**: principles the statement implies (a chain `S → … → P` was located);
- **upper bounds**: principles that imply the statement (a chain `P → … → S`);
- **exact**: a principle that is both. This is claimed only when both chains were composed into
  proof terms and the assembled `S ↔ P` passed the Lean kernel;
- **proof axioms**: `#print axioms` for the named proof, and for any outright proofs located;
- **conditional** floor and upper bounds: chains that need a side hypothesis, which is printed;
- the **witness chain** behind each answer (theorem names, with `.mp`/`.mpr` for iff steps),
  plus the axioms that chain uses;
- **separations (CITED, not kernel-checked)**: principles the statement does not imply, or that
  do not imply it, derived from the cited non-implications in `separations/` (see below).

Floor, upper-bound and exact answers are kernel-checked: each comes from a composed proof term
that the kernel accepts. The separations section is cited, never checked: each derived
non-implication rests on one cited entry plus kernel-checked arrows, and holds over that entry's
base theory only if those arrows are valid there. The arrows may use the base axioms
(`propext` and `Quot.sound` by default, plus any added through `mindmap.baseAxioms`) and Lean's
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
2. **Matching.** Two statements match when they are definitionally equal at default transparency,
   each read at fresh universe levels. A project's own statement of a principle is found either by
   this unfolding or through a **bridge** (see `bridges/`).
3. **Search.** A breadth-first search runs forward and backward from the statement over the
   single-hypothesis edges, bounded by `set_option mindmap.maxDepth` and `mindmap.maxNodes`.
   Edges are visited in a fixed order (by witness name), so the reported chain does not depend
   on how the environment was enumerated. A **shape-key index** skips pairs that cannot be
   definitionally equal. The key is the binder count and the head of the body, taken after
   unfolding at default transparency. Every remaining pair is still decided by definitional
   matching. `set_option mindmap.index false` turns the index off (the reference path), and
   the tests check that both paths print identical reports.
   Each match, each theorem mined and each instance synthesis runs under its own heartbeat
   budget (`mindmap.matchHeartbeats`); the command as a whole has no global limit. A step that
   exhausts its budget is counted, and the report opens with a warning that its search nulls
   may be incomplete.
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

## Principles

`LeanMindMap/Principles.lean`, all in `Prop`, over `Nat → Bool` where they concern sequences:
LEM, WLEM, LPO, WLPO, LLPO, Markov's principle, the decidable fan theorem, decidable bar
induction, countable choice and dependent choice. The forms of the first six, of countable and
dependent choice, and of the decidable fan theorem (section 3.3, page 51, with a Bool-valued bar)
follow Diener's *Constructive Reverse Mathematics* (arXiv:1804.05495); decidable bar induction
follows Kawai (arXiv:1808.04082, section 5.1). A project can register its own
principle with `mindmap_principle "label" Its.Decl`.

`LeanMindMap/Arrows.lean` proves a basic set of implications among them, none using
`Classical.choice`; `LeanMindMapTest/Arrows.lean` locks each footprint with `#print axioms`.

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

`#mindmap_slice Some.Prefix to "file"` prices a whole library slice from the principles' side:
for each principle, the statements located that imply it and that it implies, with chains, plus
edge counts split by witness footprint. Its output has no timings, so it serves as a **golden
baseline**. `LeanMindMapTest/golden/run-slice.ps1` re-runs the `Mathlib.Order` slice against a
Mathlib build and prints how many lines were added, removed and changed against
`LeanMindMapTest/golden/MathlibOrder.golden`. Any change in the answers is a finding: either a
regression, or an improvement to accept with `-Update`. Cases the slice exposes become named
tests in `LeanMindMapTest/Regressions.lean`.

## Layout

| Path | Contents |
|---|---|
| `LeanMindMap/Principles.lean` | the principles (the `principles/` of the design) |
| `LeanMindMap/Arrows.lean` | proved implications between them (the `arrows/` of the design) |
| `LeanMindMap/Mine.lean` | the miner, matcher, principle registry and options |
| `LeanMindMap/Separations.lean` | loads and validates `separations/` (`mindmap.separationsDir`) |
| `LeanMindMap/Price.lean` | `#mindmap_price`, `mindmap_principle`, `#mindmap_graph`, the R1/R2 closure, and the JSON commands `#mindmap_price_json`, `#mindmap_price_json_type`, `#mindmap_graph_json` |
| `LeanMindMapTest/` | tests: principles priced against each other, plus controls and regressions |
| `LeanMindMapTest/golden/` | golden slice reports and the script that diffs a re-run against them |
| `bridges/` | per-project iff files translating a project's principles into ours |
| `statements/` | stand-alone statements to price |
| `separations/` | cited non-implications, one JSON file each (`separations/schema.json`), read by the price report |
| `misses/` | reported wrong or missing answers, one JSON file each (`misses/schema.json`); a resolved one points at its arrow |
| `arrows/` | contributed reductions (a library statement to a principle), `<hash>.lean` plus `<hash>.json` provenance |
| `graph/` | generated output (`principles.json`, built by CI and uploaded as an artifact); not tracked |
| `server/` | a local MCP server over the JSON commands (elaborate, price, graph, contribute), built on the Lean REPL (leanprover-community/repl) |
| `ci/` | content and axiom checks run by CI |
| `AGENTS.md` | instructions for an AI coding agent writing a bridge |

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
- **`#print axioms` and `Lean.collectAxioms`** report which axioms a proof uses. That is a
  ceiling on the proof's cost. LeanMindMap adds the other side: what the statement itself
  implies, whatever its proof uses.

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
- **Conditional answers are listed, not searched.** Side hypotheses are printed and never
  discharged.
- **Universe specialization** is reported, not avoided: a statement over `Type u` priced through
  a principle over `Type` is priced at that instance.
- **Only axiom footprints are cached.** They are memoized per process; each query mines its
  scope again. With a project-sized
  prefix that is cheap. Without one, over all of Mathlib, mining and keying the edges dominate
  each query, and a persisted per-environment cache would be the next step. It does not exist
  yet.

## Licence and contributions

Apache-2.0. AI-assisted contributions are welcome, with disclosure in the pull request.
Misses and new separations arrive by pull request only. The tool sends no telemetry.
