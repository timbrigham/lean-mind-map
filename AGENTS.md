# AGENTS.md: writing a Lean Mind Map bridge for your project

These instructions are for the AI coding agent a user runs in their own Lean project. The goal is
one file, `bridges/<Project>.lean`, of proved iff theorems between the project's statements of
standard principles and the ones in `LeanMindMap/Principles.lean`. Develop it as an importable
module of the user's project (step 5 needs that), then contribute the same file as
`bridges/<Project>.lean`. See `bridges/README.md` for the file's shape.

## 1. Read the targets

Open `LeanMindMap/Principles.lean`. For each principle, note its SHAPE: what it quantifies over,
and what the body says (for example, LPO: `∀ a : Nat → Bool, (∃ n, a n = true) ∨ ∀ n, a n = false`).

## 2. Find the project's statements by shape, not by name

Grep the project's definitions of type `Prop` for the shapes, never only for names:

- excluded middle: `∀ p : Prop, p ∨ ¬p`, `∀ p, p ∨ ¬ p`, `Decidable p` for all `p`;
- weak excluded middle: `¬p ∨ ¬¬p`;
- sequence principles: `ℕ → Bool`, `Nat → Bool`, `ℕ → Fin 2`, `ℕ → ℕ` with a 0/1 condition,
  `∃ n, … = true`, `∀ n, … = false`, `¬¬∃`;
- fan theorem and bar induction: `List Bool → Bool` or `List ℕ → Bool`, a prefix or initial-segment
  function, `∃ N, ∀ a`;
- choice: `∀ x, ∃ y, R x y` with a conclusion `∃ f`, and a sequence `s : ℕ → α` with `s 0 = …`.

Names vary (`EM`, `ExcludedMiddle`, `LEM`, `classical`, `Omniscience`), and a name can sit on a
different statement. Read each candidate's definition in full before you use it.

## 3. Prove each iff

- State `theorem <name>_iff : Their.Statement ↔ LeanMindMap.<Principle>`.
- Try `Iff.rfl` first. If the forms differ (a different prefix function, `Fin 2` for `Bool`, the
  disjuncts in the other order), prove a small agreement lemma and close with `simp only [...]`.
- Every bridge theorem's axioms MUST lie within `mindmap.baseAxioms` (`propext`, `Quot.sound` by
  default). Check each with `#print axioms` and keep the output. A bridge that uses
  `Classical.choice` is never traversed: it is listed under "matched edges NOT used", and
  contributes nothing to any answer.
- **Never assert a bridge without a proof.** No `sorry`, no `axiom`, no new hypothesis. If you
  cannot prove an iff, leave the principle out and say so.
- If only one direction holds, the statements are not the same principle. Leave it out of the
  bridge file and report it.
- If the project states a principle over a universe-polymorphic type and ours is over `Type`,
  the iff holds at one instance only. State it at the universe that gives `Type`:
  `Their.Statement.{0}` when it quantifies over `Type u`, `Their.Statement.{1}` when it
  quantifies over `Sort u`. Say so in the docstring.
- If the project has a principle with no counterpart in `Principles.lean`, do not force a bridge.
  Register it instead, in the scratch file you price from: `mindmap_principle "label" Their.Decl`.

## 4. Run the controls

Before you trust the bridge, write one project-local statement that must NOT bridge, and price it.
Good controls are special cases that look like a principle and are provable outright:

- excluded middle for `Bool` only: `∀ b : Bool, b = true ∨ ¬ b = true`;
- excluded middle over `Fin n`, or any decidable type;
- bounded search: LPO restricted to `n < N`.

Each control's floor must be `search null`. If a control reaches a principle, a bridge is wrong:
find it and fix it.

## 5. Confirm the edges are picked up

The `in` clause of `#mindmap_price` takes MODULE prefixes, not namespaces. So the bridge must
live in a module the scratch file can import (for example `MyProjectBridge/Bridge.lean`, built as
part of a library), and that module's prefix must be named in `in`. Naming the namespace
(`LeanMindMapBridge`) instead mines nothing from the bridge, and every answer comes out as a
search null.

An `Iff.rfl` bridge cannot show that it was picked up: a statement that is definitionally equal
to a principle is matched by unfolding, with or without the bridge. So confirm with at least one
bridge theorem whose proof is not `Iff.rfl` (for example the disjuncts swapped, proved with
`Or.symm`). In a scratch file in the project (not committed):

```lean
import LeanMindMap
import MyProject
import MyProjectBridge

#mindmap_price MyProject.TheirStatement in MyProject MyProjectBridge
```

The bridged statement must come out `exact` against its principle ("both chains and the
assembled iff kernel-checked"), and the printed chains must name your theorem, as
`LeanMindMapBridge.<Project>.<name>_iff.mp` in the floor and `.mpr` in the upper bounds. As a
control, run the same line without the bridge module (drop it from the imports and from `in`):
the statement must then come out as a search null. Then price one or two of the project's real
theorems and read the chains.

Measured on a toy project (2026-12-14 01:13 UTC): a statement `∀ a, (¬ ∀ n, a n = false) ∨ ∀ n, a n =
false` bridged to `LeanMindMap.WLPO` by `Or.symm` came out exact, with chains through
`swappedWLPO_iff.mp` and `.mpr`. Without the bridge module, and with the namespace instead of the
module in `in`, it came out as search nulls.

## 6. Contribute

Open a pull request adding `bridges/<Project>.lean`. In the description, include the
`#print axioms` output, the control results and the price output, and disclose that an AI agent
wrote or helped write the file, naming the tool. Report misses (wrong or missing chains) in
`misses/`, also by pull request.
