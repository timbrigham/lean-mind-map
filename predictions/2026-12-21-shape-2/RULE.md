# Shape-prediction test, second run: the rule (written 2026-12-21, before any theorem was looked at)

The first run (`../2026-12-21-shape/`) went 12 for 12, but 9 of its items were predicted free, so it
tested almost no prices. This run selects only items whose proof uses choice.

## The shape rules under test

These are copied from the handoff and are not to be adjusted after the sample is seen:

- **R1:** a statement that must decide an arbitrary proposition costs LEM.
- **R2:** a negated one costs WLEM.
- **R3:** a decidable search over the naturals costs MP or LPO.
- **R4:** a statement asserting a function on a domain that is not a finite list also costs unique
  choice, added to whatever R1 to R3 give.

When none of the rules applies, the prediction is **accidental**: a proof without `Classical.choice`
exists.

The predictions are written by reading each statement against R1 to R4. Each one names the rule it
applies, or says "none", for accidental.

## Baseline

The naive baseline predicts LEM for every item. Both the shape rules and the baseline are scored.

## Source

Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679, toolchain v4.35.0, as built in the
ZeroParadox worktree. Three modules, fixed now:

- `Mathlib.Logic.Basic`
- `Mathlib.Data.Set.Function`
- `Mathlib.Data.Fintype.Basic`

None of them was used in the first run. None is under `Mathlib.Order`, the golden slice.

## Selection, mechanical

1. Take every theorem constant declared in the module (`ConstantInfo.thmInfo`). Skip a name that is
   an internal detail or has a component beginning with `_`.
2. Keep a theorem only if:
   - `#print axioms` of the theorem (its proof) contains `Classical.choice`; and
   - no constant occurring in its **type** has `Classical.choice` among its axioms. The type's own
     carrier must be choice-free.
3. Drop any theorem whose name occurs in `arrows/`, `LeanMindMapTest/golden/`, or
   `LeanMindMap/Arrows.lean`.
4. Sort by the SHA-256 (hex) of the full name as a UTF-8 string, ascending. Take the first 6 from
   each module, 18 in all. After this point nothing is skipped, whatever the theorem says.

## The statement priced

The theorem's type, as stated, with its own universe parameters. Instance arguments stay as
hypotheses. The price is what it costs, over `propext` and `Quot.sound`, to prove the type as a
closed proposition.

## Settling and scoring

Proved means kernel-checked with axioms within [propext, Quot.sound]. An item is settled when one of
these is proved:

- **accidental:** a proof of the statement;
- **exact P:** an iff with principle P;
- **between:** a lower bound and an upper bound that are not proved equal.

Anything else stays **unsettled** and is reported as unsettled. It is not scored as a hit for
anyone.

- A prediction is a **hit** if it equals the settled price.
- It is a **miss** if the item is settled and the price differs. A "between" settlement is a miss
  for an exact prediction unless the predicted principle is one of the two bounds and is proved
  equivalent.

The results report misses first. They also say first, before anything else, whether the shape rules
beat the baseline.

## Protocol

1. This file is committed.
2. The 18 names and statements are listed, both predictions are written for each, and that file is
   committed before any proof is attempted.
3. The items are settled, and the results are committed.

## Amendment (2026-12-21, committed before any selection was run)

`Mathlib.Logic.Basic` does not exist at the pinned commit: there is no `Mathlib/Logic/Basic.lean`.
The `.olean` on disk is a leftover of an older build (header `4.30.0-rc2`), and Lean refuses to load
it. The substitute is chosen mechanically, before any theorem is looked at: of the modules that are
files directly in `Mathlib/Logic/` at that commit, the one whose module name has the smallest SHA-256.
Everything else in the rule is unchanged.
Result: `Mathlib.Logic.Relator` (SHA-256 prefix 189e95ba6f06; the files there are Hydra, OpClass, Pairwise, Relation, Relator).

## Amendment 2 (2026-12-21, committed before any selected statement was read)

The selection step ran, and only theorem names and counts were looked at:

| module | theorems | proof uses choice | eligible |
|---|---|---|---|
| `Mathlib.Logic.Relator` | 22 | 0 | 0 |
| `Mathlib.Data.Fintype.Basic` | 30 | 28 | 0 (each type carries choice) |
| `Mathlib.Data.Set.Function` | 302 | 104 | 71 |

The fallback is mechanical. For a module with fewer than 6 eligible theorems, its 6 are taken by
walking the other modules that are files in the same directory (`Mathlib/Logic/` or
`Mathlib/Data/Fintype/`), in ascending SHA-256 of the module name. Modules already used in either
run are skipped. Each module walked contributes its eligible theorems in hash order, until the 6 are
filled.
