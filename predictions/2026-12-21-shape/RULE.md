# Shape-prediction test: the selection rule (written 2026-12-21, before any theorem was looked at)

Purpose: test whether a statement's price can be predicted from its shape, by predicting it before
proving it. The pattern under test, from a ZeroParadox scratch report (2026-12-21):

- a statement that must decide an arbitrary proposition costs LEM;
- a negated one costs WLEM;
- a decidable search over the naturals costs MP or LPO;
- one asserting that a function exists on a domain that is not a finite list also costs unique
  choice;
- otherwise, free (provable without `Classical.choice`).

## Source

Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679 (the build used by the ZeroParadox
worktree, toolchain v4.35.0). Two modules, fixed now:

- `Mathlib.Logic.Function.Basic`
- `Mathlib.Data.Set.Basic`

Neither is in the golden slice (`Mathlib.Order`), and no statement from them is priced in this
repository or in the ZeroParadox table.

## Selection, mechanical

1. Every constant declared in the module that is a theorem (`ConstantInfo.thmInfo`), whose name is
   not an internal detail (`Name.isInternalDetail`) and has no component beginning with `_`.
2. Sort by the SHA-256 (hex) of the full name as a UTF-8 string, ascending.
3. Take the first 6 from each module. Nothing is skipped after this point, whatever the theorem.

## The statement priced

The theorem's type, as stated, with its own universe parameters. Instance arguments stay as
hypotheses. The price is that of the type as a closed proposition: what it costs to prove it
without `Classical.choice`, over `propext` and `Quot.sound`.

## Protocol

1. This file is committed first.
2. The 12 names and their statements are listed, a prediction is written for each, and that file
   is committed before any proof is attempted.
3. Each prediction is then proved or refuted, and the outcome is recorded as **hit** (the predicted
   price is proved exact, or proved free when predicted free), **miss** (a different price is
   proved), or **unsettled** (neither). Misses are reported first.
4. No predicting feature goes into the tool unless the test passes, and even then its output is
   labelled a guess, never a price.
