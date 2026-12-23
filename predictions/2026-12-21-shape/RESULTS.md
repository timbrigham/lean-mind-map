# Shape-prediction test: results (2026-12-21)

Rule `RULE.md` (commit bfbd18a), then predictions `PREDICTIONS.md` (commit 952b9ed), both committed
before any proof was attempted. The proofs were then checked against Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 (built in a ZeroParadox worktree; toolchain v4.35.0).

## Misses

None.

## Hits: 10 of 12, and 2 unsettled under the rule's definitions

- **Free, proved by Mathlib's own proof, whose `#print axioms` has no `Classical.choice`: 9.**
  - 1 `Function.instReflSwapProp`, 2 `Function.LeftInverse.surjective`,
    3 `Function.Injective.isStrictTotalOrder_onFun`, 5 `Function.Surjective.exists`,
    8 `Set.exists_mem_of_nonempty` and 9 `SetCoe.ext_iff`, 11 `Set.sep_subset_ofPred`,
    12 `SetCoe.exists`: no axioms.
  - 7 `Set.left_eq_inter`: [propext, Quot.sound].
- **Unsettled under the rule: 2, not free because the statement's own carrier is classical.**
  4 `Function.invFun_eq` and
  6 `Function.invFun_eq_of_injective_of_rightInverse` both name `Function.invFun`, and
  `#print axioms Function.invFun` is [propext, Classical.choice, Quot.sound]. Every proof of these
  statements carries `Classical.choice`, so no logical principle over the base pays for them.
  That is what was predicted, but `RULE.md` defines a hit only for an exact price or a free one,
  and calls anything that is neither a hit nor a miss unsettled.
- **LEM, exact: 1.** 10 `Set.empty_ssubset`, as the closed statement
  `∀ {α : Type u} {s : Set α}, ∅ ⊂ s ↔ s.Nonempty`, is equivalent to LEM.
  - Both directions are proved with [propext, Quot.sound] only.
  - LEM → statement: case on `∃ x, x ∈ s`.
  - Statement → LEM: at `PUnit` with `s = {_ | p}`, `∅ ⊂ s` follows from `¬¬p`, and the statement
    gives `p`. That is double-negation elimination, hence LEM.
  - Proof file: `proofs/P10.lean`.

## What the test does and does not show

- **The sample was weak on prices.** 9 of 12 were predicted free (the caution note in
  `PREDICTIONS.md` says "8 of the 12"; that count is wrong, the table and summary say 9). Only #10
  tested a nonzero price, and #4 and #6 rest on reading the statement's own definitions rather than
  on the pattern. This is a pass on a sample that tests the "free" side far more than the priced
  side. It is not evidence that the pattern predicts LPO, MP, WLEM or unique-choice prices.
- **Conclusion:** no predicting feature goes into the tool on this evidence. A second run should use
  a selection rule that targets statements with a disjunction, a negation or an existential in the
  conclusion, again written before looking.

## A tool finding from the test

Pricing #10 with its iff in scope gave no exact answer. For LEM the tool reported "the two directions
specialize the statement's universes differently". The cause was a universe metavariable
that unification had only linked to another unassigned metavariable: this was read as a
specialization in one direction and not the other. It is fixed in commit
eb0dbd9 (with `regression_universeLink`), which reached main through pull request 20.

## Corrections (2026-12-22)

- This file first counted 12 hits of 12. Items 4 and 6 fit neither of the rule's definitions of a
  hit, so they are unsettled under the rule. The message of commit 49a836c still says "12 hits".
- The proof of #10 was first cited as a local file. It is now in `proofs/`.
- A remark about a ZeroParadox table row was removed.
- The tool's output for #10 was first quoted inexactly.
- `RULE.md` says no statement from the two modules is priced in this repository. Two theorems of
  `Mathlib.Data.Set.Basic` already had proved floors here: `Set.eq_empty_or_nonempty` (LPO) and
  `Set.nonempty_iff_ne_empty` (MP). Neither was selected.
- `PREDICTIONS.md` says the statements are as `#check` prints them. They are abridged.
- `RULE.md` cites a ZeroParadox scratch report for the pattern under test. That report is not public.
