# Shape-prediction test 2: results (2026-12-21)

Order of commits on `predictions/shape-test`:
- 5d6e363: the rule;
- 6adcab2 and bd4d6a5: two amendments, made before any statement was read;
- 0ddd09a: the predictions, made before any proof;
- 7ff8658: the results;
- e73775a and later: the addendum and the corrections.

Proofs are in `proofs/`: `P2set.lean`, `P2s3.lean`, `P2rest.lean`, `P2hydra.lean`. They are not part
of the lake build, since they import Mathlib. Each was checked with `lean` against Mathlib 56a00585
(toolchain v4.35.0). `P2set.lean`, `P2rest.lean` and
`P2hydra.lean` also check every proof against Mathlib's own statement (`example :
type_of% @<Mathlib name> := @<proof>`). `P2s3.lean` checks that its hypothesis is Mathlib's
statement. Each file prints the axioms.

## Do the shape rules beat the baseline?

Yes. Of the 17 items settled, the shape rules got 17 right and the LEM baseline got 0. **But all 17
were predicted "accidental", that is, no rule applied.** The one item where a rule fired (#3,
R4) is unsettled. So this run still says nothing about whether R1 to R4 price statements correctly.
What it does show is that "no rule applies" was right every time. A choice-free proof existed for
every such statement, even though Mathlib's own proof uses `Classical.choice`.

## Misses

- **Shape rules:** none among the settled items.
- **Baseline:** 17. The baseline predicted LEM for every item, and all 17 settled items are
  accidental.

## Unsettled

**#3 `Set.exists_subset_bijOn`**, predicted AC! by R4 (baseline LEM).
- **Proved:** it implies LEM. `P2.lem_of_stmt3`, axioms [propext, Quot.sound], in `P2s3.lean`. The
  proof is Diaconescu's argument with the choice indexed by the two sets `{b | b = false ∨ p}` and
  `{b | b = true ∨ p}` themselves. When `p` holds, the two sets are equal, so injectivity forces the
  two chosen points to be equal.
- **Not proved:** any upper bound within the base. Getting the statement from a registered principle
  looks like it needs choice beyond `Bool`.
- **Verdict:** under the rule this is unsettled, so it scores nothing for either side.
- **What the floor shows:** the statement implies LEM. Whether AC! implies LEM was not checked here,
  and no entry in `separations/` covers it. So this does not show that R4's prediction is wrong.

## Settled: accidental, 17 items

Each has a proof whose axioms lie within [propext, Quot.sound].

| # | theorem | proof | axioms |
|---|---|---|---|
| 1 | `Set.EqOn.image_eq_self` | `P2.s1` | propext, Quot.sound |
| 2 | `Set.bijOn_image_image` | `P2.s2` | none |
| 4 | `Set.BijOn.congr` | `P2.s4` | none |
| 5 | `Set.surjOn_univ_of_subsingleton_nonempty` | `P2.s5` | none |
| 6 | `Set.injOn_preimage` | `P2.s6` | propext, Quot.sound |
| 7 | `Relation.cutExpand_pair_left` | `P2.h7` | propext, Quot.sound |
| 8 | `Relation.cutExpand_singleton_singleton` | `P2.h8` | propext, Quot.sound |
| 9 | `Relation.cutExpand_single_add` | `P2.h9` | propext, Quot.sound |
| 10 | `WellFounded.cutExpand` | `P2.wf` | propext, Quot.sound |
| 11 | `Relation.cutExpand_fibration` | `P2.fib` | propext, Quot.sound |
| 12 | `Relation.cutExpand_add_single` | `P2.h12` | propext, Quot.sound |
| 13 | `Finite.exists_min` | `P2.f13` | propext, Quot.sound |
| 14 | `Finite.exists_max` | `P2.f14` | propext, Quot.sound |
| 15 | `le_iSup_iff_of_directed` | `P2.f15` | propext, Quot.sound |
| 16 | `Finite.ciSup_lt_iff` | `P2.f16` | propext, Quot.sound |
| 17 | `Finite.bddAbove_range` | `P2.f17` | propext, Quot.sound |
| 18 | `Finite.ciInf_le` | `P2.f18` | propext, Quot.sound |

Where Mathlib's choice came from in these items, as observed while proving:
- **#10 and #11:** Mathlib's proofs open `classical` to use `Multiset.erase`. The choice-free proofs
  use `Multiset.exists_cons_of_mem`, plus a cancellation lemma proved by induction from
  `Multiset.cons_inj_right`.
- **#13 to #18:** Mathlib goes through `Finset` lemmas that carry choice, such as
  `Finset.exists_max_image`, `Directed.finset_le` and `Set.Finite.bddAbove`. The choice-free proofs
  induct over `Fin n` through `Finite.exists_equiv_fin`.
- **#16:** `le_total` reached through `ConditionallyCompleteLinearOrder.toLinearOrder` carries
  `Classical.choice`, because that instance itself does. The class's own field
  `ConditionallyCompleteLinearOrder.le_total` does not.

## What this means

- **The selection filter:** "Mathlib's proof uses choice and the statement does not" did not pick
  out priced statements. In this sample, 17 of the 18 had choice-free proofs. Nothing outside the sample was
  settled.
- **The priced side:** as in the first run, the shape rules' priced side is barely tested. The only
  item where a rule fired (#3) is not scored.
- **The tool:** no predicting feature goes into it on this evidence. A test of R1 to R4 would need
  a sample where rules fire. One option is statements already priced in an independent source, with
  the predictions written before the source is read.

## Addendum (2026-12-21, rewritten 2026-12-22): the price of #3

#3 over all types in `Type` is equivalent to relational choice.

- **Source:** ZeroParadox, `ZeroParadox/Category/ChoicePrices.lean` at commit
  e75658f2477da30b2c87d896bf3564c2300f2ed6, theorem
  `exists_subset_bijOn_all_iff_relationalChoice`. `RelationalChoice` is defined in the same file.
- **The instance:** this prices the universe-`0` instance, not the statement at its own universe
  parameters, as `RULE.md` asked.
- **Scoring:** #3 is not scored for either side. Relational choice implies LEM
  (`em_of_relationalChoice`, same file). It was not shown here whether AC! or LEM implies relational
  choice, so neither prediction is shown to differ from the price.
- **Final:** of the 17 scored items, shape rules 17 and baseline 0. All 17 were predicted
  accidental. No prediction made by R1 to R4 was scored.

R4 does not separate a function whose value is already unique from a choice among several values. It
is not changed here. The split rule is in `../NEXT.md`, for a new run.

## Corrections (2026-12-22)

- The addendum first cited an unpublished file. It now cites the public theorem.
- The addendum first scored #3 as a miss for both sides, 17 of 18 and 0 of 18. That was not
  established. The message of commit e73775a still says "a miss".
- `PREDICTIONS.md` pointed to a local file for the selection walk. That sentence now names
  `selection-walk.txt`, which covers the fallback modules only. Nothing else in that file was changed.
- `PREDICTIONS.md` calls #10 "the Dershowitz–Manna well-foundedness". No source was checked for that
  name.
- `RULE.md` says R1 to R4 are "copied from the handoff". That handoff is not public.
- `RULE.md` says the first run "went 12 for 12". The corrected count is 10 hits of 12.
- The body said that #3 points against R4. That was not established, and it was removed.
- The message of commit e73775a says "exactly RelZ". RelZ is relational choice, and the equivalence
  is for the universe-`0` instance only.
- The body said that every proof file checks its proofs against Mathlib's statements. `P2s3.lean`
  checks its hypothesis instead.
- A general remark about Mathlib's use of choice in these modules was removed.
