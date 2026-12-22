# Shape-prediction test 2: results (2026-12-21)

Order of commits on `predictions/shape-test`:
- 5d6e363: the rule;
- 6adcab2 and bd4d6a5: two amendments, made before any statement was read;
- 0ddd09a: the predictions, made before any proof;
- this commit: the results.

Proofs are in `proofs/`: `P2set.lean`, `P2s3.lean`, `P2rest.lean`, `P2hydra.lean`. They are not part
of the lake build, since they import Mathlib. Each was checked with `lean` against Mathlib 56a00585
(toolchain v4.35.0). Each file also checks every proof against Mathlib's own statement (`example :
type_of% @<Mathlib name> := @<proof>`) and prints its axioms.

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
- **What the floor suggests:** the floor is LEM. So the R4 prediction "AC!" is too low, unless AC!
  implies LEM. That implication was not checked here, and no entry in `separations/` covers it. The
  item points against R4 as written: a statement that picks one point per fibre is relational
  choice, which costs at least LEM. Unique choice is not the right description.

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
  out priced statements. In this sample, 17 of the 18 had choice-free proofs. In these modules,
  Mathlib's use of choice is mostly incidental.
- **The priced side:** as in the first run, the shape rules' priced side is barely tested. The only
  priced item (#3) suggests that R4 underestimates.
- **The tool:** no predicting feature goes into it on this evidence. A test of R1 to R4 would need
  a sample where rules fire. One option is statements already priced in an independent source, with
  the predictions written before the source is read.

## Addendum (2026-12-21, after the results above): #3 is settled, a miss for both

The ZeroParadox session proved that #3, over all types in `Type`, is exactly `RelZ`, with no axioms
in either direction. The proof is in a ZeroParadox scratch probe, `SubBijOn.lean`, theorem
`subBij_iff`.

- **`RelZ`:** relational Zermelo choice. It is restated verbatim from that project's probe
  `Sort2.lean`, line 25: `∀ β : Type, ∃ C : (β → Prop) → β → Prop, ∀ S : β → Prop, (∃ b, S b) →
  ∃! b, C S b ∧ S b`.
- **My check:** I compiled a copy here (`C:\lmm_scratch\SubBijCheck.lean`, scratch). All four
  theorems there depend on no axioms. I added a check that the probe's `SubBij` is Mathlib's
  statement at universes `{0, 0}`, up to implicit binders: `SubBij ↔ type_of%
  @Set.exists_subset_bijOn.{0,0}`, proved in both directions.
- **The instance:** the price is of the universe-`0` instance, not of the statement at its own
  universe parameters, as `RULE.md` asked.
- **Status:** the probe is scratch, and its prior art is not checked. Nothing public rests on it.

Scoring, with the shape rules left as they were:
- **#3 is a miss for the shape rules.** R4 predicted AC!, and the price is RelZ, which implies LEM
  (`P2.lem_of_stmt3`). Whether AC! gives RelZ was not shown; I expect it does not.
- **#3 is also a miss for the baseline.** It predicted LEM, and the price is RelZ, which implies LEM.
  That LEM gives RelZ was not shown.
- **Final:** shape rules 17 of 18, accidental 17 of 17 and priced 0 of 1. Baseline 0 of 18.

What the miss shows: R4 treats two cases as one. A function whose value is already unique costs
AC!. Picking one of several values is a real choice principle, and it brings LEM with it. R4 is not
patched here. The amended rule is written in `../NEXT.md`, for a new run.
