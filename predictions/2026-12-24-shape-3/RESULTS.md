# Prediction run 3: the results

This is step 5 of `RULE.md`. The key was opened after the predictions had been pushed. `score.py` checks
the published hashes and computes every score below from `ANSWER.md` and `key.json`.

## The headline

**The rules, as applied by the predictor, hit 22 of 24 items.** Always answering LEM (B1) hits 4, and
always answering LPO (B2) hits 8. So the rules beat both baselines.

**There was no control without the rules.** The same model was not asked for the prices without being given
the rules. So the run shows that the rules, as applied by this model, beat two constant answers. It does not
show that the rules helped the model.

**Added later on 2026-12-24:** a control was run after these results were published. Without the rules, the
same model hit all 24 items in each of 10 runs. With them, it hit 22 in each of 10 runs. So the score above
is not evidence that the rules help this model. See `../2026-12-24-shape-3-control/RESULTS.md`. The rest of
this page is as it was before the control.

## What this does and does not show

- **The predictor said that it recognised 15 of the 24 items** as known results. On the other 9 the
  rules hit 9, B1 hits 3 and B2 hits 2. This is weak evidence that the score survives without prior
  knowledge. In the source, the proof of each of the 9 uses item 14, 19 or 24, directly or through other
  items, and the predictor recognised all three. "Recognised" is also only its own report.
- **The items are not 24 independent tests.** Many restate a few facts:
  - items 3, 5, 11, 17 and 21 are proved from item 14;
  - items 8, 18 and 20 are proved from item 19;
  - items 13, 15 and 23 are variants of one statement;
  - items 6 and 16 say the same as items 14 and 19, for another construction of the real numbers;
  - items 4 and 9, and items 10 and 16, are the same statement for two numbers and for one.
- **Items 1, 2, 7, 12 and 24 restate the principles.** Items 1 and 7 are MP, and items 2 and 12 are LPO,
  with 0 and 1 in place of false and true. The prompt defines both principles. Item 24 is double negation
  elimination, a standard form of LEM. Without these five, the rules hit 17 of 19, B1 hits 3 and B2 hits 6.
- **The baselines are weak for this sample.** Nine of the ten MP items (all but item 21) ask for something
  to follow from a negation, and the LPO items are an "either, or". In some items of both kinds the shape
  shows only in the definitions. Telling these two shapes apart gives most of the score.
- **On R3 the rule did only part of the work.** R3 says "MP or LPO". The predictor chose between them on
  20 items. The price is one of the two on 18 of those, and on all 18 the predictor chose the right one.
  This run cannot separate the rule from that judgement.
- **R2 and R4 are untested.** No item triggered them. The choice rules, which were rewritten for this run,
  still have no test on an independent source.
- **"Free" is untested,** as `RULE.md` said in advance: every item has a price.
- **The source is narrow.** All 24 items come from two related projects, 16 of them from one paper. 16 items
  are about real numbers, 11 of them in one construction and 5 in another.

## The two misses

Items 4 and 9 cost LLPO, and the predictor answered LPO. It said that it recognised both. No rule predicts
LLPO, so these items could not be hits. `RULE.md` stated that limit in advance. In its answers the
predictor noted that R3 offers only MP or LPO.

LPO and LLPO are shown to differ by `separations/ab0da9e4a01b37af.json`, a topological model from the
literature in which LLPO holds and LPO fails. That is not a proof for Lean.

R3 was applied to both items and gave a wrong price, so R3 is wrong for this shape. Both statements say that
one of two searches fails, without saying which. A rule for that shape would need a new sample to test it.

## The other scores

- **Covered items:** all 24, so the result is the same as the headline.
- **By rule:** R1 hit 4 of 4, and R3 hit 18 of 20.
- **By price:** LEM 4 of 4, LPO 8 of 8, MP 10 of 10, LLPO 0 of 2. No item cost WLEM or WLPO.
- **Statements whose answer was already known,** in the list of `../NEXT.md`: none was selected. They
  all assert a choice, and none of the 24 items does.
- **Listed constants left unmatched:** none.

## Every item

| item | theorem | rule | predicted | price | hit | recognised |
|---|---|---|---|---|---|---|
| 1 | `markovPrinciple_iff_fin2` | R3 | MP | MP | yes | yes |
| 2 | `lpo_iff_fin2` | R3 | LPO | LPO | yes | yes |
| 3 | `bishopReal_compl_subset_apartCompl_iff_mp` | R3 | MP | MP | yes | no |
| 4 | `llpo_iff_forall_bishopReal_not_lt_or_two` | R3 | LPO | LLPO | **no** | yes |
| 5 | `bishopReal_pair_dSubset_imp_qdSubset_iff_mp` | R3 | MP | MP | yes | no |
| 6 | `mp_iff_forall_bishopReal_apart_of_ne` | R3 | MP | MP | yes | yes |
| 7 | `markovPrinciple_iff_nat_binary` | R3 | MP | MP | yes | yes |
| 8 | `bishopReal_singletonApartCompl_zero_d_iff_lpo` | R3 | LPO | LPO | yes | yes |
| 9 | `llpo_iff_forall_bishopReal_not_lt_or` | R3 | LPO | LLPO | **no** | yes |
| 10 | `lpo_iff_forall_bishopReal_eq_or_apart_two` | R3 | LPO | LPO | yes | yes |
| 11 | `bishopReal_irrefl_imp_stronglyIrrefl_iff_mp` | R3 | MP | MP | yes | no |
| 12 | `limitedPrincipleOfOmniscience_iff_nat_binary` | R3 | LPO | LPO | yes | yes |
| 13 | `equiv_eq_neg_apartness_discrete_iff_lem` | R1 | LEM | LEM | yes | no |
| 14 | `bishopReal_not_equiv_zero_imp_apart_iff_mp` | R3 | MP | MP | yes | yes |
| 15 | `equiv_eq_neg_apartness_bishop_iff_lem` | R1 | LEM | LEM | yes | no |
| 16 | `lpo_iff_forall_bishopReal_eq_or_apart` | R3 | LPO | LPO | yes | yes |
| 17 | `bishopReal_apartCompl_eq_compl_iff_mp` | R3 | MP | MP | yes | no |
| 18 | `bishopReal_singleton_zero_qd_iff_lpo` | R3 | LPO | LPO | yes | no |
| 19 | `bishopReal_apart_zero_decidable_iff_lpo` | R3 | LPO | LPO | yes | yes |
| 20 | `bishopReal_singletonApartCompl_zero_sd_iff_lpo` | R3 | LPO | LPO | yes | no |
| 21 | `bishopReal_subset_seMap_iff_mp` | R3 | MP | MP | yes | yes |
| 22 | `markovPrinciple_iff_lt_of_not_le` | R3 | MP | MP | yes | yes |
| 23 | `equiv_eq_neg_apartness_iff_lem` | R1 | LEM | LEM | yes | no |
| 24 | `lem_iff_dne` | R1 | LEM | LEM | yes | yes |

## Files

- `key.json`: the key. `Run3Match.lean`: the six iffs of step 3. Their hashes were published in
  `SELECTION.md` before the predictions.
- `score.py`: the scoring script. It was written after the key was opened.
