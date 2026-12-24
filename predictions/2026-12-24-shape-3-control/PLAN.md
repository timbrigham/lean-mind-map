# A control for prediction run 3: the plan

Run 3 (`../2026-12-24-shape-3/RESULTS.md`) gave a model a few rules, and it hit the price of 22 of 24
statements. The same model was not asked without the rules, so that run does not show that the rules helped.
This control asks it. The plan is fixed before any control answer exists.

## The two arms

- **With the rules:** run 3's `PROMPT.md`, unchanged, followed by its `SHEET.md`.
- **Without the rules:** the `PROMPT.md` in this folder, followed by the same `SHEET.md`. It leaves out R1
  to R4, the task of applying them, and the fields and the two forms of answer that only the rules use. It
  asks for a one-sentence reason instead. The rest is the same, including the list of principles.

Each arm is run 10 times, because one answer can differ from the next. The arms take turns, starting with
the rules. Every run is a fresh instance with the command given in run 3's `PREDICTIONS.md`: the same
model, `claude-opus-5-6`, no tools, and the same version of Claude Code for all 20 runs. Run 3's own answer
is not one of the 10.

## Which runs count

- A run is **complete** if Claude Code reports a normal end without an error and the run made no tool call.
  A refusal, or an answer that leaves items out, is still complete, and its missing items are not hits.
- Any other run is repeated at once in the same place in the order. It is published but not scored. A
  complete run is never repeated.
- Nothing is scored until all 20 runs are complete. If the version of Claude Code or the model changes
  before that, all runs are started again, and the earlier ones are published. If 20 complete runs cannot be
  finished, the answers are published and no outcome is given.

## Scoring

A **hit** is a prediction of exactly the principle in run 3's `key.json`. The text after "Prediction:" is
read by the script of step 2, which is pushed before the first run. It removes formatting and anything in
brackets, and accepts the short name of a principle or its full name. An answer that still names two
principles, a sum, or anything else is not a hit.

Items 4 and 9 cost LLPO, which no rule predicts. An instance that follows the rules cannot hit them, while
the control can. This was known before the plan was written, so the two items are kept apart:

- **The headline** is the mean number of hits of each arm on the other 22 items.
- **Beside it,** always in the same place, is the mean on all 24 items.

Each of the two comparisons is tested by an exact two-sided permutation test on the 20 scores: the share of
all ways to split them into two groups of 10 whose difference in means is at least as large, in absolute
value, as the one observed. Each gets one of three outcomes, always with both means and their difference:

- **scored higher with the rules,** if the share is below 0.05 and the mean with the rules is higher by at
  least 1 item;
- **scored lower with the rules,** if the share is below 0.05 and the mean with the rules is lower by at
  least 1 item;
- **no difference shown,** otherwise. That does not show that the arms are equal.

If the outcome on all 24 items is "scored lower with the rules" and the outcome on the 22 is not, the
results will say: "The lower score on all 24 items is not shown on the 22 that the rules can hit. No rule
predicts the other two, and this was known before the control was run."

Also reported, without a test:

- every score, and the hits of each arm on each item;
- the means on the 17 items that are left without items 4 and 9 and without items 1, 2, 7, 12 and 24, which
  restate the principles;
- how often each arm recognised each item.

All answers are published.

## Known limits, stated in advance

- **The control was added after the scores were known,** when a review of run 3's results had pointed out
  that it was missing.
  Whoever wrote this plan knew the key, and knew which two items were missed and why.
- **The arms differ in more than having the rules.** Run 3's prompt orders the model to apply the rules even
  if it thinks that they give the wrong price. The control may use its own judgement. So the comparison is
  between having to follow the rules and being free to judge, and a lower score may be the cost of
  following orders. The prompts also differ in length and in the answer they ask for.
- **There is little room to improve.** Run 3's predictor hit all of the 22 items. If the control also scores
  near 22, the sheet is too easy to show any help. In that case the headline cannot favour the rules.
- **The test is about repeated runs on this sheet only.** It says whether a difference would be expected
  from running the same prompts again. More runs do not make 24 related items into more evidence.
- **It is the same narrow sheet,** and the model may know the results. A difference would be a finding about
  this model on this sheet, not about the rules in general.

## Order of steps

Each step is committed and pushed before the next one starts.

1. This plan and the control's prompt.
2. The script that runs both arms, reads the answers and scores them, tested on made-up answers.
3. The 20 answers, the scores and the results.
