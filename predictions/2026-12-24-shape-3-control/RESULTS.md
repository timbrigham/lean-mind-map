# The control for prediction run 3: the results

This is step 3 of `PLAN.md`. The same model was given run 3's 24 statements 10 times with the rules and 10
times without them. `control.py score` computes the hits, the means and the outcomes below from
`answers/batch1/` and run 3's `key.json`.

## The headline

- **On the 22 items without items 4 and 9: no difference shown.** The mean is 22.0 with the rules and 22.0
  without them, a difference of 0.0. That does not show that the arms are equal.
- **On all 24 items: scored lower with the rules.** The mean is 22.0 with the rules and 24.0 without them, a
  difference of 2.0. The share of the permutation test is 2 in 184,756, about 0.00001.

The lower score on all 24 items is not shown on the 22 that the rules can hit. No rule predicts the other
two, and this was known before the control was run.

Every run of an arm had the same score. The 10 runs with the rules each hit 22 of 24 and missed items 4 and
9, as run 3 did. The 10 runs without the rules each hit all 24.

## What this does and does not show

- **Run 3's score is not evidence that the rules help this model.** Without them it did at least as well on
  every item.
- **The headline could not favour the rules,** because the control hit all of the 22 items. `PLAN.md` named this case in advance: the sheet is too easy for this model to show any help.
- **Both hits that the rules arm lacks are on items 4 and 9,** which cost LLPO. With the rules the model
  answered LPO every time, and without them LLPO every time. Run 3's prompt orders the model to apply the
  rules even if it thinks that they give the wrong price, and R3 offers only MP or LPO. So this may be the
  cost of following the rules. The prompts also differ in other ways, as `PLAN.md` says, and the cause was not
  tested on its own.
- **It does not show that the rules are wrong on the other 22 items.** They gave the right price there, with
  the model's own choice between MP and LPO on 18 of them.
- **It does not show how the model found the prices.** Many of the reasons it gave without the rules read like
  short proofs, although the prompt told it not to try to prove anything. One example is item 18 in the first
  run: "With the second point taken to be 0, it says that every real is equal to 0 or apart from 0." So the
  model may be working the prices out, and the sheet may test that more than telling a price from a shape.
  This is an observation from the published answers, and it was not tested.
- **The model may also know some of the results.** In both arms it never said that it recognised items 5, 11,
  13, 15, 20 and 23, and it hit all six every time. That is only its own report. In the source, the proof of
  each of the six uses item 14, 19 or 24, directly or through other items, and it recognised those three
  every time.
- **It is one model and one narrow sheet.** The 24 items are related, and 10 runs of each arm do not make
  them more evidence. Nothing here says what the rules do for a person, for another model or on a harder
  sheet.

## The other scores

- **The 17 items** without items 4 and 9 and without the five that restate the principles: 17.0 with the
  rules and 17.0 without them. This was not tested.
- **Recognised:** the model said "yes" for 162 of 240 answers with the rules and for 157 of 240 without
  them.

## Every item

The numbers are out of 10 runs.

| item | price | hits with | hits without | recognised with | recognised without |
|---|---|---|---|---|---|
| 1 | MP | 10 | 10 | 10 | 10 |
| 2 | LPO | 10 | 10 | 10 | 10 |
| 3 | MP | 10 | 10 | 7 | 10 |
| 4 | LLPO | 0 | 10 | 10 | 10 |
| 5 | MP | 10 | 10 | 0 | 0 |
| 6 | MP | 10 | 10 | 10 | 10 |
| 7 | MP | 10 | 10 | 10 | 10 |
| 8 | LPO | 10 | 10 | 9 | 9 |
| 9 | LLPO | 0 | 10 | 10 | 10 |
| 10 | LPO | 10 | 10 | 10 | 10 |
| 11 | MP | 10 | 10 | 0 | 0 |
| 12 | LPO | 10 | 10 | 10 | 10 |
| 13 | LEM | 10 | 10 | 0 | 0 |
| 14 | MP | 10 | 10 | 10 | 10 |
| 15 | LEM | 10 | 10 | 0 | 0 |
| 16 | LPO | 10 | 10 | 10 | 10 |
| 17 | MP | 10 | 10 | 7 | 8 |
| 18 | LPO | 10 | 10 | 5 | 0 |
| 19 | LPO | 10 | 10 | 10 | 10 |
| 20 | LPO | 10 | 10 | 0 | 0 |
| 21 | MP | 10 | 10 | 4 | 0 |
| 22 | MP | 10 | 10 | 10 | 10 |
| 23 | LEM | 10 | 10 | 0 | 0 |
| 24 | LEM | 10 | 10 | 10 | 10 |

## How it went

- All 20 runs were complete at the first try, with no tool call, in one batch. They ran on 2026-12-24 from
  12:22 to 12:33 UTC, with `claude-opus-5-6` and Claude Code 2.1.355. The script had been pushed before the
  first run and was not changed afterwards.
- The script found a prediction for every item in every answer, and each was exactly one principle. So no
  prediction had to be copied by `TRANSCRIBE.md`, and there are no unclear ones.
- **Files:** `answers/batch1/` holds the 20 answers, and `runs.json` there holds the time, the setup and the
  SHA-256 of the raw log of each run. The raw logs are not published.
