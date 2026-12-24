# Prediction run 3: the source, the selection and the scoring

Some theorems are equivalent, over constructive logic, to a principle such as excluded middle (LEM)
or the limited principle of omniscience (LPO). That principle is called the theorem's **price** here.
This run tests a few rules that guess the price from the shape of the statement alone. They are scored
against equivalences that someone else has already proved in Lean:

- [`ConstructiveReversals.lean`](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2304.07290/Papers/arxiv_2304_07290/ConstructiveReversals.lean)
- [`BishopReal/Omniscience.lean`](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Computability/ComputableAnalysis/BishopReal/Omniscience.lean)
- [`Constructive/Omniscience/BishopReal.lean`](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Logic/Constructive/Omniscience/BishopReal.lean)

This file fixes the source, the selection and the scoring before the run extracts any of those
statements or prices. It was written on 2026-12-24 (UTC). What was already known about the files is set
out next.

## What had been seen

**In this run.** The files were found by searching GitHub for the names of principles. A script parsed
them, with other candidates, and printed only totals: lines, theorems, and theorems by rough form. By
that text count, the theorems of the form "statement iff principle" number 21, 6 and 6, in the order
above. The file names, the import lines and those totals were seen. The script displayed no theorem
name, statement or price.

**Before this run.** The tracked files of this repository and of
[ZeroParadox](https://github.com/timbrigham/ZeroParadox), a related project by the same author, do not
cite the three files. ZeroParadox's private research notes, written before this run, do
mention two of them. A separate instance of Claude read those notes and reported only what kind of
thing they record:

- `ConstructiveReversals.lean`: an earlier session opened the file and searched its declaration names.
  Its paper was also seen, as an abstract and as a search result. The notes give the paper's general
  topic and record none of its equivalences.
- `BishopReal/Omniscience.lean`: no mention was found.
- `Constructive/Omniscience/BishopReal.lean`: a one-line summary names three principles that the file
  treats, without the statements that go with them.

So the source is not unread by the project, and the condition in `../NEXT.md`, that the source is fixed
before any price in it is read, is only partly met. Some of these notes are older than R1 to R4c.
Whether the sessions that wrote those rules had seen the files or the notes was not checked. The predictor is a fresh instance that is not given those
notes, and whoever writes the script and the prompt does not open them.

**Left out.** `arxiv/2204.11298/Papers/arxiv_2204_11298/InfiniteReverse.lean` in `formal-papers-2022`
was a candidate, with a count of 3. It was dropped because the notes record two of its equivalences.
`PaperLib/Logic/Constructive/Omniscience/Principles.lean`, `jonwashburn/actual-mathematics-public` and
`zariuq/MeTTapedia` were left out because ZeroParadox cites them, the first two only on its
`illustrated` branch. ZeroParadox also cites other files of `formal-papers`, but not these.

The three files are on Lean v4.36.0. The two from `formal-papers` are read at the commit that the
paper's own lock file pins.

## The rules under test

R1 to R3 are the ones in `../2026-12-21-shape-2/RULE.md`, and R4 is the split version in `../NEXT.md`,
both at commit a78250a. They are not changed. In short:

- **R1:** a statement that must decide an arbitrary proposition costs LEM.
- **R2:** a negated one costs WLEM.
- **R3:** a decidable search over the naturals costs MP or LPO.
- **R4a to R4c:** prices for statements that assert a choice.

## Selection, by script

The **six principles** are LEM, WLEM, LPO, WLPO, LLPO and MP, as defined in
`LeanMindMap/Principles.lean`. **Source constants** are those declared outside Lean core, Batteries and
Mathlib.

1. Take every theorem constant declared in the three files. Skip a name that is an internal detail or
   has a component beginning with `_`.
2. Keep a theorem only if its type is `A ↔ B`, with nothing quantified in front, where at least one side
   is a source constant applied to no arguments. Universe parameters are allowed and are set to 0.
3. Decide which source constants are **matched** to one of the six. There are two ways, and no others:
   - The constant is definitionally equal to one of the six, checked by the script.
   - The last component of its name, ignoring case and underscores, is on the list below, and an iff
     between it and one of the six is proved from [propext, Quot.sound] alone. The script prints the
     definitions of the listed constants that failed the first check, without the theorems they come
     from. The iffs are proved from those definitions before the sheet is made, and not by the
     predictor.

   The list: `LEM`, `EM`, `ExcludedMiddle`, `LawOfExcludedMiddle`, `WLEM`, `WeakExcludedMiddle`,
   `WeakLawOfExcludedMiddle`, `LPO`, `LimitedPrincipleOfOmniscience`, `WLPO`,
   `WeakLimitedPrincipleOfOmniscience`, `LLPO`, `LesserLimitedPrincipleOfOmniscience`, `MP`,
   `MarkovPrinciple`, `MarkovsPrinciple`.
4. Keep the theorem only if exactly one side is a matched constant. That side is `P` and the other is
   `S`. Drop it if `S` gives a price away: `S` is definitionally equal to `P`, to one of the six or to
   any matched constant, or it mentions a matched constant, directly or through the definitions of
   source constants.
5. Keep it only if its axioms lie within [propext, Quot.sound]. With more axioms, the source's proof
   does not establish the price over this project's base.
6. If the `S` sides of several theorems are definitionally equal, keep only the theorem whose full name
   has the smallest SHA-256.
7. Sort by the SHA-256 of the full name, ascending, and take the first 24, or all if there are fewer.

The number dropped at each step is reported, and so are the listed constants left unmatched, whose
definitions are published with the results. A definitional equality check that runs out of its limit
counts as "not equal", and the number of those is reported too. If fewer than 8 theorems remain, the
run stops and is reported as too small. No source is added to this run.

After selection nothing is skipped, whatever a statement says.

## Masking

The predictor sees one sheet, made by the same script. For each item it shows a number, the statement
`S`, and the definitions of the source constants that `S` uses, followed all the way down.

- Every source constant is renamed to a neutral label (`C1`, `C2` and so on), whatever its name was.
  Bound variables are renamed as well. Constants from Lean core, Batteries and Mathlib keep their names.
- Left out: the theorem's name, `P`, which side `P` was on, docstrings, comments, and the names of
  files, namespaces and repositories.

The key, which gives each item's name and price, goes in a separate file. Its SHA-256 is published with
the sheet, together with the SHA-256 of the file of iff proofs from step 3. Anyone can rebuild the
sheet and the key from the script, that file and the public source.

## The predictor

One fresh instance of Claude. It is given the masked sheet and the text of R1 to R4c, with
instructions not to use any tool. For each item it records:

- the rule applied, with the words of the statement that trigger it, and its answers to the questions
  of R4 as far as it got;
- one prediction: a principle, a sum of principles, "free", an upper bound (R4c), or "not covered".
  Where R3 applies it must name either MP or LPO.
- whether it recognises the statement as a known result.

The prompt is published before it is used. The model's name, its full answer and the number of tool
calls it made are published with the predictions. If it used a tool, that is reported first.
A second attempt is allowed only if the first returned no complete answer, and every attempt is
published.

Masking cannot remove what a model already knows, and results of this kind are published. That is why
recognised items are marked.

## Scoring

**The headline** is the number of hits over all selected items. The same items are used for the rules
and for both baselines. A **hit** is a prediction of exactly the principle that `P` matched. Anything
else is not a hit, including "free", "not covered", an upper bound and a sum. The rules beat a baseline
if they have more hits. Equal numbers are a tie.

**The baselines** are fixed now:

- **B1:** LEM for every item, as in run 2.
- **B2:** LPO for every item. It is expected to be the harder one to beat, judging by the file names.

Also reported: the result without the recognised items, the result on the covered items alone with the
baselines on those same items, the hits for each rule, and the hits for each principle. A rule that
fired on no item is reported as untested.

A wrong prediction among the six is reported as "shown to differ" only by citing `separations/`. Those
entries, with what follows from them by proved arrows, separate every pair of the six. They come from
the literature, over several base theories such as BISH and IZF. A separation over one base does not
carry over to another, and none of these is proved for Lean.

**What differs from the published scoring.** `../NEXT.md` scores by run 2's rule and leaves "not
covered" items out. Here they count as not a hit in the headline, so that skipping hard items cannot
improve the result. `../NEXT.md` also leaves out some statements whose answer is already known, and can
score an upper bound from R4c as a hit. Here no selected item is left out, and an upper bound is not a
hit. If a selected item is one of those known statements, the results say so. There is no "unsettled" outcome, because the source has already proved every price.

## Known limits, stated in advance

- Every item is equivalent to one of the six, so "free" can never be a hit. This run does not test the
  claim that a statement which triggers no rule is free. Run 2 tested only that.
- No rule predicts WLPO or LLPO, so no item with either price can be a hit.
- Most R4 predictions are choice principles, which are not among the six, so they cannot be hits. The
  exception is the relation form with candidates in `Bool`, where R4b predicts LEM.

The predictor is not told these three things.

## Order of steps

Each step is committed and pushed before the next one starts, and none of these commits is rewritten.

1. This file.
2. The script, tested only on examples written for the purpose, and the predictor's prompt.
3. The script's output: the counts, the masked sheet, and the SHA-256 of the key and of the iff proofs. If the script has to
   be fixed after it has run on the source, the fix and its reason are listed here.
4. The predictions.
5. The key, the iff proofs, the scores and the results.
