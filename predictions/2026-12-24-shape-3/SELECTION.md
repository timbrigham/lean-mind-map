# Prediction run 3: what the script selected

This is step 3 of `RULE.md`. The script ran on the source on 2026-12-24 (UTC), after the rule, the
script and the prompt had been pushed. The masked sheet is `SHEET.md`.

## Hashes (SHA-256)

- `SHEET.md`: 435136831051cabd656c75f0e4ecb139388db77fe58f5182fa04e1639908f687
- the key, `key.json`: 81a30e506d16b42aa2d99b4fcce1e97b244406376a680e806f5512d59b51301e
- the iff proofs of step 3, `Run3Match.lean`: 1483a46256317889dade90e5f1f1457e5cebe85d4172b1a8f83d9bbbc9082786

The key and the iff proofs are published with the results.

## Counts

| step of `RULE.md` | theorems |
|---|---|
| 1. theorems in the three files | 235 |
| 2. an iff with a source constant as a side | 41 |
| 4. dropped, neither side matched | 6 |
| 4. dropped, both sides matched | 2 |
| 4. dropped, `S` gives a price away | 5 |
| 5. dropped, other axioms | 0 |
| 6. dropped as duplicates | 3 |
| 7. cut at the limit of 24 | 1 |
| **selected** | **24** |

No definitional equality check failed to finish. No listed constant was left unmatched.

## The first run and the matches

The script ran three times on the source.

1. Without any iffs, it found six listed constants that are not definitionally equal to one of the six
   principles, and it selected 6 theorems. That is fewer than 8, but step 3 of the rule was not complete.
2. The six constants were matched by iffs, three to LPO and three to MP. The proofs were written by the
   Claude instance that wrote the script, from the six names and definitions alone, and use no axioms.
   With them, the script selected the 24 theorems and printed `STOP`, because of 2 words of unknown
   origin on the sheet.
3. After the first version of the fix below, it ran again. The sheet and the key did not change by a single byte.

## The fix to the script

The check for unknown words raised a false alarm. Both words were a masked label or a masked variable
with Mathlib's sign for the complement of a set, `ᶜ`, attached. A script established this without
showing the words. The first version of the fix let any library token follow a label or a variable, and
the third run used it. A review found that too loose, so `run.py` now accepts only library tokens without
ASCII letters. The stricter check was then run on its own on `SHEET.md`, with the word lists of the third
run, and it found no unknown words. `test/run_test.py` has four cases that must still be reported. Only the
check changed, not the selection or the masking.

## Limits of the sheet, found in review

These were noted before any prediction was made. The sheet was not changed.

- Item 15 has two variables of type `Setoid`, and the sheet does not show which of them a later term
  uses. "Used but not printed" lists constants only, not variables.
- Items 13 and 23 have the same text. They differ in an instance, which the sheet shows only in the line
  "Used but not printed" of item 13.
- Items 1, 2, 7, 12 and 24 use no constant of the source, so they are short statements in library terms.
  They stay in the headline, as `RULE.md` says. The results will also give the score without them.

At this point the key and the names of the selected theorems have been read by no one in this run.
