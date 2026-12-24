# The selection script

- `Select.lean.in` does steps 1 to 5 of `../RULE.md`, finds the duplicates for step 6, and prints the
  statements with every source name replaced.
- `run.py` fills it in, runs it, does the steps that need SHA-256, and writes the sheet and the key.
- `test/` holds examples written for the test, and `run_test.py`, which checks the counts, the items
  and prices, and that a list of planted words does not reach the sheet.

The source modules must be compiled first, with Lean v4.36.0, and on `LEAN_PATH`:

    python run.py OUTDIR Papers.arxiv_2304_07290.ConstructiveReversals \
      PaperLib.Computability.ComputableAnalysis.BishopReal.Omniscience \
      PaperLib.Logic.Constructive.Omniscience.BishopReal

The first run writes `unmatched.json`, the definitions of the listed constants that step 3 could not
match by definitional equality. The iffs proved for them go in a module `Run3Match`, and the script is
run again with that module on the path.

Two readings that `../RULE.md` leaves open are fixed in the script. A proof inside a definition is not
shown on the sheet and is not searched for matched constants. A definition by recursion or by cases is
shown by its equations where Lean generates them, and otherwise by its value.

`run.py` prints `STOP` if a word on the sheet does not come from Lean core, Batteries, Mathlib or the
masking, if Lean's printer left something out, or if a constant has no label. The sheet is not used
until the cause is fixed.
