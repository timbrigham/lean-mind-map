# Prediction tests: planned, not started

## Run 3 (planned 2026-12-21, not started)

- **The sample:** statements priced in an independent source, a source that is neither this
  repository nor ZeroParadox. The source and the selection rule are fixed and committed before any
  price in it is read.
- **The predictions:** written and committed before the prices are read, then scored against the
  source and, where possible, against a proof.
- **The rules:** R1 to R3 as in `2026-12-21-shape-2/RULE.md`, with R4 split as below. These rules
  are fixed before the sample is seen.

### R4, split (from run 2, item 3)

Both parts are predictions to test. Neither is established. RelZ is relational choice over all types
in `Type`.

- **R4a.** A statement asserting that a function exists, on a domain that is not a finite list,
  whose value at each point is already unique, costs unique choice (AC!).
- **R4b.** A statement that picks one of several candidates at each point of such a domain
  (as a function, a set of representatives or a relation with one value per point) costs a choice
  principle that implies LEM. This is relational choice at least: RelZ, or AC_Bool when the
  candidates lie in `Bool`.
