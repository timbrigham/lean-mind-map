# Prediction tests: plans

## Run 3 (planned 2026-12-21, done 2026-12-24)

The results are in `2026-12-24-shape-3/RESULTS.md`. The plan below is kept as it was before the run. No
item of run 3 triggered R4, so R4 is still untested on an independent source.

A control was run afterwards, with the same model and the same statements but without the rules. It hit all
24 statements in each of 10 runs, and the model with the rules hit 22 in each of 10. So run 3 does not show
that the rules help this model. See `2026-12-24-shape-3-control/RESULTS.md`. A later run needs a control from
the start, and statements that the model does not already price correctly without the rules.

- **The sample:** statements priced in an independent source, a source that is neither this
  repository nor ZeroParadox. The source and the selection rule are fixed and committed before any
  price in it is read.
- **The predictions:** written and committed before the prices are read, then scored against the
  source and, where possible, against a proof.
- **The rules:** R1 to R3 as in `2026-12-21-shape-2/RULE.md`, with R4 split as below. These rules
  are fixed before the sample is seen.

### R4, split (from run 2, item 3)

R4 was split after run 2, and the split was rewritten on 2026-12-22, before run 3 started.

**What is already known.** Take the general statement: every total relation from `A` to `B` can be cut
down to one value at each point, for every domain `A` in `Type`. Its price depends on the form of the
answer and on the candidates `B`:

| Form of the answer | `B` is `Bool` | every `B` in `Type` |
|---|---|---|
| a relation with exactly one value at each point | LEM | RelZ |
| a function | AC_Bool | RelZ and AC! |

RelZ is the name used here for the relation form over every `B`: relational choice over all types in
`Type`. The other three entries are proved in `proofs/PickOne.lean`. A third form is a set of
representatives. Two general statements of that form are equivalent to RelZ, over all types in `Type`:

- every equivalence relation has a set with exactly one member of each class (`proofs/PickOne.lean`);
- `Set.exists_subset_bijOn`, run 2's item 3 (the theorem cited in the addendum to
  `2026-12-21-shape-2/RESULTS.md`).

**What run 3 tests.** Whether a particular theorem of one of these shapes has the same price as the
general statement. The instance at universe 0 is priced. The points are the elements of the domain,
and the candidates at a point are the values allowed there. For a set of
representatives, the points are the classes (or the values of the map), the candidates at a point are
its members, and each point has at least one candidate by construction. Its domain counts as
every type only if the statement is about every equivalence relation on every type, or every map
between every two types, with or without an arbitrary subset. Any other restriction, on the types, the
relation or the map, makes it not covered, and the naturals are such a restriction, not a case of R4c.

Answer these in order, from the statement alone:

1. **Does it assert a choice?** It does if it asserts that a function, a relation with exactly one
   value at each point, or a set of representatives exists, and its conclusion does not give the
   answer by an equation such as `f x = t`, with `t` a term that does not mention `f`. If it does not
   assert a choice, R4 does not apply. Use R1 to R3, and "free" if none of them applies.
2. **Do the candidates at one point depend on the value chosen at another,** as in dependent choice?
   If so, the statement is not covered.
3. **Is the domain the naturals?** Then R4c applies to a function or a relation, whatever the
   candidates.
4. **Is the domain every type in `Type`, with no further condition on it?** If not, the statement is
   not covered.
5. **Are the candidates in `Bool`, or in every type in `Type`?** If neither, it is not covered.
6. **Do the hypotheses say that each point has exactly one candidate?** Then R4a applies. If they say
   only that each point has at least one, R4b applies, even if the conclusion then singles one out.
   If they say neither, it is not covered. A set of representatives counts as at least one, unless the
   hypotheses say exactly one.

The rules:

- **R4a.** Predicted price of a function: AC! for candidates in every type, AC!_Bool for candidates in
  `Bool`. A relation or a set of representatives is predicted free, since the only candidates already
  form one.
- **R4b.** Predicted price: the table entry for a relation or a function. For a set of
  representatives, RelZ when the candidates are in every type, and not covered when they are in
  `Bool`.
- **R4c.** Predicted: countable choice (ACC) is enough. This is an upper bound, not an exact price.

R4a and R4b predict exact prices. Whatever R1 to R3 give is added to the prediction, and where R3
applies the prediction names either MP or LPO.

**Scoring.**

- R1 to R3, "free", R4a and R4b are scored by the settling and scoring section of
  `2026-12-21-shape-2/RULE.md`, where "free" is called accidental.
- R4c is reported separately, since a bound is easier to meet than an exact price. It is a hit if the
  statement is proved from ACC and whatever R1 to R3 give, a miss if it is shown not to follow from
  them, and otherwise unsettled.
- Not scored, and not predicted free: a statement that is not covered.
- Not scored, because the answer is already known: any of these, word for word up to notation. A
  statement that is only proved equivalent to one of them is scored.
  - the general statement in the relation or function form, for candidates in `Bool` or in every type;
  - the general statement in either form with the naturals as the domain, whatever the candidates;
  - unique choice, over every type or over the naturals, whatever the candidates;
  - the two general statements about representatives above.
