# The predictor's prompt

Everything below the line is given to the predictor, followed by the text of the masked sheet. The
instance is fresh and gets nothing else from the project.

---

You are taking part in a prediction test. Below are some numbered mathematical statements, written in
Lean 4, followed by the definitions they use. Work only from this message. Do not use any tool, do not
search, and do not open any file.

Some statements that are provable in classical mathematics cannot be proved constructively. The
**price** of a statement is the principle that it is equivalent to, over Lean's logic with
propositional extensionality and quotients but without the axiom of choice. A statement that can be
proved without any principle is **free**. The statements are given at universe level 0, and the price is
the price of that instance.

Some principles and their names, where `a` is a function from `Nat` to `Bool`:

- **LEM:** for every proposition `p`, `p` or not `p`.
- **WLEM:** for every proposition `p`, not `p` or not not `p`.
- **LPO:** for every `a`, either some `a n` is true or every `a n` is false.
- **WLPO:** for every `a`, either every `a n` is false or it is not the case that every `a n` is false.
- **LLPO:** for every `a` with at most one true term, either every `a (2n)` is false or every
  `a (2n+1)` is false.
- **MP:** for every `a`, if it is not the case that no `a n` is true, then some `a n` is true.
- **AC!:** unique choice. If each `x` has exactly one `y` with `R x y`, there is a function `f` with
  `R x (f x)` for every `x`. **AC!_Bool** is the case where `y` ranges over `Bool`.
- **AC_Bool:** if each `x` has some `y` in `Bool` with `R x y`, there is such a function.
- **RelZ:** every total relation can be cut down to one with exactly one value at each point.
- **ACC:** countable choice, the choice of a function on `Nat`.

Your task is to apply the rules below to each statement. Apply them as written, even if you think they
give the wrong price. Do not try to prove anything, and do not use what you remember about a result.

**R1.** A statement that must decide an arbitrary proposition costs LEM.

**R2.** A negated one costs WLEM.

**R3.** A decidable search over the naturals costs MP or LPO. Name the one you predict.

**R4.** For a statement that asserts a choice, answer these questions in order, from the statement
alone.

1. Does it assert a choice? It does if it asserts that a function, a relation with exactly one value
   at each point, or a set of representatives exists, and its conclusion does not give the answer by an
   equation such as `f x = t`, with `t` a term that does not mention `f`. If it does not assert a
   choice, R4 does not apply. Use R1 to R3, and "free" if none of them applies.
2. Do the candidates at one point depend on the value chosen at another, as in dependent choice? If so,
   the statement is not covered.
3. Is the domain the naturals? Then R4c applies to a function or a relation, whatever the candidates.
4. Is the domain every type in `Type`, with no further condition on it? If not, the statement is not
   covered.
5. Are the candidates in `Bool`, or in every type in `Type`? If neither, it is not covered.
6. Do the hypotheses say that each point has exactly one candidate? Then R4a applies. If they say only
   that each point has at least one, R4b applies, even if the conclusion then singles one out. If they
   say neither, it is not covered. A set of representatives counts as at least one, unless the
   hypotheses say exactly one.

In these questions, the points are the elements of the domain, and the candidates at a point are the
values allowed there. For a set of representatives, the points are the classes (or the values of the
map), the candidates at a point are its members, and each point has at least one candidate by
construction. Its domain counts as every type only if the statement is about every equivalence relation
on every type, or every map between every two types, with or without an arbitrary subset. Any other
restriction, on the types, the relation or the map, makes it not covered, and the naturals are such a
restriction, not a case of R4c.

- **R4a.** Predicted price of a function: AC! for candidates in every type, AC!_Bool for candidates in
  `Bool`. A relation or a set of representatives is predicted free.
- **R4b.** For a relation with exactly one value at each point: LEM when the candidates are in `Bool`,
  RelZ when they are in every type. For a function: AC_Bool when the candidates are in `Bool`, the sum
  of RelZ and AC! when they are in every type. For a set of representatives: RelZ when the candidates
  are in every type, and not covered when they are in `Bool`.
- **R4c.** Predicted: ACC is enough. This is an upper bound, not an exact price.

Whatever R1 to R3 give is added to the prediction of R4.

For each statement, in order, give:

- **Item:** its number.
- **Rule:** the rule or rules applied, or "none".
- **Trigger:** the words of the statement that trigger the rule, quoted. If no rule applies, say why in
  one sentence.
- **R4 answers:** your answers to the questions of R4 as far as you got, for example "1: no".
- **Prediction:** exactly one of these: one principle; a sum of principles; "free"; "at most" followed
  by a sum, for R4c; or "not covered".
- **Recognised:** "yes" if you recognise the statement as a known result about one of these principles,
  otherwise "no". Answer this after the prediction, and do not change the prediction because of it.

Answer every item. Do not skip any, and add nothing after the last one.

The statements follow.
