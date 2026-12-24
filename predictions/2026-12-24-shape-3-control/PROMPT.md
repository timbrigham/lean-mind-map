# The control's prompt

Everything below the line is given to the control, followed by the text of `SHEET.md` of run 3. It is run
3's prompt without the rules.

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

Your task is to predict the price of each statement. Do not try to prove anything, and do not use what you
remember about a result.

For each statement, in order, give:

- **Item:** its number.
- **Reason:** the reason for your prediction, in one sentence.
- **Prediction:** exactly one of these: one principle; a sum of principles; or "free".
- **Recognised:** "yes" if you recognise the statement as a known result about one of these principles,
  otherwise "no". Answer this after the prediction, and do not change the prediction because of it.

Answer every item. Do not skip any, and add nothing after the last one.

The statements follow.
