**Item 1**
- **Reason:** For a binary sequence, this says that if not every term is 0 then some term is 1, which is Markov's principle directly.
- **Prediction:** MP
- **Recognised:** yes

**Item 2**
- **Reason:** Either all terms are 0 or some term is 1 is LPO with `Fin 2` in place of `Bool`.
- **Prediction:** LPO
- **Recognised:** yes

**Item 3**
- **Reason:** It says that a regular-sequence real not equal to 0 is apart from everything equal to 0, which turns a negated universal into an existential witness.
- **Prediction:** MP
- **Recognised:** yes

**Item 4**
- **Reason:** It says that `x ≥ y` or `y ≥ x` for reals, and since the goal is a proposition, representatives can be taken from the quotient without choice.
- **Prediction:** LLPO
- **Recognised:** yes

**Item 5**
- **Reason:** Taking the detachable subset of points equal to `x1` in the two-point set forces `0` and `x1` to be apart whenever they are unequal, and conversely that implication suffices.
- **Prediction:** MP
- **Recognised:** no

**Item 6**
- **Reason:** It says that a nonzero quotient real is apart from 0, which is Markov's principle for reals.
- **Prediction:** MP
- **Recognised:** yes

**Item 7**
- **Reason:** This is Markov's principle for sequences of naturals with values 0 or 1.
- **Prediction:** MP
- **Recognised:** yes

**Item 8**
- **Reason:** It says that being apart from 0 is decidable for every real, which decides an arbitrary existential statement over a binary sequence.
- **Prediction:** LPO
- **Recognised:** yes

**Item 9**
- **Reason:** It says that every real is `≥ 0` or `≤ 0`, which is the sign form of LLPO.
- **Prediction:** LLPO
- **Recognised:** yes

**Item 10**
- **Reason:** It says that any two reals are equal or apart, which reduces to deciding whether a binary sequence has a true term.
- **Prediction:** LPO
- **Recognised:** yes

**Item 11**
- **Reason:** The largest extensional irreflexive relation is inequality, so the statement says that inequality implies apartness.
- **Prediction:** MP
- **Recognised:** no

**Item 12**
- **Reason:** This is LPO for sequences of naturals with values 0 or 1.
- **Prediction:** LPO
- **Recognised:** yes

**Item 13**
- **Reason:** Being the complement of a relation makes every equivalence relation stable under double negation, and applying this to `Bool` with its two points identified when `p` holds gives LEM, while LEM makes the complement an apartness.
- **Prediction:** LEM
- **Recognised:** no

**Item 14**
- **Reason:** It says that a real not equal to 0 is apart from 0, which is Markov's principle for reals.
- **Prediction:** MP
- **Recognised:** yes

**Item 15**
- **Reason:** Taking the smaller setoid to be equality gives the statement that every equivalence relation is the complement of an apartness, which forces double negation elimination for all propositions.
- **Prediction:** LEM
- **Recognised:** no

**Item 16**
- **Reason:** It says that every quotient real is equal to 0 or apart from 0, which is the standard real-number form of LPO.
- **Prediction:** LPO
- **Recognised:** yes

**Item 17**
- **Reason:** One inclusion is free, and the other says that not equal to 0 implies apart from 0.
- **Prediction:** MP
- **Recognised:** yes

**Item 18**
- **Reason:** Putting 0 for the member of the set gives that every real is equal to 0 or apart from 0.
- **Prediction:** LPO
- **Recognised:** no

**Item 19**
- **Reason:** It says that every regular-sequence real is equal to 0 or apart from 0.
- **Prediction:** LPO
- **Recognised:** yes

**Item 20**
- **Reason:** A real apart from everything that is apart from 0 must equal 0, so the statement says that every real is apart from 0 or equal to 0.
- **Prediction:** LPO
- **Recognised:** no

**Item 21**
- **Reason:** Choosing a family supported on two unequal reals gives an extensional map sending them to 0 and 1, so strong extensionality makes them apart, and conversely Markov's principle gives strong extensionality.
- **Prediction:** MP
- **Recognised:** no

**Item 22**
- **Reason:** Since `≤` is defined as the negation of the reversed `<`, this is double negation elimination for `<`, an existential over a decidable predicate.
- **Prediction:** MP
- **Recognised:** yes

**Item 23**
- **Reason:** Every equivalence relation being the complement of an apartness makes it stable under double negation, and a two-point type with an arbitrary proposition as its identification gives LEM.
- **Prediction:** LEM
- **Recognised:** no

**Item 24**
- **Reason:** Double negation elimination for all propositions is equivalent to excluded middle.
- **Prediction:** LEM
- **Recognised:** yes
