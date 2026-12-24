**Item:** 1
**Reason:** A binary sequence that is not constantly 0 must take the value 1 somewhere, which is Markov's principle written with `Fin 2`.
**Prediction:** MP
**Recognised:** yes

**Item:** 2
**Reason:** This is the limited principle of omniscience written with `Fin 2` in place of `Bool`.
**Prediction:** LPO
**Recognised:** yes

**Item:** 3
**Reason:** It says that a real not equal to 0 is apart from every real equal to 0, which turns the double negation of an existential over `Nat` into the existential.
**Prediction:** MP
**Recognised:** yes

**Item:** 4
**Reason:** It says that any two reals satisfy `y ≤ x` or `x ≤ y`, and this comparability of reals encodes the choice between even and odd terms.
**Prediction:** LLPO
**Recognised:** yes

**Item:** 5
**Reason:** Taking the detachable subset of points equal to 0 forces `x # 0` from `¬x ≈ 0`, and conversely that implication settles every detachable subset of the two-class set.
**Prediction:** MP
**Recognised:** no

**Item:** 6
**Reason:** It says that a nonzero real is apart from 0, which is the real-number form of Markov's principle.
**Prediction:** MP
**Recognised:** yes

**Item:** 7
**Reason:** This is Markov's principle for sequences of natural numbers restricted to the values 0 and 1.
**Prediction:** MP
**Recognised:** yes

**Item:** 8
**Reason:** Deciding whether a real is apart from 0 decides an existential over `Nat` with a decidable body, and the negative case gives that all terms are false.
**Prediction:** LPO
**Recognised:** yes

**Item:** 9
**Reason:** It says that every real is `≥ 0` or `≤ 0`, which is the sign form of the lesser limited principle.
**Prediction:** LLPO
**Recognised:** yes

**Item:** 10
**Reason:** It says that any two reals are equal or apart, which decides whether a binary sequence has a true term.
**Prediction:** LPO
**Recognised:** yes

**Item:** 11
**Reason:** Applied to the relation `¬x ≈ y` it gives that unequal reals are apart, and conversely any irreflexive extensional relation implies inequality.
**Prediction:** MP
**Recognised:** no

**Item:** 12
**Reason:** This is the limited principle of omniscience for natural-number sequences restricted to the values 0 and 1.
**Prediction:** LPO
**Recognised:** yes

**Item:** 13
**Reason:** A setoid on `Bool` that relates the two points exactly when `p` holds would make `p` equivalent to a negation, so every proposition would be stable under double negation.
**Prediction:** LEM
**Recognised:** no

**Item:** 14
**Reason:** It says that a real not equivalent to 0 is apart from 0, which is Markov's principle for Cauchy reals.
**Prediction:** MP
**Recognised:** yes

**Item:** 15
**Reason:** With equality as the base setoid, an arbitrary coarser setoid would be the negation of a relation, which makes every proposition stable under double negation.
**Prediction:** LEM
**Recognised:** no

**Item:** 16
**Reason:** It says that every real is equal to 0 or apart from 0, which is the real-number form of the limited principle of omniscience.
**Prediction:** LPO
**Recognised:** yes

**Item:** 17
**Reason:** One inclusion is free, and the other says that a real not equal to 0 is apart from 0.
**Prediction:** MP
**Recognised:** yes

**Item:** 18
**Reason:** Strong extensionality of the set of reals equal to 0, tested at the point 0, says that every real is equal to 0 or apart from 0.
**Prediction:** LPO
**Recognised:** no

**Item:** 19
**Reason:** It says that every Cauchy real is equivalent to 0 or apart from 0, which decides whether a binary sequence has a true term.
**Prediction:** LPO
**Recognised:** yes

**Item:** 20
**Reason:** Being apart from every real that is apart from 0 amounts to being equal to 0, so the statement says that each real is apart from 0 or equal to 0.
**Prediction:** LPO
**Recognised:** no

**Item:** 21
**Reason:** A family supported on the points equal to 0 or to a nonzero `x` carries an extensional map with values 0 and 1, whose strong extensionality gives `x # 0`, and the converse uses only that unequal reals are apart.
**Prediction:** MP
**Recognised:** no

**Item:** 22
**Reason:** Since `x ≤ y` is defined as `¬y < x`, the statement is double-negation elimination for the strict order, which is an existential over `Nat` with a decidable body.
**Prediction:** MP
**Recognised:** yes

**Item:** 23
**Reason:** Every equivalence relation would be the negation of an apartness, and a two-point setoid coding `p` then gives double-negation elimination for `p`.
**Prediction:** LEM
**Recognised:** no

**Item:** 24
**Reason:** Double-negation elimination for all propositions is equivalent to excluded middle, because `¬¬(p ∨ ¬p)` is provable.
**Prediction:** LEM
**Recognised:** yes
