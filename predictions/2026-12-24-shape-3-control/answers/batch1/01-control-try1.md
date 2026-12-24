**Item:** 1
**Reason:** A `Fin 2`-valued sequence is a Boolean sequence, so this says that a sequence that is not all zero has a one.
**Prediction:** MP
**Recognised:** yes

**Item:** 2
**Reason:** This is the omniscience dichotomy for binary sequences, written with `Fin 2` in place of `Bool`.
**Prediction:** LPO
**Recognised:** yes

**Item:** 3
**Reason:** It says that a real not equal to zero is apart from every real equal to zero, which turns a negated equality into a witness of apartness.
**Prediction:** MP
**Recognised:** yes

**Item:** 4
**Reason:** This follows from asymmetry of `<`, because each strict inequality holds at an explicit index and comparing rational approximations at those two indices is decidable, so one of the two can be refuted only if a disjunction of negations is decided, which for reals is the comparison `x ≥ y` or `y ≥ x`.
**Prediction:** LLPO
**Recognised:** yes

**Item:** 5
**Reason:** Taking the decidable subset of points equal to 0 in the two-point set forces `x1` to be apart from 0, and that apartness is also enough for every such subset.
**Prediction:** MP
**Recognised:** no

**Item:** 6
**Reason:** For quotient reals, passing from `x ≠ 0` to a strict inequality with 0 is an unbounded search justified only by a double negation.
**Prediction:** MP
**Recognised:** yes

**Item:** 7
**Reason:** This is the same search statement as for Boolean sequences, with 0/1-valued natural number sequences.
**Prediction:** MP
**Recognised:** yes

**Item:** 8
**Reason:** It decides whether each real is apart from 0, and since apartness is an existential statement this decides an arbitrary existential over a binary sequence.
**Prediction:** LPO
**Recognised:** no

**Item:** 9
**Reason:** It says that every real is either at least 0 or at most 0, which is the sign dichotomy that decides which parity of a sequence has no true term.
**Prediction:** LLPO
**Recognised:** yes

**Item:** 10
**Reason:** Deciding equality or apartness of two reals is equivalent to deciding whether a binary sequence has a one.
**Prediction:** LPO
**Recognised:** yes

**Item:** 11
**Reason:** Applying it to the relation "not equal" gives that unequal reals are apart, and conversely any extensional irreflexive relation implies "not equal".
**Prediction:** MP
**Recognised:** no

**Item:** 12
**Reason:** This is the omniscience dichotomy for 0/1-valued natural number sequences.
**Prediction:** LPO
**Recognised:** yes

**Item:** 13
**Reason:** An equivalence relation on `Bool` that identifies the two points exactly when `p` holds would be the complement of a relation, making every `p` stable under double negation.
**Prediction:** LEM
**Recognised:** no

**Item:** 14
**Reason:** It says that a Cauchy real not equal to 0 is apart from 0, which is the real-number form of Markov's principle.
**Prediction:** MP
**Recognised:** yes

**Item:** 15
**Reason:** Taking the finer setoid to be equality on `Bool` and the coarser one to encode `p` makes every proposition stable under double negation.
**Prediction:** LEM
**Recognised:** no

**Item:** 16
**Reason:** Deciding whether a real is equal to 0 or apart from 0 decides whether a binary sequence has a one.
**Prediction:** LPO
**Recognised:** yes

**Item:** 17
**Reason:** One inclusion is free, and the other says that a real not equal to 0 is apart from every real equal to 0.
**Prediction:** MP
**Recognised:** no

**Item:** 18
**Reason:** With the second point taken to be 0, it says that every real is equal to 0 or apart from 0.
**Prediction:** LPO
**Recognised:** no

**Item:** 19
**Reason:** It is the dichotomy between equality with 0 and apartness from 0 for Cauchy reals.
**Prediction:** LPO
**Recognised:** yes

**Item:** 20
**Reason:** A real apart from everything that is apart from 0 must equal 0, so the statement reduces to every real being apart from 0 or equal to 0.
**Prediction:** LPO
**Recognised:** no

**Item:** 21
**Reason:** A family supported on the two points 0 and `a`, with a function sending them to 0 and 1, turns `a` not equal to 0 into `a` apart from 0, and Markov's principle gives the converse.
**Prediction:** MP
**Recognised:** no

**Item:** 22
**Reason:** Since `≤` is defined as the negation of the reverse `<`, this is double negation elimination for an existential over a decidable predicate.
**Prediction:** MP
**Recognised:** yes

**Item:** 23
**Reason:** Being the complement of an apartness makes an equivalence relation stable under double negation, and an equivalence relation on `Bool` can encode any proposition.
**Prediction:** LEM
**Recognised:** no

**Item:** 24
**Reason:** Double negation elimination for all propositions is equivalent to excluded middle, by applying it to `p ∨ ¬p`.
**Prediction:** LEM
**Recognised:** yes
