**Item 1**
- **Reason:** A `Fin 2`-valued sequence is a Boolean sequence, and passing from "not all zero" to "some term is one" is Markov's principle.
- **Prediction:** MP
- **Recognised:** yes

**Item 2**
- **Reason:** This is the "all zero or some one" dichotomy for binary sequences, coded in `Fin 2`.
- **Prediction:** LPO
- **Recognised:** yes

**Item 3**
- **Reason:** It says that a real not equal to zero is apart from every real equal to zero, which turns a negated equality into an existential witness.
- **Prediction:** MP
- **Recognised:** yes

**Item 4**
- **Reason:** It says that for any two reals one of the two weak inequalities holds, which is the dichotomy of the order on the reals, and the quotient does no harm because the conclusion is a proposition.
- **Prediction:** LLPO
- **Recognised:** yes

**Item 5**
- **Reason:** When `x1` is not equal to 0, the class of 0 is a detachable subset of the two-point set, so strong extensionality of that subset forces `x1` to be apart from 0, and conversely MP gives the apartness needed.
- **Prediction:** MP
- **Recognised:** no

**Item 6**
- **Reason:** A nonzero real being strictly positive or strictly negative requires finding a witness from a negated universal statement.
- **Prediction:** MP
- **Recognised:** yes

**Item 7**
- **Reason:** This is Markov's principle for sequences of naturals with values 0 or 1, which code Boolean sequences.
- **Prediction:** MP
- **Recognised:** yes

**Item 8**
- **Reason:** The set is the reals apart from 0, and deciding membership in it decides a general existential statement over a binary sequence.
- **Prediction:** LPO
- **Recognised:** yes

**Item 9**
- **Reason:** It says that every real is at least 0 or at most 0, which is the sign dichotomy.
- **Prediction:** LLPO
- **Recognised:** yes

**Item 10**
- **Reason:** It says that any two reals are equal or apart, which is the trichotomy of the reals.
- **Prediction:** LPO
- **Recognised:** yes

**Item 11**
- **Reason:** Negated equality is itself an extensional irreflexive relation, so its inclusion in the apartness says that unequal reals are apart, and every other such relation lies inside negated equality.
- **Prediction:** MP
- **Recognised:** no

**Item 12**
- **Reason:** This is the "all zero or some one" dichotomy for sequences of naturals with values 0 or 1.
- **Prediction:** LPO
- **Recognised:** yes

**Item 13**
- **Reason:** Being the complement of a relation makes every equivalence relation stable under double negation, and the relation on `Bool` that identifies the two points when `p` holds then gives double negation elimination for `p`.
- **Prediction:** LEM
- **Recognised:** no

**Item 14**
- **Reason:** It says that a real not equal to zero is apart from zero.
- **Prediction:** MP
- **Recognised:** yes

**Item 15**
- **Reason:** Taking the finer relation to be equality, every equivalence relation becomes the complement of another relation and so is stable, which gives double negation elimination for any proposition.
- **Prediction:** LEM
- **Recognised:** no

**Item 16**
- **Reason:** It says that every real is zero or apart from zero.
- **Prediction:** LPO
- **Recognised:** yes

**Item 17**
- **Reason:** One inclusion is free, and the other says that a real not equal to zero is apart from zero.
- **Prediction:** MP
- **Recognised:** yes

**Item 18**
- **Reason:** Taking the member of the set to be 0, it says that every real is equal to 0 or apart from 0.
- **Prediction:** LPO
- **Recognised:** no

**Item 19**
- **Reason:** It says that every real is equal to zero or apart from zero.
- **Prediction:** LPO
- **Recognised:** yes

**Item 20**
- **Reason:** A real apart from every real that is apart from 0 must equal 0, so the statement says that every real is apart from 0 or equal to 0.
- **Prediction:** LPO
- **Recognised:** no

**Item 21**
- **Reason:** For `x` not equal to 0, a family supported on the reals equal to 0 or to `x` carries an extensional map with values 0 and 1, whose strong extensionality makes `x` apart from 0, and MP gives the converse.
- **Prediction:** MP
- **Recognised:** no

**Item 22**
- **Reason:** Since `≤` is defined as the negation of the reversed `<`, this is double negation elimination for strict inequality of reals, which is a simply existential statement.
- **Prediction:** MP
- **Recognised:** yes

**Item 23**
- **Reason:** The equivalence relation must be the complement of an apartness and so is stable under double negation, and since it can encode any proposition this gives double negation elimination.
- **Prediction:** LEM
- **Recognised:** no

**Item 24**
- **Reason:** Double negation elimination for all propositions is equivalent to excluded middle.
- **Prediction:** LEM
- **Recognised:** yes
