**Item 1**
- **Rule:** R3
- **Trigger:** "(¬∀ (x4 : ℕ), x1 x4 = 0) → ∃ (x5 : ℕ), x1 x5 = 1"
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

**Item 2**
- **Rule:** R3
- **Trigger:** "(∀ (x3 : ℕ), x1 x3 = 0) ∨ ∃ (x4 : ℕ), x1 x4 = 1"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 3**
- **Rule:** R3
- **Trigger:** "C1ᶜ ⊆ C2 C3 C1" (unfolds to: not `x ≈ 0` implies `x` is apart from every `y ≈ 0`, where apartness is an "∃ (x3 : ℕ)" with a decidable body)
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

**Item 4**
- **Rule:** R3
- **Trigger:** "¬x1 < x2 ∨ ¬x2 < x1" (each `<` is an "∃ (x5 : ℕ)" with a decidable body, and the statement decides between two such searches; the propositions are not arbitrary, so R2 does not apply)
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 5**
- **Rule:** R3
- **Trigger:** "¬x1 ≈ 0 → … C7 x3 → C8 x3 → C9 (C10 C3 …) x3" (the apartness `C3` must be produced from a negated equality)
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** no

**Item 6**
- **Rule:** R3
- **Trigger:** "x1 ≠ 0 → C14 x1 0"
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

**Item 7**
- **Rule:** R3
- **Trigger:** "(¬∀ (x6 : ℕ), x1 x6 = 0) → ∃ (x7 : ℕ), x1 x7 = 1"
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

**Item 8**
- **Rule:** R3
- **Trigger:** "C8 (C16 C3 0)" (unfolds to: for every `x`, `x` is apart from 0 or it is not)
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 9**
- **Rule:** R3
- **Trigger:** "¬x1 < 0 ∨ ¬0 < x1" (decides between two negated searches over ℕ; the propositions are not arbitrary, so R2 does not apply)
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 10**
- **Rule:** R3
- **Trigger:** "x1 = x2 ∨ C14 x1 x2"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 11**
- **Rule:** R3
- **Trigger:** "C17 x1 → x1.IsIrrefl → C18 C3 x1" (any extensional irreflexive relation, such as the negated equality, must imply the apartness `C3`)
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** no

**Item 12**
- **Rule:** R3
- **Trigger:** "(∀ (x5 : ℕ), x1 x5 = 0) ∨ ∃ (x6 : ℕ), x1 x6 = 1"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 13**
- **Rule:** R1
- **Trigger:** "∀ {x1 : Type} (x2 : Setoid x1)" with "x2 x4 x5 ↔ (x4, x5) ∉ x3" (an arbitrary equivalence, hence an arbitrary proposition, must equal a negation)
- **R4 answers:** 1: no (the relation is not asserted to have exactly one value at each point)
- **Prediction:** LEM
- **Recognised:** no

**Item 14**
- **Rule:** R3
- **Trigger:** "¬x1 ≈ 0 → (x1, 0) ∈ C3"
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

**Item 15**
- **Rule:** R1
- **Trigger:** "(x3 : Setoid x1)" with "x3 x9 x10 ↔ (x9, x10) ∉ x8" (an arbitrary coarser equivalence must equal a negation)
- **R4 answers:** 1: no (the relation is not asserted to have exactly one value at each point)
- **Prediction:** LEM
- **Recognised:** no

**Item 16**
- **Rule:** R3
- **Trigger:** "x1 = 0 ∨ C14 x1 0"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 17**
- **Rule:** R3
- **Trigger:** "C2 C3 C1 = C1ᶜ" (the inclusion from right to left turns a negated equality into an apartness)
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

**Item 18**
- **Rule:** R3
- **Trigger:** "C9 C3 C1" (unfolds to: if `y ≈ 0`, then `x ≈ 0` or `x` is apart from `y`)
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 19**
- **Rule:** R3
- **Trigger:** "x1 ≈ 0 ∨ (x1, 0) ∈ C3"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

**Item 20**
- **Rule:** R3
- **Trigger:** "C21 C3 (C16 C3 0)" (unfolds to: every `x` is apart from 0, or is apart from everything that is apart from 0)
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** no

**Item 21**
- **Rule:** R3
- **Trigger:** "C22 x3 → C23 (C24 x1) C3 x3" (an extensional map must reflect apartness, so an "∃ (x3 : ℕ)" must be produced from a negated equality)
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

**Item 22**
- **Rule:** R3
- **Trigger:** "¬x1 ≤ x2 → x2 < x1" (`≤` is defined as "¬x2 < x1", so this removes a double negation from a search over ℕ)
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

**Item 23**
- **Rule:** R1
- **Trigger:** "∀ {x1 : Type} (x2 : Setoid x1)" with "x2 x4 x5 ↔ (x4, x5) ∉ x3" (an arbitrary equivalence must equal a negation)
- **R4 answers:** 1: no (the relation is not asserted to have exactly one value at each point)
- **Prediction:** LEM
- **Recognised:** no

**Item 24**
- **Rule:** R1
- **Trigger:** "∀ (x1 : Prop), ¬¬x1 → x1"
- **R4 answers:** 1: no
- **Prediction:** LEM
- **Recognised:** yes
