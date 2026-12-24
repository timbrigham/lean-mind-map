**Item 1**
- Rule: R3
- Trigger: "(¬∀ (x4 : ℕ), x1 x4 = 0) → ∃ (x5 : ℕ), x1 x5 = 1"
- R4 answers: 1: no
- Prediction: MP
- Recognised: yes

**Item 2**
- Rule: R3
- Trigger: "(∀ (x3 : ℕ), x1 x3 = 0) ∨ ∃ (x4 : ℕ), x1 x4 = 1"
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 3**
- Rule: R3
- Trigger: "C1ᶜ ⊆ C2 C3 C1" (from "not ≈ 0", find the index that witnesses `<` in C43, "∃ (x3 : ℕ), C54 x3 < C53 x2 x3 - C53 x1 x3")
- R4 answers: 1: no
- Prediction: MP
- Recognised: no

**Item 4**
- Rule: R3
- Trigger: "¬x1 < x2 ∨ ¬x2 < x1" (a disjunction about the search in C52, "∃ (x5 : ℕ), …"; the propositions are not arbitrary, so R2 does not apply)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 5**
- Rule: R3
- Trigger: "¬x1 ≈ 0 → … C7 x3 → C8 x3 → C9 (C10 C3 …) x3" (membership is already decided by "C8 x3"; what remains is to get the witness of apartness from "¬x1 ≈ 0")
- R4 answers: 1: no
- Prediction: MP
- Recognised: no

**Item 6**
- Rule: R3
- Trigger: "x1 ≠ 0 → C14 x1 0"
- R4 answers: 1: no
- Prediction: MP
- Recognised: yes

**Item 7**
- Rule: R3
- Trigger: "(¬∀ (x6 : ℕ), x1 x6 = 0) → ∃ (x7 : ℕ), x1 x7 = 1"
- R4 answers: 1: no
- Prediction: MP
- Recognised: yes

**Item 8**
- Rule: R3
- Trigger: "C8 (C16 C3 0)" (by C8, "x3 ∈ x2 ∨ x3 ∈ x2ᶜ", which decides whether a real is apart from 0)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: no

**Item 9**
- Rule: R3
- Trigger: "¬x1 < 0 ∨ ¬0 < x1" (a disjunction about the search in C52; the propositions are not arbitrary, so R2 does not apply)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 10**
- Rule: R3
- Trigger: "x1 = x2 ∨ C14 x1 x2"
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 11**
- Rule: R3
- Trigger: "C17 x1 → x1.IsIrrefl → C18 C3 x1" (the hypotheses give only "not ≈", and the conclusion needs a witness of apartness)
- R4 answers: 1: no
- Prediction: MP
- Recognised: no

**Item 12**
- Rule: R3
- Trigger: "(∀ (x5 : ℕ), x1 x5 = 0) ∨ ∃ (x6 : ℕ), x1 x6 = 1"
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 13**
- Rule: R1
- Trigger: "∀ {x1 : Type} (x2 : Setoid x1)" with "x2 x4 x5 ↔ (x4, x5) ∉ x3" (an arbitrary equivalence, which can encode any proposition, must be the negation of a relation)
- R4 answers: 1: no (the relation asserted is not one with exactly one value at each point)
- Prediction: LEM
- Recognised: no

**Item 14**
- Rule: R3
- Trigger: "¬x1 ≈ 0 → (x1, 0) ∈ C3"
- R4 answers: 1: no
- Prediction: MP
- Recognised: yes

**Item 15**
- Rule: R1
- Trigger: "(x3 : Setoid x1)" with "x3 x9 x10 ↔ (x9, x10) ∉ x8" (an arbitrary equivalence must be the negation of a relation)
- R4 answers: 1: no (the relation asserted is not one with exactly one value at each point)
- Prediction: LEM
- Recognised: no

**Item 16**
- Rule: R3
- Trigger: "x1 = 0 ∨ C14 x1 0"
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 17**
- Rule: R3
- Trigger: "C2 C3 C1 = C1ᶜ" (the inclusion from right to left needs a witness of apartness from "not ≈ 0")
- R4 answers: 1: no
- Prediction: MP
- Recognised: no

**Item 18**
- Rule: R3
- Trigger: "C9 C3 C1" (by C9, "x4 ∈ x3 ∨ (x4, x5) ∈ x2", that is, ≈ 0 or apart)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: no

**Item 19**
- Rule: R3
- Trigger: "x1 ≈ 0 ∨ (x1, 0) ∈ C3"
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 20**
- Rule: R3
- Trigger: "C21 C3 (C16 C3 0)" (by C21, "x4 ∈ x3 ∨ x4 ∈ C2 x2 x3", which decides whether a real is apart from 0)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: no

**Item 21**
- Rule: R3
- Trigger: "C22 x3 → C23 (C24 x1) C3 x3" (extensionality gives only "not ≈" for the first components, and the conclusion needs a witness of apartness)
- R4 answers: 1: no
- Prediction: MP
- Recognised: no

**Item 22**
- Rule: R3
- Trigger: "¬x1 ≤ x2 → x2 < x1"
- R4 answers: 1: no
- Prediction: MP
- Recognised: yes

**Item 23**
- Rule: R1
- Trigger: "∀ {x1 : Type} (x2 : Setoid x1)" with "x2 x4 x5 ↔ (x4, x5) ∉ x3" (an arbitrary equivalence must be the negation of a relation)
- R4 answers: 1: no (the relation asserted is not one with exactly one value at each point)
- Prediction: LEM
- Recognised: no

**Item 24**
- Rule: R1
- Trigger: "∀ (x1 : Prop), ¬¬x1 → x1"
- R4 answers: 1: no
- Prediction: LEM
- Recognised: yes
