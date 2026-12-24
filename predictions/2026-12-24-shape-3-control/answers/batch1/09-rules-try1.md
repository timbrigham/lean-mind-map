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
- Trigger: "C1ᶜ ⊆ C2 C3 C1" (not equal to 0 implies apart from 0, where apartness is a search "∃ (x3 : ℕ)" in C43)
- R4 answers: 1: no
- Prediction: MP
- Recognised: yes

**Item 4**
- Rule: R3
- Trigger: "¬x1 < x2 ∨ ¬x2 < x1" (`<` is a search "∃ (x5 : ℕ)" in C52)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 5**
- Rule: R3
- Trigger: "¬x1 ≈ 0 → … C9 (C10 C3 …) x3" (C9 asks for "x4 ∈ x3 ∨ (x4, x5) ∈ x2", so not equal to 0 must give apart from 0)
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
- Trigger: "C8 (C16 C3 0)" (C8 is "x3 ∈ x2 ∨ x3 ∈ x2ᶜ", so it decides whether x is apart from 0)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 9**
- Rule: R3
- Trigger: "¬x1 < 0 ∨ ¬0 < x1"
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
- Trigger: "x1.IsIrrefl → C18 C3 x1" (related points are only known to be unequal, and must be shown apart)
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
- Trigger: "∀ (x4 x5 : x1), x2 x4 x5 ↔ (x4, x5) ∉ x3" (an arbitrary equivalence relation must equal a negation, which gives double negation elimination for every proposition)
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
- Trigger: "∀ (x9 x10 : x1), x3 x9 x10 ↔ (x9, x10) ∉ x8" (an arbitrary equivalence relation must equal a negation)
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
- Trigger: "C2 C3 C1 = C1ᶜ" (the inclusion from right to left takes not equal to 0 to apart from 0)
- R4 answers: 1: no
- Prediction: MP
- Recognised: yes

**Item 18**
- Rule: R3
- Trigger: "C9 C3 C1" (C9 is "x4 ∈ x3 ∨ (x4, x5) ∈ x2", so each x is equal to 0 or apart from 0)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 19**
- Rule: R3
- Trigger: "x1 ≈ 0 ∨ (x1, 0) ∈ C3"
- R4 answers: 1: no
- Prediction: LPO
- Recognised: yes

**Item 20**
- Rule: R3
- Trigger: "C21 C3 (C16 C3 0)" (C21 is "x4 ∈ x3 ∨ x4 ∈ C2 x2 x3", so each x is apart from 0 or apart from everything that is apart from 0)
- R4 answers: 1: no
- Prediction: LPO
- Recognised: no

**Item 21**
- Rule: R3
- Trigger: "C22 x3 → C23 (C24 x1) C3 x3" (a function that respects equality must reflect apartness)
- R4 answers: 1: no (the function x3 is given, not asserted to exist)
- Prediction: MP
- Recognised: yes

**Item 22**
- Rule: R3
- Trigger: "¬x1 ≤ x2 → x2 < x1" (`≤` is "¬x2 < x1" in C42, so this is double negation elimination for a search)
- R4 answers: 1: no
- Prediction: MP
- Recognised: yes

**Item 23**
- Rule: R1
- Trigger: "∀ (x4 x5 : x1), x2 x4 x5 ↔ (x4, x5) ∉ x3" (an arbitrary equivalence relation must equal a negation)
- R4 answers: 1: no (the relation asserted is not one with exactly one value at each point)
- Prediction: LEM
- Recognised: no

**Item 24**
- Rule: R1
- Trigger: "∀ (x1 : Prop), ¬¬x1 → x1"
- R4 answers: 1: no
- Prediction: LEM
- Recognised: yes
