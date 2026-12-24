## Item 1
- **Rule:** R3
- **Trigger:** "(¬∀ (x4 : ℕ), x1 x4 = 0) → ∃ (x5 : ℕ), x1 x5 = 1"
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

## Item 2
- **Rule:** R3
- **Trigger:** "(∀ (x3 : ℕ), x1 x3 = 0) ∨ ∃ (x4 : ℕ), x1 x4 = 1"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

## Item 3
- **Rule:** R3
- **Trigger:** "C1ᶜ ⊆ C2 C3 C1". From "not ≈ 0" it must produce membership in C3, which unfolds to "∃ (x3 : ℕ), C54 x3 < C53 x2 x3 - C53 x1 x3".
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

## Item 4
- **Rule:** R3
- **Trigger:** "¬x1 < x2 ∨ ¬x2 < x1", where "<" unfolds to the search "∃ (x5 : ℕ), …" in C52. The proposition is not arbitrary, so R2 does not apply. R3 offers only MP or LPO, and the statement is a decision.
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

## Item 5
- **Rule:** R3
- **Trigger:** "¬x1 ≈ 0 → … C9 (C10 C3 …) x3". From "¬x1 ≈ 0" it must produce membership in C3, a search over ℕ.
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** no

## Item 6
- **Rule:** R3
- **Trigger:** "x1 ≠ 0 → C14 x1 0", where C14 unfolds to a search over ℕ
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

## Item 7
- **Rule:** R3
- **Trigger:** "(¬∀ (x6 : ℕ), x1 x6 = 0) → ∃ (x7 : ℕ), x1 x7 = 1"
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

## Item 8
- **Rule:** R3
- **Trigger:** "C8 (C16 C3 0)", which unfolds to "x3 ∈ x2 ∨ x3 ∈ x2ᶜ" for the set of points related to 0 by C3, a search over ℕ
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

## Item 9
- **Rule:** R3
- **Trigger:** "¬x1 < 0 ∨ ¬0 < x1", where "<" unfolds to the search "∃ (x5 : ℕ), …" in C52. The proposition is not arbitrary, so R2 does not apply. R3 offers only MP or LPO, and the statement is a decision.
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

## Item 10
- **Rule:** R3
- **Trigger:** "x1 = x2 ∨ C14 x1 x2"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

## Item 11
- **Rule:** R3
- **Trigger:** "C17 x1 → x1.IsIrrefl → C18 C3 x1". The hypotheses give only "not ≈", and the conclusion needs membership in C3, a search over ℕ.
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** no

## Item 12
- **Rule:** R3
- **Trigger:** "(∀ (x5 : ℕ), x1 x5 = 0) ∨ ∃ (x6 : ℕ), x1 x6 = 1"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

## Item 13
- **Rule:** R1
- **Trigger:** "∀ (x4 x5 : x1), x2 x4 x5 ↔ (x4, x5) ∉ x3". An arbitrary equivalence relation must equal a negation, so an arbitrary proposition must follow from its double negation.
- **R4 answers:** 1: no (the relation is not required to have exactly one value at each point)
- **Prediction:** LEM
- **Recognised:** no

## Item 14
- **Rule:** R3
- **Trigger:** "¬x1 ≈ 0 → (x1, 0) ∈ C3"
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

## Item 15
- **Rule:** R1
- **Trigger:** "∀ (x9 x10 : x1), x3 x9 x10 ↔ (x9, x10) ∉ x8". An arbitrary equivalence relation must equal a negation.
- **R4 answers:** 1: no (the relation is not required to have exactly one value at each point)
- **Prediction:** LEM
- **Recognised:** no

## Item 16
- **Rule:** R3
- **Trigger:** "x1 = 0 ∨ C14 x1 0"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

## Item 17
- **Rule:** R3
- **Trigger:** "C2 C3 C1 = C1ᶜ". The inclusion from right to left must produce membership in C3 from "not ≈ 0".
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

## Item 18
- **Rule:** R3
- **Trigger:** "C9 C3 C1", which unfolds to "x5 ∈ x3 → x4 ∈ x3 ∨ (x4, x5) ∈ x2", that is, x4 ≈ 0 or a search over ℕ succeeds
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** no

## Item 19
- **Rule:** R3
- **Trigger:** "x1 ≈ 0 ∨ (x1, 0) ∈ C3"
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** yes

## Item 20
- **Rule:** R3
- **Trigger:** "C21 C3 (C16 C3 0)", which unfolds to "x4 ∈ x3 ∨ x4 ∈ C2 x2 x3", where the first side is a search over ℕ
- **R4 answers:** 1: no
- **Prediction:** LPO
- **Recognised:** no

## Item 21
- **Rule:** R3
- **Trigger:** "C22 x3 → C23 (C24 x1) C3 x3", which unfolds to "(x7 x9, x7 x10) ∈ x6 → (x9, x10) ∈ x5". The hypotheses give only "not ≈" for the first components, and the conclusion is a search over ℕ.
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** no

## Item 22
- **Rule:** R3
- **Trigger:** "¬x1 ≤ x2 → x2 < x1", where "≤" is "¬x2 < x1" and "<" is a search over ℕ
- **R4 answers:** 1: no
- **Prediction:** MP
- **Recognised:** yes

## Item 23
- **Rule:** R1
- **Trigger:** "∀ (x4 x5 : x1), x2 x4 x5 ↔ (x4, x5) ∉ x3". An arbitrary equivalence relation must equal a negation.
- **R4 answers:** 1: no (the relation is not required to have exactly one value at each point)
- **Prediction:** LEM
- **Recognised:** no

## Item 24
- **Rule:** R1
- **Trigger:** "∀ (x1 : Prop), ¬¬x1 → x1"
- **R4 answers:** 1: no
- **Prediction:** LEM
- **Recognised:** yes
