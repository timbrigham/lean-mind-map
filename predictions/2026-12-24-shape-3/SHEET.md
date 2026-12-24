# Masked sheet

Each item is one closed statement. `C1`, `C2` and so on are constants whose definitions follow the items. `‹proof›` stands for a proof that is left out. "Used but not printed" lists constants, such as instances, that Lean's printer does not show.

## Item 1

```
∀ (x1 : ℕ → Fin 2), (¬∀ (x4 : ℕ), x1 x4 = 0) → ∃ (x5 : ℕ), x1 x5 = 1
```

## Item 2

```
∀ (x1 : ℕ → Fin 2), (∀ (x3 : ℕ), x1 x3 = 0) ∨ ∃ (x4 : ℕ), x1 x4 = 1
```

## Item 3

```
C1ᶜ ⊆ C2 C3 C1
```
Used but not printed: C4

## Item 4

```
∀ (x1 x2 : C5), ¬x1 < x2 ∨ ¬x2 < x1
```
Used but not printed: C6

## Item 5

```
∀ (x1 : C4),
  ¬x1 ≈ 0 →
    ∀ (x3 : Set { x4 : C4 // x4 ≈ 0 ∨ x4 ≈ x1 }),
      C7 x3 → C8 x3 → C9 (C10 C3 fun (x11 : C4) => x11 ≈ 0 ∨ x11 ≈ x1) x3
```
Used but not printed: C11, C12, C13

## Item 6

```
∀ (x1 : C5), x1 ≠ 0 → C14 x1 0
```
Used but not printed: C15

## Item 7

```
∀ (x1 : ℕ → ℕ),
  (∀ (x4 : ℕ), x1 x4 = 0 ∨ x1 x4 = 1) → (¬∀ (x6 : ℕ), x1 x6 = 0) → ∃ (x7 : ℕ), x1 x7 = 1
```

## Item 8

```
C8 (C16 C3 0)
```
Used but not printed: C4, C12

## Item 9

```
∀ (x1 : C5), ¬x1 < 0 ∨ ¬0 < x1
```
Used but not printed: C6, C15

## Item 10

```
∀ (x1 x2 : C5), x1 = x2 ∨ C14 x1 x2
```

## Item 11

```
∀ (x1 : SetRel C4 C4), C17 x1 → x1.IsIrrefl → C18 C3 x1
```
Used but not printed: C11

## Item 12

```
∀ (x1 : ℕ → ℕ),
  (∀ (x4 : ℕ), x1 x4 = 0 ∨ x1 x4 = 1) → (∀ (x5 : ℕ), x1 x5 = 0) ∨ ∃ (x6 : ℕ), x1 x6 = 1
```

## Item 13

```
∀ {x1 : Type} (x2 : Setoid x1),
  ∃ (x3 : SetRel x1 x1), C19 x3 ∧ ∀ (x4 x5 : x1), x2 x4 x5 ↔ (x4, x5) ∉ x3
```
Used but not printed: C20

## Item 14

```
∀ (x1 : C4), ¬x1 ≈ 0 → (x1, 0) ∈ C3
```
Used but not printed: C11, C12

## Item 15

```
∀ {x1 : Type} [x2 : Setoid x1] (x3 : Setoid x1),
  (∀ ⦃x5 x6 : x1⦄, x2 x5 x6 → x3 x5 x6) →
    ∃ (x8 : SetRel x1 x1), C19 x8 ∧ ∀ (x9 x10 : x1), x3 x9 x10 ↔ (x9, x10) ∉ x8
```

## Item 16

```
∀ (x1 : C5), x1 = 0 ∨ C14 x1 0
```
Used but not printed: C15

## Item 17

```
C2 C3 C1 = C1ᶜ
```
Used but not printed: C4

## Item 18

```
C9 C3 C1
```
Used but not printed: C4

## Item 19

```
∀ (x1 : C4), x1 ≈ 0 ∨ (x1, 0) ∈ C3
```
Used but not printed: C11, C12

## Item 20

```
C21 C3 (C16 C3 0)
```
Used but not printed: C4, C12

## Item 21

```
∀ (x1 : C4 → Type) (x3 : (x5 : C4) × x1 x5 → C4), C22 x3 → C23 (C24 x1) C3 x3
```
Used but not printed: C25, C11

## Item 22

```
∀ (x1 x2 : C4), ¬x1 ≤ x2 → x2 < x1
```
Used but not printed: C26, C27

## Item 23

```
∀ {x1 : Type} (x2 : Setoid x1),
  ∃ (x3 : SetRel x1 x1), C19 x3 ∧ ∀ (x4 x5 : x1), x2 x4 x5 ↔ (x4, x5) ∉ x3
```

## Item 24

```
∀ (x1 : Prop), ¬¬x1 → x1
```

# Definitions

**C1**, definition

```
type: Set C4
value: {x1 : C4 | x1 ≈ 0}
```
Used but not printed: C11, C12

**C2**, definition

```
type: {x1 : Type u1} → SetRel x1 x1 → Set x1 → Set x1
value: fun {x1 : Type u1} (x2 : SetRel x1 x1) (x3 : Set x1) => {x4 : x1 | C28 x2 x4 x3}
```

**C3**, definition

```
type: SetRel C4 C4
value: {x1 : C4 × C4 | C29 x1.1 x1.2}
```

**C4**, structure

```
type: Type
constructor: (x1 : ℕ → C30) → (∀ ⦃x4 x5 : ℕ⦄, x4 ≤ x5 → C31 (x1 x4 - x1 x5) ≤ C32 x4) → C4
```
Used but not printed: C33, C34

**C5**, definition

```
type: Type
value: Quotient C35
```
Used but not printed: C36

**C6**, definition

```
type: LT C5
value: { lt := C37 }
```

**C7**, definition

```
type: {x1 : Type u1} → [x2 : Setoid x1] → Set x1 → Prop
value: fun {x1 : Type u1} [Setoid x1] (x3 : Set x1) => ∀ ⦃x4 x5 : x1⦄, x4 ≈ x5 → x4 ∈ x3 → x5 ∈ x3
```

**C8**, definition

```
type: {x1 : Type u1} → Set x1 → Prop
value: fun {x1 : Type u1} (x2 : Set x1) => ∀ (x3 : x1), x3 ∈ x2 ∨ x3 ∈ x2ᶜ
```

**C9**, definition

```
type: {x1 : Type u1} → SetRel x1 x1 → Set x1 → Prop
value: fun {x1 : Type u1} (x2 : SetRel x1 x1) (x3 : Set x1) =>
  ∀ (x4 x5 : x1), x5 ∈ x3 → x4 ∈ x3 ∨ (x4, x5) ∈ x2
```

**C10**, definition

```
type: {x1 : Type u1} → SetRel x1 x1 → (x3 : x1 → Prop) → SetRel { x5 : x1 // x3 x5 } { x6 : x1 // x3 x6 }
value: fun {x1 : Type u1} (x2 : SetRel x1 x1) (x3 : x1 → Prop) =>
  {x7 : { x8 : x1 // x3 x8 } × { x9 : x1 // x3 x9 } | (↑x7.1, ↑x7.2) ∈ x2}
```

**C11**, definition

```
type: Setoid C4
value: { r := C38, iseqv := ‹proof› }
```

**C12**, definition

```
type: Zero C4
value: { zero := C39 0 }
```
Used but not printed: C30, C40

**C13**, definition

```
type: {x1 : Type u1} → [x2 : Setoid x1] → (x3 : x1 → Prop) → Setoid { x5 : x1 // x3 x5 }
value: fun {x1 : Type u1} [x2 : Setoid x1] (x3 : x1 → Prop) =>
  { r := fun (x6 x8 : { x9 : x1 // x3 x9 }) => x2 ↑x6 ↑x8, iseqv := ‹proof› }
```

**C14**, definition

```
type: C5 → C5 → Prop
value: fun (x1 x2 : C5) => x1 < x2 ∨ x2 < x1
```
Used but not printed: C6

**C15**, definition

```
type: Zero C5
value: { zero := C41 }
```

**C16**, definition

```
type: {x1 : Type u1} → SetRel x1 x1 → x1 → Set x1
value: fun {x1 : Type u1} (x2 : SetRel x1 x1) (x3 : x1) => C2 x2 {x3}
```

**C17**, definition

```
type: {x1 : Type u1} → [x2 : Setoid x1] → SetRel x1 x1 → Prop
value: fun {x1 : Type u1} [Setoid x1] (x3 : SetRel x1 x1) =>
  ∀ ⦃x4 x5 x6 x7 : x1⦄, x4 ≈ x5 → x6 ≈ x7 → (x4, x6) ∈ x3 → (x5, x7) ∈ x3
```

**C18**, definition

```
type: {x1 : Type u1} → SetRel x1 x1 → SetRel x1 x1 → Prop
value: fun {x1 : Type u1} (x2 x3 : SetRel x1 x1) => x3 ⊆ x2
```

**C19**, structure

```
type: {x1 : Type u1} → [x2 : Setoid x1] → SetRel x1 x1 → Prop
constructor: ∀ {x1 : Type u1} [x2 : Setoid x1] {x3 : SetRel x1 x1},
  (∀ (x5 : x1), (x5, x5) ∉ x3) →
    (∀ ⦃x7 x8 : x1⦄, (x7, x8) ∈ x3 → (x8, x7) ∈ x3) →
      (∀ ⦃x11 x12 x13 : x1⦄, (x11, x13) ∈ x3 → (x11, x12) ∈ x3 ∨ (x12, x13) ∈ x3) →
        (∀ ⦃x16 x17 x18 : x1⦄, (x16, x17) ∈ x3 → x17 ≈ x18 → (x16, x18) ∈ x3) → C19 x3
```

**C20**, definition

```
type: (x1 : Type u1) → Setoid x1
value: fun (x1 : Type u1) => ⊥
```

**C21**, definition

```
type: {x1 : Type u1} → SetRel x1 x1 → Set x1 → Prop
value: fun {x1 : Type u1} (x2 : SetRel x1 x1) (x3 : Set x1) => ∀ (x4 : x1), x4 ∈ x3 ∨ x4 ∈ C2 x2 x3
```

**C22**, definition

```
type: {x1 : Type u1} → {x2 : Type u2} → [x3 : Setoid x1] → [x4 : Setoid x2] → (x1 → x2) → Prop
value: fun {x1 : Type u1} {x2 : Type u2} [Setoid x1] [Setoid x2] (x5 : x1 → x2) =>
  ∀ ⦃x7 x8 : x1⦄, x7 ≈ x8 → x5 x7 ≈ x5 x8
```

**C23**, definition

```
type: {x1 : Type u1} →
  {x2 : Type u2} →
    [x3 : Setoid x1] → [x4 : Setoid x2] → SetRel x1 x1 → SetRel x2 x2 → (x1 → x2) → Prop
value: fun {x1 : Type u1} {x2 : Type u2} [Setoid x1] [Setoid x2] (x5 : SetRel x1 x1) (x6 : SetRel x2 x2)
    (x7 : x1 → x2) =>
  C22 x7 ∧ ∀ ⦃x9 x10 : x1⦄, (x7 x9, x7 x10) ∈ x6 → (x9, x10) ∈ x5
```

**C24**, definition

```
type: (x1 : C4 → Type) → SetRel ((x3 : C4) × x1 x3) ((x4 : C4) × x1 x4)
value: fun (x1 : C4 → Type) =>
  {x5 : ((x6 : C4) × x1 x6) × (x7 : C4) × x1 x7 | (x5.1.fst, x5.2.fst) ∈ C3}
```

**C25**, definition

```
type: (x1 : C4 → Type) → Setoid ((x3 : C4) × x1 x3)
value: fun (x1 : C4 → Type) =>
  { r := fun (x4 x6 : (x7 : C4) × x1 x7) => x4.fst ≈ x6.fst,
    iseqv := ‹proof› }
```
Used but not printed: C11

**C26**, definition

```
type: LE C4
value: { le := C42 }
```

**C27**, definition

```
type: LT C4
value: { lt := C43 }
```

**C28**, definition

```
type: {x1 : Type u1} → SetRel x1 x1 → x1 → Set x1 → Prop
value: fun {x1 : Type u1} (x2 : SetRel x1 x1) (x3 : x1) (x4 : Set x1) => ∀ x5 ∈ x4, (x3, x5) ∈ x2
```

**C29**, definition

```
type: C4 → C4 → Prop
value: fun (x1 x2 : C4) => x1 < x2 ∨ x2 < x1
```
Used but not printed: C27

**C30**, structure

```
type: Type
constructor: ℤ → ℕ → C30
```

**C31**, definition

```
type: C30 → C30
value: fun (x1 : C30) => C44 (↑(C45 x1).natAbs) (C46 x1)
```

**C32**, definition

```
type: ℕ → C30
value: fun (x1 : ℕ) => C44 1 (2 ^ x1 - 1)
```

**C33**, definition

```
type: LE C30
value: { le := C47 }
```

**C34**, definition

```
type: Sub C30
value: { sub := C48 }
```

**C35**, definition

```
type: Setoid C36
value: { r := fun (x1 x2 : C36) => C49 (C50 x1) (C50 x2),
  iseqv := ‹proof› }
```

**C36**, definition

```
type: Type
value: { x2 : ℕ → ℚ // C51 x2 }
```

**C37**, definition

```
type: C5 → C5 → Prop
value: fun (x1 x2 : C5) =>
  Quotient.lift₂ (fun (x3 x4 : C36) => C52 (C50 x3) (C50 x4))
    ‹proof› x1 x2
```
Used but not printed: C35

**C38**, definition

```
type: C4 → C4 → Prop
value: fun (x1 x2 : C4) => ∀ (x3 : ℕ), C31 (C53 x1 x3 - C53 x2 x3) ≤ C54 x3
```
Used but not printed: C30, C33, C34

**C39**, definition

```
type: C30 → C4
value: fun (x1 : C30) => C55 (fun (x2 : ℕ) => x1) ‹proof›
```

**C40**, definition

```
type: Zero C30
value: { zero := C44 0 0 }
```

**C41**, definition

```
type: C5
value: C56 (C57 0)
```

**C42**, definition

```
type: C4 → C4 → Prop
value: fun (x1 x2 : C4) => ¬x2 < x1
```
Used but not printed: C27

**C43**, definition

```
type: C4 → C4 → Prop
value: fun (x1 x2 : C4) => ∃ (x3 : ℕ), C54 x3 < C53 x2 x3 - C53 x1 x3
```
Used but not printed: C30, C58, C34

**C44**, constructor number 1

```
type: ℤ → ℕ → C30
of: C30
```

**C45**, field number 1

```
type: C30 → ℤ
```

**C46**, field number 2

```
type: C30 → ℕ
```

**C47**, definition

```
type: C30 → C30 → Prop
value: fun (x1 x2 : C30) => C45 x1 * C59 x2 ≤ C45 x2 * C59 x1
```

**C48**, definition

```
type: C30 → C30 → C30
value: fun (x1 x2 : C30) => C60 x1 (C61 x2)
```

**C49**, definition

```
type: (ℕ → ℚ) → (ℕ → ℚ) → Prop
value: fun (x1 x3 : ℕ → ℚ) =>
  ∀ (x5 : ℕ), (C62 (x1 x5) (x3 x5)).natAbs * (x5 + 1) ≤ 2 * ((x1 x5).den * (x3 x5).den)
```

**C50**, definition

```
type: C36 → ℕ → ℚ
value: fun (x1 : C36) => ↑x1
```
Used but not printed: C51

**C51**, definition

```
type: (ℕ → ℚ) → Prop
value: fun (x1 : ℕ → ℚ) =>
  ∀ (x3 x4 : ℕ),
    (C62 (x1 x3) (x1 x4)).natAbs * ((x3 + 1) * (x4 + 1)) ≤
      (x3 + x4 + 2) * ((x1 x3).den * (x1 x4).den)
```

**C52**, definition

```
type: (ℕ → ℚ) → (ℕ → ℚ) → Prop
value: fun (x1 x3 : ℕ → ℚ) =>
  ∃ (x5 : ℕ), 2 * ↑(x1 x5).den * ↑(x3 x5).den < C62 (x3 x5) (x1 x5) * ↑(x5 + 1)
```

**C53**, field number 1

```
type: C4 → ℕ → C30
```

**C54**, definition

```
type: ℕ → C30
value: fun (x1 : ℕ) => C44 2 (2 ^ x1 - 1)
```

**C55**, constructor number 1

```
type: (x1 : ℕ → C30) → (∀ ⦃x4 x5 : ℕ⦄, x4 ≤ x5 → C31 (x1 x4 - x1 x5) ≤ C32 x4) → C4
of: C4
```
Used but not printed: C33, C34

**C56**, definition

```
type: C36 → C5
value: fun (x1 : C36) => ⟦x1⟧
```
Used but not printed: C35

**C57**, definition

```
type: ℚ → C36
value: fun (x1 : ℚ) => C63 (fun (x2 : ℕ) => x1) ‹proof›
```

**C58**, definition

```
type: LT C30
value: { lt := C64 }
```

**C59**, definition

```
type: C30 → ℤ
value: fun (x1 : C30) => ↑(C46 x1) + 1
```

**C60**, definition

```
type: C30 → C30 → C30
value: fun (x1 x2 : C30) =>
  C44 (C45 x1 * C59 x2 + C45 x2 * C59 x1) (C46 x1 * C46 x2 + C46 x1 + C46 x2)
```

**C61**, definition

```
type: C30 → C30
value: fun (x1 : C30) => C44 (-C45 x1) (C46 x1)
```

**C62**, definition

```
type: ℚ → ℚ → ℤ
value: fun (x1 x2 : ℚ) => x1.num * ↑x2.den - x2.num * ↑x1.den
```

**C63**, definition

```
type: (x1 : ℕ → ℚ) → C51 x1 → C36
value: fun (x1 : ℕ → ℚ) (x3 : C51 x1) => ⟨x1, x3⟩
```

**C64**, definition

```
type: C30 → C30 → Prop
value: fun (x1 x2 : C30) => C45 x1 * C59 x2 < C45 x2 * C59 x1
```
