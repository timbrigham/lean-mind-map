/-!
# Standard constructive principles

Each principle is a closed proposition (`Prop`). Binary sequences are `Nat → Bool`, with `true`
playing the role of `1` and `false` the role of `0`.

The forms of LEM, WLEM, LPO, WLPO, LLPO, Markov's principle, countable choice and dependent
choice follow H. Diener, *Constructive Reverse Mathematics*, arXiv:1804.05495 (v3), sections 0.4,
1.1 to 1.4 and 2.1. The two fan theorems follow Diener's introduction to chapter 3 (page 51), with bars, c-bars
and uniform bars as defined on page 50; decidable bar induction follows T. Kawai,
arXiv:1808.04082, section 5.1 (page 12). Decidability of a bar is encoded as a `Bool`-valued
predicate (see `FanD`).
-/

namespace LeanMindMap

/-- **The law of excluded middle (LEM).** Every proposition holds or fails.
Diener, arXiv:1804.05495, section 1.1. -/
def LEM : Prop := ∀ p : Prop, p ∨ ¬p

/-- **The weak law of excluded middle (WLEM)**, also called De Morgan's law or the law of excluded
middle for negated propositions. Every proposition is refutable or not refutable.
Diener, arXiv:1804.05495, section 1.1. -/
def WLEM : Prop := ∀ p : Prop, ¬p ∨ ¬¬p

/-- **The limited principle of omniscience (LPO).** A binary sequence has a `true` term or is
`false` everywhere. Diener, arXiv:1804.05495, section 1.2. -/
def LPO : Prop := ∀ a : Nat → Bool, (∃ n, a n = true) ∨ ∀ n, a n = false

/-- **The weak limited principle of omniscience (WLPO).** A binary sequence is `false` everywhere
or is not. Diener, arXiv:1804.05495, section 1.3. -/
def WLPO : Prop := ∀ a : Nat → Bool, (∀ n, a n = false) ∨ ¬ ∀ n, a n = false

/-- **The lesser limited principle of omniscience (LLPO).** A binary sequence with at most one
`true` term is `false` at every even index or at every odd index.
Diener, arXiv:1804.05495, section 1.4. -/
def LLPO : Prop :=
  ∀ a : Nat → Bool, (∀ m n, a m = true → a n = true → m = n) →
    (∀ n, a (2 * n) = false) ∨ (∀ n, a (2 * n + 1) = false)

/-- **Markov's principle (MP)**, in its form for binary sequences: if it is impossible that no term
is `true`, some term is `true`. Diener, arXiv:1804.05495, section 2.1, Proposition 2.1.1 (the
binary-sequence form of the principle). -/
def MP : Prop := ∀ a : Nat → Bool, ¬¬(∃ n, a n = true) → ∃ n, a n = true

/-- The list of the first `n` terms of a sequence, `[a 0, …, a (n - 1)]`. -/
def initSeg {β : Type} (a : Nat → β) (n : Nat) : List β := (List.range n).map a

/-- **The decidable fan theorem (FAN_Δ).** Every decidable bar is uniform: if a decidable
predicate `B` on finite binary words is a bar (every infinite binary sequence has an initial
segment in `B`), then it is a uniform bar (one length bound `N` serves every sequence).
Diener, arXiv:1804.05495, introduction to chapter 3, page 51 ("FAN_Δ: every decidable bar is
uniform"), with bar and uniform bar defined on page 50.

Decidability is encoded as a `Bool`-valued predicate. That is equivalent to the reading
"`x ∈ B ∨ x ∉ B` for every `x`" given unique choice: the principle with Diener's reading implies
this one using only `propext` (take `B` to be the words where the predicate is `true`), and the
converse must turn each `x ∈ B ∨ x ∉ B` into a `Bool`, which is unique choice. -/
def FanD : Prop :=
  ∀ B : List Bool → Bool, (∀ a : Nat → Bool, ∃ n, B (initSeg a n) = true) →
    ∃ N, ∀ a : Nat → Bool, ∃ n, n ≤ N ∧ B (initSeg a n) = true

/-- **The fan theorem for c-bars (FAN_c).** Every c-bar is uniform. A bar `C` is a c-bar if there
is a decidable set `D` of words with `u ∈ C ↔ ∀ w, u ++ w ∈ D` (Diener, arXiv:1804.05495,
introduction to chapter 3, page 51: "FAN_c: every c-bar is uniform", with c-bars defined on page
50; c-bars were introduced by J. Berger, "The
logical strength of the uniform continuity theorem", CiE 2006, LNCS 3988, pp. 35–39). Here `D`
is the `Bool`-valued `C`, and membership of `u` in the c-bar is `∀ w, C (u ++ w) = true`.
Decidability is encoded as for `FanD`. -/
def FanC : Prop :=
  ∀ C : List Bool → Bool, (∀ a : Nat → Bool, ∃ n, ∀ w : List Bool, C (initSeg a n ++ w) = true) →
    ∃ N, ∀ a : Nat → Bool, ∃ n, n ≤ N ∧ ∀ w : List Bool, C (initSeg a n ++ w) = true

/-- **Decidable bar induction (BI_D) on Baire space.** If a decidable predicate `B` on finite
words of naturals is a bar, every word in `B` has property `Q`, and `Q` is inductive (a word has
`Q` whenever all its one-step extensions do), then the empty word has `Q`. T. Kawai,
arXiv:1808.04082, section 5.1, page 12 (BI_D for a detachable bar, with no monotonicity
hypothesis), definitions on page 4. Diener mentions bar induction only in passing
(arXiv:1804.05495, section 8.2, page 116). Decidability is a `Bool`-valued predicate, as in
`FanD`. -/
def BarInductionD : Prop :=
  ∀ (B : List Nat → Bool) (Q : List Nat → Prop),
    (∀ a : Nat → Nat, ∃ n, B (initSeg a n) = true) →
    (∀ u, B u = true → Q u) →
    (∀ u, (∀ k, Q (u ++ [k])) → Q u) →
    Q []

/-- **Countable choice (ACC), for sets `B` in the first universe.** If every `n` has some `b` with
`S n b`, there is a function choosing one. Diener, arXiv:1804.05495, section 0.4 (ACC). -/
def CountableChoice : Prop :=
  ∀ (B : Type) (S : Nat → B → Prop), (∀ n, ∃ b, S n b) → ∃ f : Nat → B, ∀ n, S n (f n)

/-- **Dependent choice (ADC), for sets `A` in the first universe.** If every element has an
`S`-successor, every starting point begins an infinite `S`-chain.
Diener, arXiv:1804.05495, section 0.4 (ADC). -/
def DependentChoice : Prop :=
  ∀ (A : Type) (S : A → A → Prop), (∀ x, ∃ y, S x y) →
    ∀ a : A, ∃ s : Nat → A, s 0 = a ∧ ∀ n, S (s n) (s (n + 1))

/-- **Disjunctive Markov's principle (MP∨)**, in the first of the binary-sequence forms that
Diener, arXiv:1804.05495, section 2.3, Proposition 2.3.1 (page 45), lists as equivalent to it: a
binary sequence with at most one `true` term that is not `false` everywhere is `false` at every
even index or at every odd index. -/
def MPOr : Prop :=
  ∀ a : Nat → Bool, (∀ m n, a m = true → a n = true → m = n) → ¬ (∀ n, a n = false) →
    (∀ n, a (2 * n) = false) ∨ (∀ n, a (2 * n + 1) = false)

/-- **Unique choice (AC!), for types in the first universe.** A total functional relation contains
a function. This is functional relation reification, `FunctionalRelReification` in the Rocq
standard library's `Logic/ChoiceFacts.v`, whose comment calls it the axiom of unique choice. -/
def UniqueChoice : Prop :=
  ∀ (A B : Type) (R : A → B → Prop), (∀ a, ∃ b, R a b ∧ ∀ b', R a b' → b' = b) →
    ∃ f : A → B, ∀ a, R a (f a)

/-- **Unique choice into `Bool`.** `UniqueChoice` with the codomain fixed to `Bool`.
`uniqueChoiceBool_iff_nonempty` (in `LeanMindMap/Arrows.lean`) shows it equivalent to the
truncated form `Nonempty (∀ P : Bool → Prop, (∃! b, P b) → {b // P b})`. -/
def UniqueChoiceBool : Prop :=
  ∀ (A : Type) (R : A → Bool → Prop), (∀ a, ∃ b, R a b ∧ ∀ b', R a b' → b' = b) →
    ∃ f : A → Bool, ∀ a, R a (f a)

/-- **Choice on `Bool` (AC_Bool).** A choice function for the inhabited subsets of `Bool`. With
`funext` and `propext` it gives LEM (`lem_of_choiceBool`, Diaconescu's argument as in the proof of
`Classical.em` in Lean core's `Init/Classical.lean`, with `Bool` for the two-element type). -/
def ChoiceBool : Prop :=
  ∃ ch : (Bool → Prop) → Bool, ∀ S : Bool → Prop, (∃ b, S b) → S (ch S)

end LeanMindMap
