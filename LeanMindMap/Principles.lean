/-!
# Standard constructive principles

Each principle is a closed proposition (`Prop`). Binary sequences are `Nat → Bool`, with `true`
playing the role of `1` and `false` the role of `0`.

The forms of LEM, WLEM, LPO, WLPO, LLPO, Markov's principle, countable choice and dependent
choice follow H. Diener, *Constructive Reverse Mathematics*, arXiv:1804.05495 (v3), sections 0.4,
1.1 to 1.4 and 2.1. The decidable fan theorem and decidable bar induction are stated here in our
own words, in their usual textbook shape; no source form is claimed for them.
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

/-- **The decidable fan theorem (FAN for decidable bars).** Stated in our own words: if a
decidable predicate `B` on finite binary words is a bar (every infinite binary sequence has an
initial segment in `B`), then it is a uniform bar (one length bound `N` serves every sequence). -/
def FanD : Prop :=
  ∀ B : List Bool → Bool, (∀ a : Nat → Bool, ∃ n, B (initSeg a n) = true) →
    ∃ N, ∀ a : Nat → Bool, ∃ n, n ≤ N ∧ B (initSeg a n) = true

/-- **Decidable bar induction (BI for decidable bars) on Baire space.** Stated in our own words:
if a decidable predicate `B` on finite words of naturals is a bar, every word in `B` has property
`Q`, and `Q` is inductive (a word has `Q` whenever all its one-step extensions do), then the empty
word has `Q`. -/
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

end LeanMindMap
