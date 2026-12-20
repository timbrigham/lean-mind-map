import LeanMindMap.Principles

/-!
# Example: four omniscience principles as statements about constructive reals

A worked example, not part of the core: `LeanMindMap` does not import it, and the default search
scope leaves it out, so it adds no edges to anyone's search unless imported and named in `in`. It
shows the tool
pricing statements that do not look like the principles: trichotomy, decidable equality, the
sign split and Markov's apartness property of the reals come out exactly LPO, WLPO, LLPO and MP.
The tests in `LeanMindMapTest/Examples.lean` check those prices and the axioms.

On this toolchain Lean core's `Rat.add` and `Rat.mul` depend on `Classical.choice`, so this file uses
no rationals at all. A real number is a regular (fast Cauchy) sequence of DYADIC approximations,
`f n / 2 ^ n`, with the integer numerators `f n : Int` stored; the arithmetic is `Int` arithmetic, by core's order lemmas. It imports only
`LeanMindMap.Principles`, and every declaration stays within `propext` and `Quot.sound`.

The construction follows Bishop's regular sequences (E. Bishop and D. Bridges, *Constructive
Analysis*, 1985), with equality, order and apartness defined on representatives and the modulus
`2 ^ (-n)` in place of Bishop's `1 / n`. Reals are NOT quotiented: `≈` is Bishop's equality on
representatives.

* `Regular f`: `|f m / 2^m - f k / 2^k| ≤ 2^(-m) + 2^(-k)`, stated for `k = m + d` and multiplied
  by `2 ^ (m + d)`.
* `x ≤ y`: `f n ≤ g n + 2` for every `n`.
* `x < y`: `f n + 2 < g n` for some `n`.
* `x ≈ y`: `x ≤ y ∧ y ≤ x`, that is `|f n - g n| ≤ 2` for every `n`.
* `x.apart y`: `x < y ∨ y < x`.

The encodings of a binary sequence `a`: `xa a` is `2 ^ (-k)` for the first `k` with `a k = true`,
and `0` if there is none; `ya a` is the same with sign `(-1) ^ k`, the encoding used for LLPO.
Only what the four targets need is here, together with the four converses.
-/

namespace LeanMindMap.Examples

/-- Regularity with dyadic modulus: `|f m / 2^m - f (m+d) / 2^(m+d)| ≤ 2^(-m) + 2^(-(m+d))`,
multiplied through by `2 ^ (m + d)`. -/
def Regular (f : Nat → Int) : Prop :=
  ∀ m d : Nat, f m * 2 ^ d - f (m + d) ≤ 2 ^ d + 1 ∧ f (m + d) - f m * 2 ^ d ≤ 2 ^ d + 1

/-- A real number: a regular sequence of dyadic numerators (`seq n` stands for `seq n / 2 ^ n`). -/
structure CReal where
  seq : Nat → Int
  reg : Regular seq

namespace CReal

/-- Bishop's order: `x ≤ y` when `x_n ≤ y_n + 2 · 2^(-n)` for every `n`. -/
protected def le (x y : CReal) : Prop := ∀ n, x.seq n ≤ y.seq n + 2

/-- Bishop's strict order: `x < y` when `y_n - x_n > 2 · 2^(-n)` for some `n`. -/
protected def lt (x y : CReal) : Prop := ∃ n, x.seq n + 2 < y.seq n

instance : LE CReal := ⟨CReal.le⟩
instance : LT CReal := ⟨CReal.lt⟩

/-- Bishop's equality of reals: `|x_n - y_n| ≤ 2 · 2^(-n)` for every `n`. -/
protected def equal (x y : CReal) : Prop := x ≤ y ∧ y ≤ x

instance : HasEquiv CReal := ⟨CReal.equal⟩

/-- Bishop's apartness: `x < y` or `y < x`. -/
def apart (x y : CReal) : Prop := x < y ∨ y < x

theorem two_pow_pos (d : Nat) : (0 : Int) < 2 ^ d := Int.pow_pos (by decide)

/-! ### Arithmetic, without `omega`

On Lean v4.37.0 every `omega` proof carries `Classical.choice` (its normalisation reaches
`Nat.gcd.induction`, built on `WellFounded.fix`, which v4.37 defines through `Classical.choice`).
The linear facts this file needs are therefore proved from core's order lemmas. -/

theorem le_add_nonneg {x c : Int} (h : 0 ≤ c) : x ≤ x + c := Int.le_add_of_nonneg_right h

theorem le_mul_two {p : Int} (h : 0 ≤ p) : p ≤ p * 2 := by
  have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ 2 by decide) h
  rwa [Int.mul_one] at this

theorem one_le_two_pow : ∀ d : Nat, (1 : Int) ≤ 2 ^ d
  | 0 => by rw [Int.pow_zero]; exact Int.le_refl 1
  | d + 1 => by
    rw [Int.pow_succ]
    exact Int.le_trans (one_le_two_pow d) (le_mul_two (Int.le_trans (by decide) (one_le_two_pow d)))

theorem zero_le_pow_add_one (d : Nat) : (0 : Int) ≤ 2 ^ d + 1 :=
  Int.le_trans (Int.le_of_lt (two_pow_pos d)) (le_add_nonneg (by decide))

theorem neg_le_of_neg_le {p e : Int} (h : -p ≤ e) : -e ≤ p := by
  have := Int.neg_le_neg h; rwa [Int.neg_neg] at this

theorem one_le_of_ne_zero : ∀ {e : Int}, 0 ≤ e → e ≠ 0 → 1 ≤ e
  | .ofNat 0, _, h1 => absurd rfl h1
  | .ofNat (n + 1), _, _ => Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le n))
  | .negSucc n, h0, _ => absurd h0 (Int.not_le.mpr (Int.negSucc_lt_zero n))

theorem two_lt_four_mul {e : Int} (h0 : 0 ≤ e) (h1 : e ≠ 0) : 0 + 2 < 4 * e := by
  have := Int.mul_le_mul_of_nonneg_left (one_le_of_ne_zero h0 h1) (show (0 : Int) ≤ 4 by decide)
  exact Int.lt_of_lt_of_le (by decide) this

/-- `v + 2 < 0` and `2 < v` are incompatible. -/
theorem not_low_and_high {v : Int} (h1 : 2 < v) (h2 : v + 2 < 0) : False :=
  Int.lt_irrefl 0 (Int.lt_of_le_of_lt (Int.le_trans
    (Int.le_of_lt (Int.lt_trans (by decide : (0 : Int) < 2) h1)) (le_add_nonneg (by decide))) h2)

/-- `v + 2 < 0` gives `v ≤ -3`. -/
theorem le_neg_three {v : Int} (h : v + 2 < 0) : v ≤ -3 := by
  have h1 := Int.add_le_add_right (Int.add_one_le_of_lt h) (-3)
  rwa [Int.add_assoc, Int.add_assoc, show (2 : Int) + (1 + -3) = 0 by decide, Int.add_zero,
    Int.zero_add] at h1

/-- `2 < v` gives `3 ≤ v`. -/
theorem three_le {v : Int} (h : 2 < v) : 3 ≤ v := Int.add_one_le_of_lt h

theorem add_neg_self' (a : Int) : a + -a = 0 := by rw [← Int.sub_eq_add_neg, Int.sub_self]

/-- A sum of a bound and a nonpositive multiple: `(p + 1) + c * p ≤ 1` when `c ≤ -1`, `0 ≤ p`. -/
theorem add_mul_le_one {p c : Int} (hp : 0 ≤ p) (hc : c ≤ -1) : (p + 1) + c * p ≤ 1 := by
  have h3 : c * p ≤ -1 * p := Int.mul_le_mul_of_nonneg_right hc hp
  have h4 := Int.add_le_add_left h3 (p + 1)
  have e : (p + 1) + -1 * p = 1 := by
    rw [Int.neg_one_mul, Int.add_right_comm, add_neg_self' p, Int.zero_add]
  rwa [e] at h4

/-- `z - y ≤ q` gives `-y ≤ q + -z`. -/
theorem neg_le_of_sub_le {z y q : Int} (h : z - y ≤ q) : -y ≤ q + -z := by
  have h1 := Int.add_le_add_right h (-z)
  have e : z - y + -z = -y := by
    rw [Int.sub_eq_add_neg, Int.add_right_comm, add_neg_self' z, Int.zero_add]
  rwa [e] at h1

/-- The real number `0`. -/
def zero : CReal :=
  ⟨fun _ => 0, fun _ d => by
    simp only [Int.zero_mul, Int.sub_self]
    exact ⟨zero_le_pow_add_one d, zero_le_pow_add_one d⟩⟩

instance : OfNat CReal 0 := ⟨zero⟩

theorem lt_irrefl (x : CReal) : ¬ x < x := fun ⟨n, h⟩ => by
  have h' : x.seq n + 2 < x.seq n := h
  exact Int.lt_irrefl _ (Int.lt_of_le_of_lt (le_add_nonneg (by decide)) h')

theorem le_refl (x : CReal) : x ≤ x := fun n => by
  show x.seq n ≤ x.seq n + 2
  exact le_add_nonneg (by decide)

theorem equal_refl (x : CReal) : x ≈ x := ⟨le_refl x, le_refl x⟩

theorem equal_symm {x y : CReal} (h : x ≈ y) : y ≈ x := ⟨h.2, h.1⟩

/-! ## Parity, by induction (not `omega`) -/

theorem even_mod_two : ∀ n : Nat, 2 * n % 2 = 0
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, Nat.add_mod_right]; exact even_mod_two n

theorem odd_mod_two : ∀ n : Nat, (2 * n + 1) % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_mod_right]; exact odd_mod_two n

theorem even_div_two : ∀ n : Nat, 2 * n / 2 = n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, Nat.add_div_right _ (by decide), even_div_two n]

theorem odd_div_two : ∀ n : Nat, (2 * n + 1) / 2 = n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_div_right _ (by decide), odd_div_two n]

/-! ## The encoding of a binary sequence -/

/-- The numerator at a first `true` index `k`: `-1` if `s k`, `1` otherwise; `0` where `a k` is
`false`. -/
def start (s a : Nat → Bool) (k : Nat) : Int :=
  if a k = true then (if s k = true then -1 else 1) else 0

/-- `0` before the first `true` term of `a`; from the first `true` index `k` on, `± 2 ^ (n - k)`,
the sign chosen by `s k`. As a real: `± 2 ^ (-k)`, or `0` if `a` has no `true` term. -/
noncomputable def enc (s a : Nat → Bool) : Nat → Int
  | 0 => start s a 0
  | n + 1 => if enc s a n = 0 then start s a (n + 1) else 2 * enc s a n

/-- `if` on a true condition. Stated here because core's name for it changed between toolchains
(`if_pos`, later `ite_eq_left`). -/
theorem iteL {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

/-- `if` on a false condition (`if_neg`, later `ite_eq_right`). -/
theorem iteR {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem start_bounds (s a : Nat → Bool) (k : Nat) : -1 ≤ start s a k ∧ start s a k ≤ 1 := by
  unfold start; cases a k <;> cases s k <;> decide

theorem start_of_false (s a : Nat → Bool) (k : Nat) (h : a k = false) : start s a k = 0 := by
  unfold start; rw [iteR (by rw [h]; decide)]

theorem start_ne_zero (s a : Nat → Bool) (k : Nat) (h : a k = true) : start s a k ≠ 0 := by
  unfold start; rw [iteL h]; cases s k <;> decide

theorem start_neg (s a : Nat → Bool) (k : Nat) (h : a k = true) (hs : s k = true) :
    start s a k = -1 := by
  unfold start; rw [iteL h, iteL hs]

theorem start_pos (s a : Nat → Bool) (k : Nat) (h : a k = true) (hs : s k = false) :
    start s a k = 1 := by
  unfold start; rw [iteL h, iteR (by rw [hs]; decide)]

theorem start_nonneg (s a : Nat → Bool) (k : Nat) (hs : s k = false) : 0 ≤ start s a k := by
  unfold start; rw [hs]; cases a k <;> decide

theorem enc_zero (s a : Nat → Bool) : enc s a 0 = start s a 0 := rfl

theorem enc_succ_of_zero (s a : Nat → Bool) (n : Nat) (h : enc s a n = 0) :
    enc s a (n + 1) = start s a (n + 1) := by
  show (if enc s a n = 0 then start s a (n + 1) else 2 * enc s a n) = _
  rw [iteL h]

theorem enc_succ_of_ne (s a : Nat → Bool) (n : Nat) (h : ¬ enc s a n = 0) :
    enc s a (n + 1) = 2 * enc s a n := by
  show (if enc s a n = 0 then start s a (n + 1) else 2 * enc s a n) = _
  rw [iteR h]

/-- From any index `m`, `d` steps on: the numerator has been doubled `d` times, or it was `0` at
`m` and is still at most `2 ^ d` in size. -/
theorem enc_shape (s a : Nat → Bool) (m : Nat) : ∀ d : Nat,
    enc s a (m + d) = 2 ^ d * enc s a m ∨
      (enc s a m = 0 ∧ -(2 ^ d) ≤ enc s a (m + d) ∧ enc s a (m + d) ≤ 2 ^ d)
  | 0 => Or.inl (by rw [Int.pow_zero, Int.one_mul, Nat.add_zero])
  | d + 1 => by
    have hP := two_pow_pos d
    have hb := start_bounds s a (m + d + 1)
    have hp2 : (1 : Int) ≤ 2 ^ d * 2 := by have := one_le_two_pow (d + 1); rwa [Int.pow_succ] at this
    rw [Int.pow_succ]
    rcases enc_shape s a m d with h | ⟨h0, h1, h2⟩
    · by_cases hz : enc s a (m + d) = 0
      · rw [← Nat.add_assoc, enc_succ_of_zero s a _ hz]
        have hm : enc s a m = 0 := by
          rw [h] at hz
          rcases Int.mul_eq_zero.mp hz with h' | h'
          · exact absurd h' (Int.ne_of_gt hP)
          · exact h'
        exact Or.inr ⟨hm, Int.le_trans (Int.neg_le_neg hp2) hb.1, Int.le_trans hb.2 hp2⟩
      · rw [← Nat.add_assoc, enc_succ_of_ne s a _ hz, h]
        left
        rw [Int.mul_comm (2 ^ d) 2, Int.mul_assoc]
    · right
      refine ⟨h0, ?_⟩
      rw [← Nat.add_assoc]
      by_cases hz : enc s a (m + d) = 0
      · rw [enc_succ_of_zero s a _ hz]
        exact ⟨Int.le_trans (Int.neg_le_neg hp2) hb.1, Int.le_trans hb.2 hp2⟩
      · rw [enc_succ_of_ne s a _ hz]
        have u := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 2 by decide)
        have l := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ 2 by decide)
        rw [Int.mul_neg] at l
        rw [Int.mul_comm (2 ^ d) 2]
        exact ⟨l, u⟩

theorem enc_regular (s a : Nat → Bool) : Regular (enc s a) := by
  intro m d
  rcases enc_shape s a m d with h | ⟨h0, h1, h2⟩
  · rw [h, Int.mul_comm (2 ^ d) (enc s a m), Int.sub_self]
    exact ⟨zero_le_pow_add_one d, zero_le_pow_add_one d⟩
  · rw [h0, Int.zero_mul, Int.zero_sub, Int.sub_zero]
    exact ⟨Int.le_trans (neg_le_of_neg_le h1) (le_add_nonneg (by decide)),
      Int.le_trans h2 (le_add_nonneg (by decide))⟩

theorem enc_ne_zero_of_true (s a : Nat → Bool) : ∀ k, a k = true → enc s a k ≠ 0
  | 0, h => by rw [enc_zero]; exact start_ne_zero s a 0 h
  | k + 1, h => by
    by_cases hz : enc s a k = 0
    · rw [enc_succ_of_zero s a k hz]; exact start_ne_zero s a _ h
    · rw [enc_succ_of_ne s a k hz]
      exact fun h0 => hz ((Int.mul_eq_zero.mp h0).resolve_left (by decide))

theorem exists_true_of_enc_ne_zero (s a : Nat → Bool) : ∀ n, enc s a n ≠ 0 → ∃ k, a k = true
  | 0, h => by
    cases hk : a 0
    · exact absurd (by rw [enc_zero]; exact start_of_false s a 0 hk) h
    · exact ⟨0, hk⟩
  | n + 1, h => by
    by_cases hz : enc s a n = 0
    · cases hk : a (n + 1)
      · exact absurd (by rw [enc_succ_of_zero s a n hz]; exact start_of_false s a _ hk) h
      · exact ⟨n + 1, hk⟩
    · exact exists_true_of_enc_ne_zero s a n hz

theorem enc_zero_of_all_false (s a : Nat → Bool) (h : ∀ n, a n = false) :
    ∀ n, enc s a n = 0
  | 0 => by rw [enc_zero]; exact start_of_false s a 0 (h 0)
  | n + 1 => by
    rw [enc_succ_of_zero s a n (enc_zero_of_all_false s a h n)]
    exact start_of_false s a _ (h _)

/-- Two steps after a `true` term the numerator is four times its value there. -/
theorem enc_four (s a : Nat → Bool) (k : Nat) (h : a k = true) :
    enc s a (k + 2) = 4 * enc s a k := by
  rcases enc_shape s a k 2 with h' | ⟨h0, _, _⟩
  · exact h'
  · exact absurd h0 (enc_ne_zero_of_true s a k h)

theorem enc_zero_below (s a : Nat → Bool) (k : Nat) (h : ∀ j, j < k → a j = false) :
    ∀ j, j < k → enc s a j = 0
  | 0, hj => by rw [enc_zero]; exact start_of_false s a 0 (h 0 hj)
  | j + 1, hj => by
    rw [enc_succ_of_zero s a j (enc_zero_below s a k h j (Nat.lt_of_succ_lt hj))]
    exact start_of_false s a _ (h _ hj)

/-- At the first `true` index the numerator is the sign. -/
theorem enc_at_first (s a : Nat → Bool) (k : Nat) (h : ∀ j, j < k → a j = false) :
    enc s a k = start s a k := by
  cases k with
  | zero => rfl
  | succ k => exact enc_succ_of_zero s a k (enc_zero_below s a (k + 1) h k (Nat.lt_succ_self k))

/-- The real `2 ^ (-k)` for the first `k` with `a k = true`, `0` if there is none. -/
noncomputable def xa (a : Nat → Bool) : CReal := ⟨enc (fun _ => false) a, enc_regular _ a⟩

/-- The real `(-1) ^ k · 2 ^ (-k)` for the first `k` with `a k = true`, `0` if there is none. -/
noncomputable def ya (a : Nat → Bool) : CReal := ⟨enc (fun k => decide (k % 2 = 1)) a, enc_regular _ a⟩

theorem xa_seq_nonneg (a : Nat → Bool) : ∀ n, 0 ≤ enc (fun _ => false) a n
  | 0 => by
    rw [enc_zero]
    exact start_nonneg _ a 0 rfl
  | n + 1 => by
    have ih := xa_seq_nonneg a n
    by_cases hz : enc (fun _ => false) a n = 0
    · rw [enc_succ_of_zero _ a n hz]
      exact start_nonneg _ a (n + 1) rfl
    · rw [enc_succ_of_ne _ a n hz]; exact Int.mul_nonneg (by decide) ih

/-! ## Read-off lemmas -/

theorem xa_lt_zero_iff (a : Nat → Bool) : xa a < 0 ↔ False :=
  ⟨fun ⟨n, hn⟩ => by
    have h' : enc (fun _ => false) a n + 2 < 0 := hn
    have := xa_seq_nonneg a n
    exact Int.lt_irrefl 0 (Int.lt_of_le_of_lt (Int.le_trans this (le_add_nonneg (by decide))) h'),
   False.elim⟩

theorem zero_lt_xa_iff (a : Nat → Bool) : 0 < xa a ↔ ∃ n, a n = true :=
  ⟨fun ⟨n, hn⟩ => by
    have h' : 0 + 2 < enc (fun _ => false) a n := hn
    exact exists_true_of_enc_ne_zero (fun _ => false) a n
      (fun he => by rw [he] at h'; exact absurd h' (by decide)),
   fun ⟨k, hk⟩ => ⟨k + 2, by
    show 0 + 2 < enc (fun _ => false) a (k + 2)
    rw [enc_four _ a k hk]
    have h1 := enc_ne_zero_of_true (fun _ => false) a k hk
    have h2 := xa_seq_nonneg a k
    exact two_lt_four_mul h2 h1⟩⟩

theorem xa_equiv_zero_iff (a : Nat → Bool) : xa a ≈ 0 ↔ ∀ n, a n = false :=
  ⟨fun h n => by
    cases hk : a n
    · rfl
    · have h3 : enc (fun _ => false) a (n + 2) ≤ 0 + 2 := h.1 (n + 2)
      rw [enc_four _ a n hk] at h3
      have h1 := enc_ne_zero_of_true (fun _ => false) a n hk
      have h2 := xa_seq_nonneg a n
      exact (Int.lt_irrefl _ (Int.lt_of_lt_of_le (two_lt_four_mul h2 h1) h3)).elim,
   fun h => by
    have hz := enc_zero_of_all_false (fun _ => false) a h
    refine ⟨fun n => ?_, fun n => ?_⟩
    · show enc (fun _ => false) a n ≤ 0 + 2
      rw [hz n]; decide
    · show 0 ≤ enc (fun _ => false) a n + 2
      rw [hz n]; decide⟩

theorem zero_equiv_xa_iff (a : Nat → Bool) : 0 ≈ xa a ↔ ∀ n, a n = false :=
  ⟨fun h => (xa_equiv_zero_iff a).1 ⟨h.2, h.1⟩,
   fun h => equal_symm ((xa_equiv_zero_iff a).2 h)⟩

theorem xa_apart_zero_iff (a : Nat → Bool) : (xa a).apart 0 ↔ ∃ n, a n = true := by
  unfold apart; rw [xa_lt_zero_iff, zero_lt_xa_iff, false_or]

theorem zero_apart_xa_iff (a : Nat → Bool) : (0 : CReal).apart (xa a) ↔ ∃ n, a n = true := by
  unfold apart; rw [xa_lt_zero_iff, zero_lt_xa_iff, or_false]

/-- If `a` has at most one `true` term and `ya a` is nonnegative, every odd term is `false`. -/
theorem odd_false_of_nonneg_ya (a : Nat → Bool) (ha : ∀ m n, a m = true → a n = true → m = n)
    (h : 0 ≤ ya a) : ∀ n, a (2 * n + 1) = false := by
  intro n
  cases hk : a (2 * n + 1)
  · rfl
  · exfalso
    have below : ∀ j, j < 2 * n + 1 → a j = false := fun j hj => by
      cases hj' : a j
      · rfl
      · exact absurd (ha _ _ hj' hk) (Nat.ne_of_lt hj)
    have e1 := enc_at_first (fun k => decide (k % 2 = 1)) a _ below
    rw [start_neg _ a _ hk (decide_eq_true (odd_mod_two n))] at e1
    have h3 : 0 ≤ enc (fun k => decide (k % 2 = 1)) a (2 * n + 1 + 2) + 2 := h (2 * n + 1 + 2)
    rw [enc_four _ a _ hk, e1] at h3
    exact absurd h3 (by decide)

/-- If `a` has at most one `true` term and `ya a` is nonpositive, every even term is `false`. -/
theorem even_false_of_ya_nonpos (a : Nat → Bool) (ha : ∀ m n, a m = true → a n = true → m = n)
    (h : ya a ≤ 0) : ∀ n, a (2 * n) = false := by
  intro n
  cases hk : a (2 * n)
  · rfl
  · exfalso
    have below : ∀ j, j < 2 * n → a j = false := fun j hj => by
      cases hj' : a j
      · rfl
      · exact absurd (ha _ _ hj' hk) (Nat.ne_of_lt hj)
    have e1 := enc_at_first (fun k => decide (k % 2 = 1)) a _ below
    rw [start_pos _ a _ hk (decide_eq_false (by rw [even_mod_two n]; decide))] at e1
    have h3 : enc (fun k => decide (k % 2 = 1)) a (2 * n + 2) ≤ 0 + 2 := h (2 * n + 2)
    rw [enc_four _ a _ hk, e1] at h3
    exact absurd h3 (by decide)

/-! ## Converses: each principle gives back its target (no choice: a real is a sequence) -/

theorem trichotomy_of_lpo (h : LeanMindMap.LPO) (x : CReal) : x < 0 ∨ x ≈ 0 ∨ 0 < x := by
  rcases h (fun n => decide (x.seq n + 2 < 0 ∨ 2 < x.seq n)) with ⟨n, hn⟩ | hall
  · rcases of_decide_eq_true hn with h1 | h2
    · exact Or.inl ⟨n, h1⟩
    · exact Or.inr (Or.inr ⟨n, show 0 + 2 < x.seq n by rw [Int.zero_add]; exact h2⟩)
  · have hb : ∀ n, ¬ (x.seq n + 2 < 0 ∨ 2 < x.seq n) := fun n => of_decide_eq_false (hall n)
    refine Or.inr (Or.inl ⟨fun n => ?_, fun n => ?_⟩)
    · show x.seq n ≤ 0 + 2
      rw [Int.zero_add]; exact Int.not_lt.mp fun h => hb n (Or.inr h)
    · show 0 ≤ x.seq n + 2
      exact Int.not_lt.mp fun h => hb n (Or.inl h)

theorem equal_or_not_of_wlpo (h : LeanMindMap.WLPO) (x y : CReal) : x ≈ y ∨ ¬ x ≈ y := by
  rcases h (fun n => decide ¬ (x.seq n ≤ y.seq n + 2 ∧ y.seq n ≤ x.seq n + 2)) with hall | hne
  · have hb := fun n => of_decide_eq_false (hall n)
    exact Or.inl ⟨fun n => (Decidable.of_not_not (hb n)).1, fun n => (Decidable.of_not_not (hb n)).2⟩
  · exact Or.inr fun hxy => hne fun n => decide_eq_false (fun hc => hc ⟨hxy.1 n, hxy.2 n⟩)

theorem apart_of_not_equal_of_mp (h : LeanMindMap.MP) (x : CReal) (hx : ¬ x ≈ 0) :
    x.apart 0 := by
  have ex := h (fun n => decide (x.seq n + 2 < 0 ∨ 2 < x.seq n)) (fun hne => hx ⟨fun n => by
      show x.seq n ≤ 0 + 2
      have : ¬ (x.seq n + 2 < 0 ∨ 2 < x.seq n) := fun hc => hne ⟨n, decide_eq_true hc⟩
      rw [Int.zero_add]; exact Int.not_lt.mp fun h => this (Or.inr h), fun n => by
      show 0 ≤ x.seq n + 2
      have : ¬ (x.seq n + 2 < 0 ∨ 2 < x.seq n) := fun hc => hne ⟨n, decide_eq_true hc⟩
      exact Int.not_lt.mp fun h => this (Or.inl h)⟩)
  obtain ⟨n, hn⟩ := ex
  rcases of_decide_eq_true hn with h1 | h2
  · exact Or.inl ⟨n, h1⟩
  · exact Or.inr ⟨n, show 0 + 2 < x.seq n by rw [Int.zero_add]; exact h2⟩

/-- Regularity forbids a numerator below `-2` at one index and above `2` at another. -/
theorem not_neg_and_pos (x : CReal) (k n : Nat) (hk : x.seq k + 2 < 0) (hn : 2 < x.seq n) :
    False := by
  rcases Nat.le_total k n with hkn | hnk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hP := Int.le_of_lt (two_pow_pos d)
    have hr := (x.reg k d).2
    have hm : x.seq k * 2 ^ d ≤ -3 * 2 ^ d :=
      Int.mul_le_mul_of_nonneg_right (le_neg_three hk) hP
    -- `x.seq (k + d) ≤ (2 ^ d + 1) + x.seq k * 2 ^ d ≤ (2 ^ d + 1) + -3 * 2 ^ d ≤ 1`
    have h1 := Int.add_le_add_right hr (x.seq k * 2 ^ d)
    rw [Int.sub_add_cancel] at h1
    have h2 := Int.le_trans h1 (Int.add_le_add_left hm _)
    exact absurd (Int.lt_of_lt_of_le hn (Int.le_trans h2 (add_mul_le_one hP (by decide))))
      (by decide)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have hP := Int.le_of_lt (two_pow_pos d)
    have hr := (x.reg n d).1
    have hm : 3 * 2 ^ d ≤ x.seq n * 2 ^ d :=
      Int.mul_le_mul_of_nonneg_right (three_le hn) hP
    -- negated: `-(x.seq (n + d)) ≤ (2 ^ d + 1) + -(x.seq n * 2 ^ d) ≤ (2 ^ d + 1) + -3 * 2 ^ d ≤ 1`
    have h1 := neg_le_of_sub_le hr
    have hm' : -(x.seq n * 2 ^ d) ≤ -3 * 2 ^ d := by
      have := Int.neg_le_neg hm
      rwa [show (-(3 * 2 ^ d) : Int) = -3 * 2 ^ d by rw [Int.neg_mul]] at this
    have h2 := Int.le_trans h1 (Int.add_le_add_left hm' _)
    have h3 := Int.le_trans h2 (add_mul_le_one hP (by decide))
    -- `x.seq (n + d) + 2 < 0` gives `2 < -(x.seq (n + d))`
    have h4 : 2 < -(x.seq (n + d)) := Int.lt_of_lt_of_le (show (2 : Int) < 3 by decide) (by
      have := Int.neg_le_neg (le_neg_three hk); rwa [Int.neg_neg] at this)
    exact absurd (Int.lt_of_lt_of_le h4 h3) (by decide)

/-- A decidable property true at `n` has a first witness, or fails up to `n`. -/
theorem first_or_none (P : Nat → Prop) [DecidablePred P] :
    ∀ n, (∃ k, k ≤ n ∧ P k ∧ ∀ j, j < k → ¬ P j) ∨ (∀ j, j ≤ n → ¬ P j)
  | 0 => if h : P 0 then Or.inl ⟨0, Nat.le_refl 0, h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    else Or.inr fun j hj => by rw [Nat.le_zero.mp hj]; exact h
  | n + 1 => by
    rcases first_or_none P n with ⟨k, hk, hp, hb⟩ | hnone
    · exact Or.inl ⟨k, Nat.le_succ_of_le hk, hp, hb⟩
    · by_cases h : P (n + 1)
      · exact Or.inl ⟨n + 1, Nat.le_refl _, h, fun j hj => hnone j (Nat.le_of_lt_succ hj)⟩
      · exact Or.inr fun j hj => by
          rcases Nat.lt_or_ge j (n + 1) with h' | h'
          · exact hnone j (Nat.le_of_lt_succ h')
          · rw [Nat.le_antisymm hj h']; exact h

/-- The numerator of `x` is outside `[-2, 2]` at `k`. -/
def Out (x : CReal) (k : Nat) : Prop := x.seq k + 2 < 0 ∨ 2 < x.seq k

/-- `k` is the first index where the numerator of `x` leaves `[-2, 2]`. -/
def FirstOut (x : CReal) (k : Nat) : Prop := Out x k ∧ ∀ j, j < k → ¬ Out x j

instance (x : CReal) : DecidablePred (Out x) := fun k =>
  inferInstanceAs (Decidable (x.seq k + 2 < 0 ∨ 2 < x.seq k))

instance (x : CReal) : DecidablePred (FirstOut x) := fun k =>
  inferInstanceAs (Decidable (Out x k ∧ ∀ j, j < k → ¬ Out x j))

/-- The LLPO sequence of `x`: index `2k` is `true` when `k` is the first exit and the exit is
upward, index `2k + 1` when it is the first exit and downward. -/
def llpoSeq (x : CReal) (n : Nat) : Bool :=
  decide (FirstOut x (n / 2) ∧
    ((n % 2 = 0 ∧ 2 < x.seq (n / 2)) ∨ (n % 2 = 1 ∧ x.seq (n / 2) + 2 < 0)))

theorem llpoSeq_at_most_one (x : CReal) :
    ∀ m n, llpoSeq x m = true → llpoSeq x n = true → m = n := by
  intro m n hm hn
  obtain ⟨⟨_, fm⟩, pm⟩ := of_decide_eq_true hm
  obtain ⟨⟨_, fn⟩, pn⟩ := of_decide_eq_true hn
  have hk : m / 2 = n / 2 := by
    rcases Nat.lt_trichotomy (m / 2) (n / 2) with h | h | h
    · exact absurd (by rcases pm with ⟨_, p⟩ | ⟨_, p⟩ <;> first | exact Or.inr p | exact Or.inl p)
        (fn _ h)
    · exact h
    · exact absurd (by rcases pn with ⟨_, p⟩ | ⟨_, p⟩ <;> first | exact Or.inr p | exact Or.inl p)
        (fm _ h)
  rw [hk] at pm
  rcases pm with ⟨pm1, pm2⟩ | ⟨pm1, pm2⟩ <;> rcases pn with ⟨pn1, pn2⟩ | ⟨pn1, pn2⟩
  · rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod n 2, hk, pm1, pn1]
  · exact (not_low_and_high pm2 pn2).elim
  · exact (not_low_and_high pn2 pm2).elim
  · rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod n 2, hk, pm1, pn1]

theorem le_or_ge_of_llpo (h : LeanMindMap.LLPO) (x : CReal) : 0 ≤ x ∨ x ≤ 0 := by
  rcases h (llpoSeq x) (llpoSeq_at_most_one x) with hev | hodd
  · -- no upward first exit: `x ≤ 0`
    refine Or.inr fun n => ?_
    show x.seq n ≤ 0 + 2
    by_cases hn : x.seq n ≤ 2
    · rw [Int.zero_add]; exact hn
    · rcases first_or_none (Out x) n with ⟨k, _, hp, hb⟩ | hnone
      · rcases hp with hdown | hup
        · exact (not_neg_and_pos x k n hdown (Int.not_le.mp hn)).elim
        · have := hev k
          rw [llpoSeq, decide_eq_false_iff_not] at this
          exact absurd ⟨⟨Or.inr (by rw [even_div_two k]; exact hup),
            by rw [even_div_two k]; exact hb⟩,
            Or.inl ⟨even_mod_two k, by rw [even_div_two k]; exact hup⟩⟩ this
      · exact absurd (Or.inr (Int.not_le.mp hn)) (hnone n (Nat.le_refl n))
  · -- no downward first exit: `0 ≤ x`
    refine Or.inl fun n => ?_
    show 0 ≤ x.seq n + 2
    by_cases hn : 0 ≤ x.seq n + 2
    · exact hn
    · rcases first_or_none (Out x) n with ⟨k, _, hp, hb⟩ | hnone
      · rcases hp with hdown | hup
        · have := hodd k
          rw [llpoSeq, decide_eq_false_iff_not] at this
          exact absurd ⟨⟨Or.inl (by rw [odd_div_two k]; exact hdown),
            by rw [odd_div_two k]; exact hb⟩,
            Or.inr ⟨odd_mod_two k, by rw [odd_div_two k]; exact hdown⟩⟩ this
        · exact (not_neg_and_pos x n k (Int.not_le.mp hn) hup).elim
      · exact absurd (Or.inl (Int.not_le.mp hn)) (hnone n (Nat.le_refl n))

/-! ## The four statements, and each one's equivalence with its principle

The statements are named so that they can be priced. The default scope leaves this module out (of
the tool's own `LeanMindMap` modules it mines only the principles and their arrows), so name it:
`#mindmap_price LeanMindMap.Examples.CReal.Trichotomy in LeanMindMap.Examples`. -/

/-- Every real is negative, zero or positive. -/
def Trichotomy : Prop := ∀ x : CReal, x < 0 ∨ x ≈ 0 ∨ 0 < x

/-- Equality of reals is decidable. -/
def EqualOrNot : Prop := ∀ x y : CReal, x ≈ y ∨ ¬ x ≈ y

/-- Every real is nonnegative or nonpositive. -/
def LeOrGe : Prop := ∀ x : CReal, 0 ≤ x ∨ x ≤ 0

/-- A real that is not zero is apart from zero. -/
def ApartOfNotEqual : Prop := ∀ x : CReal, ¬ x ≈ 0 → x.apart 0

/-- A control: provable outright, it must price as a search null. -/
def EqualRefl : Prop := ∀ x : CReal, x ≈ x

theorem equalRefl_holds : EqualRefl := equal_refl

theorem lpo_iff_trichotomy : Trichotomy ↔ LeanMindMap.LPO :=
  ⟨fun H a => by
    rcases H (xa a) with h | h | h
    · exact ((xa_lt_zero_iff a).1 h).elim
    · exact Or.inr ((xa_equiv_zero_iff a).1 h)
    · exact Or.inl ((zero_lt_xa_iff a).1 h),
   trichotomy_of_lpo⟩

theorem wlpo_iff_equal_or_not : EqualOrNot ↔ LeanMindMap.WLPO :=
  ⟨fun H a => by
    rcases H (xa a) 0 with h | h
    · exact Or.inl ((xa_equiv_zero_iff a).1 h)
    · exact Or.inr fun h' => h ((xa_equiv_zero_iff a).2 h'),
   equal_or_not_of_wlpo⟩

theorem llpo_iff_le_or_ge : LeOrGe ↔ LeanMindMap.LLPO :=
  ⟨fun H a ha => by
    rcases H (ya a) with h | h
    · exact Or.inr (odd_false_of_nonneg_ya a ha h)
    · exact Or.inl (even_false_of_ya_nonpos a ha h),
   le_or_ge_of_llpo⟩

theorem mp_iff_apart_of_not_equal : ApartOfNotEqual ↔ LeanMindMap.MP :=
  ⟨fun H a hnn => (xa_apart_zero_iff a).1 (H (xa a) fun h =>
      hnn fun ⟨n, hn⟩ => by rw [(xa_equiv_zero_iff a).1 h n] at hn; exact Bool.noConfusion hn),
   apart_of_not_equal_of_mp⟩

/-! ## Controls: the encoding separates the two cases on concrete sequences -/

example : xa (fun _ => false) ≈ 0 := (xa_equiv_zero_iff _).2 fun _ => rfl
example : 0 < xa (fun n => n == 3) := (zero_lt_xa_iff _).2 ⟨3, rfl⟩
example : ¬ xa (fun n => n == 3) ≈ 0 := fun h => Bool.noConfusion ((xa_equiv_zero_iff _).1 h 3)

end CReal

end LeanMindMap.Examples
