import LeanMindMap.Words

/-!
# Known implications between the principles

Each is proved without `Classical.choice`; `LeanMindMapTest/Arrows.lean` checks this with
`#print axioms`. The miner reads these theorems like any others.
-/

namespace LeanMindMap

theorem wlem_of_lem (h : LEM) : WLEM := fun p =>
  (h p).elim (fun hp => Or.inr fun hn => hn hp) Or.inl

theorem lpo_of_lem (h : LEM) : LPO := fun a =>
  (h (∃ n, a n = true)).elim Or.inl fun hn => Or.inr fun n => by
    cases hr : a n
    · rfl
    · exact absurd ⟨n, hr⟩ hn

theorem wlpo_of_lpo (h : LPO) : WLPO := fun a =>
  (h a).elim (fun ⟨n, hn⟩ => Or.inr fun hall => by rw [hall n] at hn; cases hn) Or.inl

/-- WLEM at `p := ∀ n, a n = false` gives `¬p ∨ ¬¬p`; in the second case each `a n` is `false`,
since `a n = true` would refute `p`. -/
theorem wlpo_of_wlem (h : WLEM) : WLPO := fun a =>
  (h (∀ n, a n = false)).elim Or.inr fun hnn => Or.inl fun n => by
    cases hr : a n
    · rfl
    · exact absurd (fun hall => by rw [hall n] at hr; cases hr) hnn

/-- An even number is not odd, by structural recursion. Not by `omega`: on Lean v4.37
`WellFounded.fix` is defined through `Classical.choice`, and `omega`'s proofs reach it (through
`Nat.gcd.induction`), so an `omega` proof there carries `Classical.choice`. -/
theorem two_mul_ne_two_mul_add_one : ∀ m n : Nat, 2 * m ≠ 2 * n + 1
  | 0, n, h => Nat.succ_ne_zero (2 * n) (by rw [Nat.mul_zero] at h; exact h.symm)
  | m + 1, 0, h => by
    rw [Nat.mul_succ, Nat.mul_zero] at h; exact Nat.succ_ne_zero _ (Nat.succ.inj h)
  | m + 1, n + 1, h => by
    rw [Nat.mul_succ, Nat.mul_succ] at h
    exact two_mul_ne_two_mul_add_one m n (Nat.succ.inj (Nat.succ.inj h))

theorem llpo_of_wlpo (h : WLPO) : LLPO := by
  intro a hone
  rcases h (fun n => a (2 * n)) with he | hne
  · exact Or.inl he
  · refine Or.inr fun n => ?_
    cases hodd : a (2 * n + 1)
    · rfl
    · refine absurd (fun m => ?_) hne
      show a (2 * m) = false
      cases hev : a (2 * m)
      · rfl
      · exact absurd (hone _ _ hev hodd) (two_mul_ne_two_mul_add_one m n)

theorem llpo_of_lpo (h : LPO) : LLPO := llpo_of_wlpo (wlpo_of_lpo h)

theorem mp_of_lpo (h : LPO) : MP := fun a hnn =>
  (h a).elim id fun hall => absurd (fun ⟨n, hn⟩ => by rw [hall n] at hn; cases hn) hnn

theorem mp_of_lem (h : LEM) : MP := fun a hnn =>
  (h (∃ n, a n = true)).elim id fun hn => absurd hn hnn

theorem lpo_of_wlpo_of_mp (hw : WLPO) (hm : MP) : LPO := fun a =>
  (hw a).elim Or.inr fun hn => Or.inl (hm a fun hne => hn fun n => by
    cases hr : a n
    · rfl
    · exact absurd ⟨n, hr⟩ hne)

theorem lpo_iff_wlpo_and_mp : LPO ↔ WLPO ∧ MP :=
  ⟨fun h => ⟨wlpo_of_lpo h, mp_of_lpo h⟩, fun ⟨hw, hm⟩ => lpo_of_wlpo_of_mp hw hm⟩

theorem countableChoice_of_dependentChoice (h : DependentChoice) : CountableChoice := by
  intro B S hS
  obtain ⟨b0, hb0⟩ := hS 0
  obtain ⟨s, hs0, hs⟩ := h (Nat × B) (fun x y => y.1 = x.1 + 1 ∧ S y.1 y.2)
    (fun x => (hS (x.1 + 1)).elim fun b hb => ⟨(x.1 + 1, b), rfl, hb⟩) (0, b0)
  have key : ∀ n, (s n).1 = n ∧ S n (s n).2 := by
    intro n
    induction n with
    | zero => rw [hs0]; exact ⟨rfl, hb0⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := hs k
      have e : (s (k + 1)).1 = k + 1 := by rw [h1, ih.1]
      rw [e] at h2
      exact ⟨e, h2⟩
  exact ⟨fun n => (s n).2, fun n => (key n).2⟩

/-- Decidable bar induction gives the decidable fan theorem. Read each natural number as a bit
(`0` as `false`, anything else as `true`), so the binary bar pulls back to a bar on Baire space,
and carry a uniform bound up the tree of words. -/
theorem fanD_of_barInductionD (h : BarInductionD) : FanD := by
  intro B hbar
  have hsucc : ∀ (a : Nat → Bool) (n : Nat), initSeg a (n + 1) = initSeg a n ++ [a n] := by
    intro a n; simp [initSeg, List.range_succ]
  have hcomp : ∀ (a : Nat → Nat) (n : Nat),
      initSeg (fun i => a i != 0) n = (initSeg a n).map (fun k => k != 0) := by
    intro a n; simp [initSeg, List.map_map, Function.comp_def]
  -- the bar, pulled back to words of naturals
  let B' : List Nat → Bool := fun u => B (u.map (fun k => k != 0))
  -- a uniform bound for the binary sequences that extend the image of `u`
  let Q : List Nat → Prop := fun u =>
    ∃ N, ∀ a : Nat → Bool, initSeg a u.length = u.map (fun k => k != 0) →
      ∃ n, n ≤ N ∧ B (initSeg a n) = true
  have hbar' : ∀ a : Nat → Nat, ∃ n, B' (initSeg a n) = true := by
    intro a
    obtain ⟨n, hn⟩ := hbar (fun i => a i != 0)
    refine ⟨n, ?_⟩
    show B ((initSeg a n).map (fun k => k != 0)) = true
    rw [← hcomp]; exact hn
  have hBQ : ∀ u, B' u = true → Q u := by
    intro u hu
    refine ⟨u.length, fun a ha => ⟨u.length, Nat.le_refl _, ?_⟩⟩
    rw [ha]; exact hu
  have hind : ∀ u, (∀ k, Q (u ++ [k])) → Q u := by
    intro u hk
    obtain ⟨N0, h0⟩ := hk 0
    obtain ⟨N1, h1⟩ := hk 1
    refine ⟨max N0 N1, fun a ha => ?_⟩
    have hext : ∀ k, (k != 0) = a u.length →
        initSeg a (u ++ [k]).length = (u ++ [k]).map (fun k => k != 0) := by
      intro k hk'
      rw [List.length_append, List.length_singleton, hsucc, ha, List.map_append,
        List.map_singleton, hk']
    cases hb : a u.length with
    | false =>
      obtain ⟨n, hn, hB⟩ := h0 a (hext 0 (by rw [hb]; rfl))
      exact ⟨n, Nat.le_trans hn (Nat.le_max_left _ _), hB⟩
    | true =>
      obtain ⟨n, hn, hB⟩ := h1 a (hext 1 (by rw [hb]; rfl))
      exact ⟨n, Nat.le_trans hn (Nat.le_max_right _ _), hB⟩
  obtain ⟨N, hN⟩ := h B' Q hbar' hBQ hind
  exact ⟨N, fun a => hN a rfl⟩

/-- Excluded middle and dependent choice give decidable bar induction. If `Q []` failed, every
word failing `Q` would have a one-letter extension also failing `Q` (by the inductive step and
excluded middle); dependent choice on the words failing `Q` then gives an infinite path from `[]`,
a sequence all of whose initial segments fail `Q`. The bar meets one of them, where `Q` holds.
Excluded middle is applied to propositions only, so no `Decidable` instance is built. -/
theorem barInductionD_of_lem_of_dc (hEM : LEM) (hDC : DependentChoice) : BarInductionD := by
  intro B Q hbar hBQ hind
  have hsucc : ∀ (a : Nat → Nat) (n : Nat), initSeg a (n + 1) = initSeg a n ++ [a n] := by
    intro a n; simp [initSeg, List.range_succ]
  have hlen : ∀ (a : Nat → Nat) (n : Nat), (initSeg a n).length = n := by
    intro a n; simp [initSeg]
  rcases hEM (Q []) with h0 | h0
  · exact h0
  · exfalso
    -- the words failing `Q`, and one-letter extension between them
    let A : Type := {u : List Nat // ¬ Q u}
    let S : A → A → Prop := fun x y => ∃ k, y.1 = x.1 ++ [k]
    have hstep : ∀ x : A, ∃ y : A, S x y := by
      intro x
      rcases hEM (∃ k, ¬ Q (x.1 ++ [k])) with ⟨k, hk⟩ | hno
      · exact ⟨⟨x.1 ++ [k], hk⟩, k, rfl⟩
      · exfalso
        apply x.2
        apply hind
        intro k
        rcases hEM (Q (x.1 ++ [k])) with hq | hq
        · exact hq
        · exact absurd ⟨k, hq⟩ hno
    obtain ⟨s, hs0, hs⟩ := hDC A S hstep ⟨[], h0⟩
    -- the sequence read off the path: its `n`-th letter is the last letter of `s (n + 1)`
    let α : Nat → Nat := fun n => nthD (s (n + 1)).1 n 0
    have key : ∀ n, (s n).1 = initSeg α n := by
      intro n
      induction n with
      | zero => rw [hs0]; rfl
      | succ n ih =>
        obtain ⟨k, hk⟩ := hs n
        have hα : α n = k := by
          show nthD (s (n + 1)).1 n 0 = k
          rw [hk, ih]
          have := nthD_append_length (initSeg α n) k 0
          rw [hlen] at this
          exact this
        rw [hk, ih, hsucc, hα]
    obtain ⟨n, hn⟩ := hbar α
    exact (s n).2 (key n ▸ hBQ _ hn)

/-- Excluded middle and dependent choice give the decidable fan theorem, through bar induction. -/
theorem fanD_of_lem_of_dc (hEM : LEM) (hDC : DependentChoice) : FanD :=
  fanD_of_barInductionD (barInductionD_of_lem_of_dc hEM hDC)

end LeanMindMap
