import LeanMindMap.Principles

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
      · exact absurd (hone _ _ hev hodd) (by omega)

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

end LeanMindMap
