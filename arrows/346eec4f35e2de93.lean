import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Set.Basic
import LeanMindMap.Principles

/-- The statement of `Set.eq_empty_or_nonempty` gives LPO, at the set of indices where the
sequence is `true`. -/
theorem LeanMindMapArrows.lpo_of_set_eq_empty_or_nonempty
    (H : ∀ {α : Type} (s : Set α), s = ∅ ∨ s.Nonempty) :
    LeanMindMap.LPO := by
  intro a
  rcases H {n : Nat | a n = true} with h | ⟨n, hn⟩
  · refine Or.inr fun n => ?_
    cases hk : a n with
    | false => rfl
    | true =>
      have hm : n ∈ ({n : Nat | a n = true} : Set Nat) := hk
      rw [h] at hm
      exact absurd hm (Set.notMem_empty n)
  · exact Or.inl ⟨n, hn⟩
#print axioms LeanMindMapArrows.lpo_of_set_eq_empty_or_nonempty
