import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Set.Basic
import LeanMindMap.Principles

/-- The statement of `Set.nonempty_iff_ne_empty` gives Markov's principle, at the set of indices
where the sequence is `true`. -/
theorem LeanMindMapArrows.mp_of_set_nonempty_iff_ne_empty
    (H : ∀ {α : Type} {s : Set α}, s.Nonempty ↔ s ≠ ∅) :
    LeanMindMap.MP := by
  intro a hnn
  obtain ⟨n, hn⟩ := (H (s := {n : Nat | a n = true})).mpr fun hs => hnn fun ⟨n, hn⟩ => by
    have hm : n ∈ ({n : Nat | a n = true} : Set Nat) := hn
    rw [hs] at hm
    exact Set.notMem_empty n hm
  exact ⟨n, hn⟩
#print axioms LeanMindMapArrows.mp_of_set_nonempty_iff_ne_empty
