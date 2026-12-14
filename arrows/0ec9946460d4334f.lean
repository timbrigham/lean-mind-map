import Mathlib.Order.Basic
import Mathlib.Order.WellFounded
import Mathlib.Order.BoundedOrder.Basic
import LeanMindMap.Principles

/-- The statement of `WellFounded.wellFounded_iff_has_min` gives excluded middle, through its
forward direction (the argument of `lem_of_has_min`). -/
theorem LeanMindMapArrows.lem_of_wellFounded_iff_has_min
    (H : ∀ {α : Type} {r : α → α → Prop}, WellFounded r ↔
      ∀ s : Set α, s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, ¬ r x m) :
    LeanMindMap.LEM := by
  intro p
  obtain ⟨m, hm, hmin⟩ :=
    H.mp Nat.lt_wfRel.wf {n : Nat | (n = 0 ∧ p) ∨ n = 1} ⟨1, Or.inr rfl⟩
  cases hm with
  | inl h => exact Or.inl h.2
  | inr h =>
    subst h
    exact Or.inr fun hp => hmin 0 (Or.inl ⟨rfl, hp⟩) Nat.zero_lt_one

#print axioms LeanMindMapArrows.lem_of_wellFounded_iff_has_min