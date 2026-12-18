import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Set.Basic
import LeanMindMap.Principles

/-- The statement of `eq_or_ne` gives excluded middle, at `α := Prop`, `x := p`, `y := True`. -/
theorem LeanMindMapArrows.lem_of_eq_or_ne
    (H : ∀ {α : Type} (x y : α), x = y ∨ x ≠ y) :
    LeanMindMap.LEM := by
  intro p
  rcases H (α := Prop) p True with h | h
  · exact Or.inl (h ▸ trivial)
  · exact Or.inr fun hp => h (propext ⟨fun _ => trivial, fun _ => hp⟩)
#print axioms LeanMindMapArrows.lem_of_eq_or_ne
