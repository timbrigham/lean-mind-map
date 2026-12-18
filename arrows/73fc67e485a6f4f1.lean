import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Set.Basic
import LeanMindMap.Principles

/-- The statement of `ne_or_eq` gives excluded middle, at `α := Prop`, `x := p`, `y := True`. -/
theorem LeanMindMapArrows.lem_of_ne_or_eq
    (H : ∀ {α : Type} (x y : α), x ≠ y ∨ x = y) :
    LeanMindMap.LEM := by
  intro p
  rcases H (α := Prop) p True with h | h
  · exact Or.inr fun hp => h (propext ⟨fun _ => trivial, fun _ => hp⟩)
  · exact Or.inl (h ▸ trivial)
#print axioms LeanMindMapArrows.lem_of_ne_or_eq
