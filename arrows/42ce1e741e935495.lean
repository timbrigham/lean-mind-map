import Mathlib.Order.Basic
import Mathlib.Order.WellFounded
import Mathlib.Order.BoundedOrder.Basic
import LeanMindMap.Principles

/-- The statement of `le_iff_lt_or_eq` gives excluded middle, through its forward direction. -/
theorem LeanMindMapArrows.lem_of_le_iff_lt_or_eq
    (H : ∀ {α : Type} [PartialOrder α] {a b : α}, a ≤ b ↔ a < b ∨ a = b) :
    LeanMindMap.LEM := by
  intro p
  rcases (H (α := Prop) (a := p) (b := True)).mp (fun _ => trivial) with h | h
  · exact Or.inr fun hp => h.2 fun _ => hp
  · exact Or.inl (h ▸ trivial)

#print axioms LeanMindMapArrows.lem_of_le_iff_lt_or_eq