import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Set.Basic
import LeanMindMap.Principles

/-- The statement of `le_iff_eq_or_lt'` gives excluded middle, through its forward direction, at
`α := Prop`, `a := True`, `b := p`. -/
theorem LeanMindMapArrows.lem_of_le_iff_eq_or_lt'
    (H : ∀ {α : Type} [PartialOrder α] {a b : α}, b ≤ a ↔ a = b ∨ b < a) :
    LeanMindMap.LEM := by
  intro p
  rcases (H (α := Prop) (a := True) (b := p)).mp (fun _ => trivial) with h | h
  · exact Or.inl (h ▸ trivial)
  · exact Or.inr fun hp => h.2 fun _ => hp
#print axioms LeanMindMapArrows.lem_of_le_iff_eq_or_lt'
