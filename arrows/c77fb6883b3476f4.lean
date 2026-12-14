import Mathlib.Order.Basic
import Mathlib.Order.WellFounded
import Mathlib.Order.BoundedOrder.Basic
import LeanMindMap.Principles

/-- The statement of `lt_or_eq_of_le` gives excluded middle: in the order on `Prop`, `p ≤ True`,
and splitting it decides `p`. -/
theorem LeanMindMapArrows.lem_of_lt_or_eq_of_le
    (H : ∀ {α : Type} [PartialOrder α] {a b : α}, a ≤ b → a < b ∨ a = b) :
    LeanMindMap.LEM := by
  intro p
  rcases H (α := Prop) (a := p) (b := True) (fun _ => trivial) with h | h
  · exact Or.inr fun hp => h.2 fun _ => hp
  · exact Or.inl (h ▸ trivial)

#print axioms LeanMindMapArrows.lem_of_lt_or_eq_of_le