import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Set.Basic
import LeanMindMap.Principles

/-- The statement of `eq_top_or_lt_top` gives excluded middle, at `α := Prop`, `a := p`. -/
theorem LeanMindMapArrows.lem_of_eq_top_or_lt_top
    (H : ∀ {α : Type} [PartialOrder α] [OrderTop α] (a : α), a = ⊤ ∨ a < ⊤) :
    LeanMindMap.LEM := by
  intro p
  rcases H (α := Prop) p with h | h
  · rw [Prop.top_eq_true] at h
    exact Or.inl (h ▸ trivial)
  · rw [Prop.top_eq_true] at h
    exact Or.inr fun hp => h.2 fun _ => hp
#print axioms LeanMindMapArrows.lem_of_eq_top_or_lt_top
