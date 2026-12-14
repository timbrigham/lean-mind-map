import Mathlib.Order.Basic
import Mathlib.Order.WellFounded
import Mathlib.Order.BoundedOrder.Basic
import LeanMindMap.Principles

/-- The statement of `eq_bot_or_bot_lt` gives weak excluded middle: in the order on `Prop` the
least element is `False`, so `p = ⊥` refutes `p` and `⊥ < p` refutes `¬p`. -/
theorem LeanMindMapArrows.wlem_of_eq_bot_or_bot_lt
    (H : ∀ {α : Type} [PartialOrder α] [OrderBot α] (a : α), a = ⊥ ∨ ⊥ < a) :
    LeanMindMap.WLEM := by
  intro p
  rcases H (α := Prop) p with h | h
  · exact Or.inl fun hp => (h ▸ hp : (⊥ : Prop))
  · exact Or.inr fun hn => h.2 fun hp => (hn hp).elim

#print axioms LeanMindMapArrows.wlem_of_eq_bot_or_bot_lt