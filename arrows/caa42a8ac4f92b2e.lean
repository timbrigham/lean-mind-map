import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Set.Basic
import LeanMindMap.Principles

/-- The statement of `not_lt_iff_not_le_or_ge` gives Markov's principle, at `α := Prop`,
`a := ∃ n, a n = true`, `b := True`. -/
theorem LeanMindMapArrows.mp_of_not_lt_iff_not_le_or_ge
    (H : ∀ {α : Type} [Preorder α] {a b : α}, ¬a < b ↔ ¬a ≤ b ∨ b ≤ a) :
    LeanMindMap.MP := by
  intro a hnn
  rcases (H (α := Prop) (a := ∃ n, a n = true) (b := True)).mp
      (fun h => hnn fun he => h.2 fun _ => he) with h | h
  · exact absurd (fun _ => trivial) h
  · exact h trivial
#print axioms LeanMindMapArrows.mp_of_not_lt_iff_not_le_or_ge
