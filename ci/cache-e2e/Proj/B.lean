import Proj.A
theorem decEqOf {α : Type} (h : ∀ a b : α, a = b ∨ ¬ a = b) (a : α) : a = a ∨ ¬ a = a := h a a
