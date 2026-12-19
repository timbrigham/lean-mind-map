theorem symmOfAllEq {α : Type} (h : ∀ a b : α, a = b) (a b : α) : b = a := (h a b).symm
theorem a_two : 1 + 1 = 2 := rfl
