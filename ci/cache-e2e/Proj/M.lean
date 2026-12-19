module

/-! A module of the module system: the body of `D` is not exposed, so it is stored only in
`M.olean.private`. -/

public def D : Prop := True
public theorem dOfLem (h : ∀ p : Prop, p ∨ ¬ p) : D := by
  first | exact trivial | exact fun p => (h p).elim Or.inl (fun hn => Or.inr (Or.inl hn))
