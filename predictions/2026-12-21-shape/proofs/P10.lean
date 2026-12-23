import Mathlib.Data.Set.Basic
import LeanMindMap

universe u

/-- `Set.empty_ssubset`, as a closed statement at universe `u`. -/
def Stmt10 : Prop := ∀ {α : Type u} {s : Set α}, ∅ ⊂ s ↔ s.Nonempty

example : Stmt10.{u} = (type_of% @Set.empty_ssubset.{u}) := rfl

theorem stmt10_of_lem (em : LeanMindMap.LEM) : Stmt10.{u} := by
  intro α s
  constructor
  · rintro ⟨-, hn⟩
    rcases em (∃ x, x ∈ s) with h | h
    · exact h
    · exact absurd (fun x hx => h ⟨x, hx⟩) hn
  · rintro ⟨x, hx⟩
    exact ⟨fun _ h => h.elim, fun h => h hx⟩

theorem lem_of_stmt10 (h : Stmt10.{u}) : LeanMindMap.LEM := by
  have dne : ∀ p : Prop, ¬¬p → p := fun p hnn => by
    let s : Set PUnit.{u+1} := {_x | p}
    have hss : (∅ : Set PUnit.{u+1}) ⊂ s :=
      ⟨fun _ h => h.elim, fun hsub => hnn fun hp => hsub (show PUnit.unit ∈ s from hp)⟩
    obtain ⟨_, hx⟩ := h.mp hss
    exact hx
  intro p
  exact dne _ fun hn => hn (Or.inr fun hp => hn (Or.inl hp))

theorem stmt10_iff_lem : Stmt10.{u} ↔ LeanMindMap.LEM := ⟨lem_of_stmt10, stmt10_of_lem⟩

#print axioms stmt10_of_lem
#print axioms lem_of_stmt10
#print axioms stmt10_iff_lem

