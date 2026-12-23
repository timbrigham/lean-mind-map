import Mathlib.Data.Set.Function
import LeanMindMap
namespace P2
open Set
universe u v

def Stmt3 : Prop := ∀ {α : Type u} {β : Type v} (s : Set α) (f : α → β), ∃ s' ⊆ s, BijOn f s' (f '' s)
example : Stmt3.{u,v} = type_of% @Set.exists_subset_bijOn.{u,v} := rfl

theorem lem_of_stmt3 (h : Stmt3.{u,v}) : LeanMindMap.LEM := by
  intro p
  let A : Bool → Prop := fun b => b = false ∨ p
  let B : Bool → Prop := fun b => b = true ∨ p
  let I := {S : Bool → Prop // S = A ∨ S = B}
  let X := Σ S : I, {b : Bool // S.val b}
  let iA : I := ⟨A, Or.inl rfl⟩
  let iB : I := ⟨B, Or.inr rfl⟩
  let f : ULift.{u} X → ULift.{v} I := fun x => ⟨x.down.1⟩
  obtain ⟨s', -, -, hinj, hsurj⟩ := h (univ : Set (ULift.{u} X)) f
  have hA : (⟨iA⟩ : ULift.{v} I) ∈ f '' univ := ⟨⟨⟨iA, ⟨false, Or.inl rfl⟩⟩⟩, trivial, rfl⟩
  have hB : (⟨iB⟩ : ULift.{v} I) ∈ f '' univ := ⟨⟨⟨iB, ⟨true, Or.inl rfl⟩⟩⟩, trivial, rfl⟩
  obtain ⟨xa, hxa, ea⟩ := hsurj hA
  obtain ⟨xb, hxb, eb⟩ := hsurj hB
  -- the chosen values and their properties
  have ka : xa.down.1 = iA := congrArg ULift.down ea
  have kb : xb.down.1 = iB := congrArg ULift.down eb
  have gA : ∀ x : X, x.1 = iA → A x.2.val := by rintro ⟨S, b, hb⟩ rfl; exact hb
  have gB : ∀ x : X, x.1 = iB → B x.2.val := by rintro ⟨S, b, hb⟩ rfl; exact hb
  have pa : A xa.down.2.val := gA _ ka
  have pb : B xb.down.2.val := gB _ kb
  cases hva : xa.down.2.val <;> cases hvb : xb.down.2.val
  · -- false, false: B false gives p
    rw [hvb] at pb; exact Or.inl (pb.resolve_left (by decide))
  · -- false, true: the case that refutes p
    right; intro hp
    have hAB : A = B := funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
    have hI : iA = iB := Subtype.ext hAB
    have he : xa = xb := hinj hxa hxb (by rw [ea, eb, hI])
    rw [he, hvb] at hva; exact absurd hva (by decide)
  · rw [hva] at pa; exact Or.inl (pa.resolve_left (by decide))
  · rw [hva] at pa; exact Or.inl (pa.resolve_left (by decide))

end P2
#print axioms P2.lem_of_stmt3
