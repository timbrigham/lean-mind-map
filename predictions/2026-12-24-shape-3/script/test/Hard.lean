/- Harder examples, written for this test. Each one broke an earlier version of the script or could. -/
def closure (a : Nat) : Nat := a          -- a root name that the script also uses
namespace Hard
def Omni : Prop := ∀ a : Nat → Bool, (∃ n, a n = true) ∨ ∀ n, a n = false
def MarkovPrinciple : Prop := ∀ a : Nat → Bool, ¬(∀ n, a n = false) → ∃ n, a n = true
notation "plantedexists " f => Exists f                       -- notation for library constants
notation "plantedsucc " f:max => Nat.succ f
/-- Used by the examples below, apart from `nested`: `S` is the swapped principle with a true side
condition. -/
theorem mk {Q : (Nat → Bool) → Nat → Prop} (q : ∀ a n, Q a n) :
    (∀ a : Nat → Bool, (∀ n, a n = false ∧ Q a n) ∨ ∃ n, a n = true) ↔ Omni :=
  ⟨fun h a => (h a).symm.imp id fun g n => (g n).1,
   fun h a => (h a).symm.imp (fun g n => ⟨g n, q a n⟩) id⟩

def plantedMatch (a : Nat → Bool) (n : Nat) : Nat := (match a n with | true => 1 | false => 0) + 1
def plantedAll (a : Nat → Bool) : Prop :=
  match a 0 with | true => ∀ n, a n = true | false => ∃ n, a n = true
theorem uses_match : (∀ a : Nat → Bool, (∀ n, a n = false ∧
    (plantedMatch a n = plantedMatch a n ∧ plantedAll a = plantedAll a ∧
     (match a n with | true => 5 | false => 6) = (match a n with | true => 5 | false => 6))) ∨
    ∃ n, a n = true) ↔ Omni := mk fun _ _ => ⟨rfl, rfl, rfl⟩

def plantedIdent {α : Sort u} (x : α) : α := x
def plantedTwice (n : Nat) : Nat := plantedIdent n + plantedIdent (α := Nat → Nat) (fun k => k) n
theorem uses_levels : (∀ a : Nat → Bool, (∀ n, a n = false ∧ plantedTwice n = plantedTwice n) ∨
    ∃ n, a n = true) ↔ Omni := mk fun _ _ => rfl

theorem uses_notation : (∀ a : Nat → Bool, (∀ n, a n = false ∧ Nat.succ n = n + 1) ∨
    ∃ n, a n = true) ↔ Omni := mk fun _ _ => rfl

structure PlantedSeq where
  plantedField : Nat → Bool
  plantedProof : plantedField 0 = plantedField 0 := by exact rfl
  plantedOther : Nat := 3
class PlantedApart (α : Type) where
  plantedRel : α → α → Prop
infix:50 " ##planted## " => PlantedApart.plantedRel
instance plantedInst : PlantedApart PlantedSeq :=
  ⟨fun x y => ∃ n, x.plantedField n ≠ y.plantedField n⟩
theorem uses_structure : (∀ a : Nat → Bool, (∀ n, a n = false ∧ ∀ x y : PlantedSeq,
    (x ##planted## y) = (x ##planted## y)) ∨ ∃ n, a n = true) ↔ Omni := mk fun _ _ _ _ => rfl

def plantedHalf (n : Nat) : Nat := if h : n < 2 then 0 else plantedHalf (n / 2) + 1
termination_by n
decreasing_by omega
def plantedTag : String := "plantedString"
theorem uses_wf : (∀ a : Nat → Bool, (∀ n, a n = false ∧
    (plantedHalf n = plantedHalf n ∧ plantedTag = plantedTag)) ∨ ∃ n, a n = true) ↔ Omni :=
  mk fun _ _ => ⟨rfl, rfl⟩

def plantedMonad : Monad Option := { pure := some, bind := Option.bind }
theorem uses_fields : (∀ a : Nat → Bool, (∀ n, a n = false ∧ plantedMonad = plantedMonad) ∨
    ∃ n, a n = true) ↔ Omni := mk fun _ _ => rfl

theorem uses_proof : (∀ a : Nat → Bool, (∀ n, a n = false ∧ (⟨0, by omega⟩ : Fin 5) = ⟨0, by omega⟩) ∨
    ∃ n, a n = true) ↔ Omni := mk fun _ _ => rfl

instance (priority := high) plantedAdd : Add Nat := ⟨Nat.add⟩
theorem uses_instance : (∀ a : Nat → Bool, (∀ n, a n = false ∧ n + n = n + n) ∨ ∃ n, a n = true) ↔ Omni :=
  mk fun _ _ => rfl

/- A listed constant that appears only inside `S`. It must be reported as unmatched. The item stays
until an iff for it is supplied. -/
theorem nested : (MarkovPrinciple ∧ ∀ a : Nat → Bool, (∀ n, a n = false) ∨ ∃ n, a n = true) ↔ Omni :=
  ⟨fun h a => (h.2 a).symm, fun h => ⟨fun a k => (h a).resolve_right k, fun a => (h a).symm⟩⟩
end Hard
