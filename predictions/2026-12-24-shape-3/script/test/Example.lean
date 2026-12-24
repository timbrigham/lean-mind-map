/- Examples written for this test. They are not from the source. -/
namespace Ex
/-- secret docstring -/
def Omni : Prop := ∀ a : Nat → Bool, (∃ n, a n = true) ∨ ∀ n, a n = false
def MarkovPrinciple : Prop := ∀ a : Nat → Bool, ¬(∀ n, a n = false) → ∃ n, a n = true
def Everything : Prop := ∀ p : Prop, ¬¬p → p
def allBefore (a : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBefore a n && a n
structure BitPair where
  firstBit : Bool
  secondBit : Bool
instance bitLT : LT BitPair := ⟨fun p q => p.firstBit = false ∧ q.secondBit = true⟩
notation "secretly " x => allBefore x
def shifted (a : Nat → Bool) : Nat → Bool := fun hiddenName => a (hiddenName + 0)

theorem omni_shift : (∀ a : Nat → Bool, (∃ n, shifted a n = true) ∨ ∀ n, a n = false) ↔ Omni := Iff.rfl
theorem omni_swap : (∀ a : Nat → Bool, (∀ n, a n = false) ∨ ∃ n, a n = true) ↔ Omni :=
  ⟨fun h a => (h a).symm, fun h a => (h a).symm⟩
theorem omni_swap_again : Omni ↔ (∀ a : Nat → Bool, (∀ n, a n = false) ∨ ∃ n, a n = true) := omni_swap.symm
theorem omni_pair : (∀ a : Nat → Bool, (∀ n, a n = false ∧ allBefore a 0 = true) ∨ ∃ n, a n = true) ↔ Omni :=
  ⟨fun h a => (h a).symm.imp id fun g n => (g n).1, fun h a => (h a).symm.imp (fun g n => ⟨g n, rfl⟩) id⟩
theorem omni_struct : (∀ (_ : ¬((⟨true, true⟩ : BitPair) < ⟨true, true⟩)) (a : Nat → Bool),
    (∀ n, a n = false) ∨ ∃ n, a n = true) ↔ Omni :=
  ⟨fun h a => (h (fun k => Bool.noConfusion k.1) a).symm, fun h _ a => (h a).symm⟩
theorem omni_and : (Omni ∧ True) ↔ Omni := ⟨And.left, fun h => ⟨h, trivial⟩⟩
theorem both : Omni ↔ Omni := Iff.rfl
theorem em_dne : (∀ p : Prop, p ∨ ¬p) ↔ Everything :=
  ⟨fun h p hn => (h p).resolve_right hn, fun h p => h _ fun k => k (.inr fun q => k (.inl q))⟩
theorem markov_flip : (∀ a : Nat → Bool, ¬(∀ n, a n = true) → ∃ n, a n = false) ↔ MarkovPrinciple := by
  constructor
  · intro h a k
    have ⟨n, hn⟩ := h (fun n => !a n) (fun g => k fun n => by simpa using g n)
    exact ⟨n, by simpa using hn⟩
  · intro h a k
    have ⟨n, hn⟩ := h (fun n => !a n) (fun g => k fun n => by simpa using g n)
    exact ⟨n, by simpa using hn⟩
theorem classical_one : (∀ a : Nat → Bool, (∀ n, a n = false) ∨ ∃ n, true = a n) ↔ Omni :=
  ⟨fun h a => (h a).symm.imp (fun ⟨n, k⟩ => ⟨n, (Classical.em (a n = true)).elim id fun g => absurd k.symm g⟩) id,
   fun h a => (h a).symm.imp id fun ⟨n, k⟩ => ⟨n, k.symm⟩⟩
theorem with_binder (k : Nat) : (k = k → Omni) ↔ Omni := ⟨fun h => h rfl, fun h _ => h⟩
theorem no_side : True ↔ (1 = 1) := by simp
end Ex
