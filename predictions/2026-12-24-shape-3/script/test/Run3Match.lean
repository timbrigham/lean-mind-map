import Example
namespace Run3Match
def MP : Prop := ∀ a : Nat → Bool, ¬¬(∃ n, a n = true) → ∃ n, a n = true
theorem markov : Ex.MarkovPrinciple ↔ MP := by
  constructor
  · intro h a k; exact h a fun g => k fun ⟨n, hn⟩ => by simp [g n] at hn
  · intro h a k; exact h a fun g => k fun n => by
      cases e : a n with
      | true => exact absurd ⟨n, e⟩ g
      | false => rfl
end Run3Match
