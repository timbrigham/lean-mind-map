/-
Prediction run 3, step 3 of RULE.md: iffs between the listed constants of the source that are not
definitionally equal to one of the six principles, and the principle they match. They were proved from
the definitions in the script's `unmatched.json` alone. `LPO` and `MP` are copied from
`LeanMindMap/Principles.lean`.
-/
import Papers.arxiv_2304_07290.ConstructiveReversals
import PaperLib.Computability.ComputableAnalysis.BishopReal.Omniscience
import PaperLib.Logic.Constructive.Omniscience.BishopReal

namespace Run3Match

def LPO : Prop := ∀ a : Nat → Bool, (∃ n, a n = true) ∨ ∀ n, a n = false
def MP : Prop := ∀ a : Nat → Bool, ¬¬(∃ n, a n = true) → ∃ n, a n = true

theorem lpo : (∀ a : Nat → Bool, (∀ n, a n = false) ∨ ∃ n, a n = true) ↔ LPO :=
  ⟨fun h a => (h a).symm, fun h a => (h a).symm⟩

theorem not_forall_false {a : Nat → Bool} : (¬∀ n, a n = false) ↔ ¬¬∃ n, a n = true :=
  ⟨fun h g => h fun n => (Bool.eq_false_or_eq_true (a n)).elim (fun e => absurd ⟨n, e⟩ g) id,
   fun h g => h fun ⟨n, e⟩ => Bool.noConfusion ((g n).symm.trans e)⟩

theorem mp : (∀ a : Nat → Bool, (¬∀ n, a n = false) → ∃ n, a n = true) ↔ MP :=
  ⟨fun h a k => h a (not_forall_false.2 k), fun h a k => h a (not_forall_false.1 k)⟩

theorem constructiveLogic_lpo : PaperLib.ConstructiveLogic.LPO ↔ LPO := lpo
theorem bishopReal_lpo : PaperLib.BishopReal.LimitedPrincipleOfOmniscience ↔ LPO := lpo
theorem paper_lpo : Papers.arxiv_2304_07290.LPO ↔ LPO := lpo
theorem constructiveLogic_mp : PaperLib.ConstructiveLogic.MarkovPrinciple ↔ MP := mp
theorem bishopReal_mp : PaperLib.BishopReal.MarkovPrinciple ↔ MP := mp
theorem paper_mp : Papers.arxiv_2304_07290.MarkovPrinciple ↔ MP := mp

end Run3Match

#print axioms Run3Match.constructiveLogic_lpo
#print axioms Run3Match.bishopReal_lpo
#print axioms Run3Match.paper_lpo
#print axioms Run3Match.constructiveLogic_mp
#print axioms Run3Match.bishopReal_mp
#print axioms Run3Match.paper_mp
