import LeanMindMap
import PaperLib.Logic.Constructive.Omniscience.Principles

/-!
# Bridge: formal-papers (PaperLib) → LeanMindMap

Each theorem is an iff between a statement of a principle in google-deepmind/formal-papers'
`PaperLib` (at commit 6fbdced1be1cb1154052f19f5ca64052e32dc819) and the one in
`LeanMindMap/Principles.lean`. The miner reads them as ordinary edges, in both directions.

Built on Lean v4.36.0 against the import closure of
`PaperLib.Logic.Constructive.Omniscience.Principles` only (five PaperLib modules, copied unchanged
into a minimal project with Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842), not against
the whole formal-papers package.
-/

namespace LeanMindMapBridge.FormalPapers

theorem excludedMiddleProp_iff : PaperLib.ExcludedMiddleProp ↔ LeanMindMap.LEM := Iff.rfl

theorem weakExcludedMiddle_iff :
    PaperLib.ConstructiveLogic.WeakExcludedMiddle ↔ LeanMindMap.WLEM := Iff.rfl

/-- The project's propositional De Morgan law, through its own
`weakExcludedMiddle_iff_deMorganProp`. -/
theorem deMorganProp_iff : PaperLib.ConstructiveLogic.DeMorganProp ↔ LeanMindMap.WLEM :=
  PaperLib.ConstructiveLogic.weakExcludedMiddle_iff_deMorganProp.symm

/-- The project states the two disjuncts of LPO in the other order. -/
theorem lpo_iff : PaperLib.ConstructiveLogic.LPO ↔ LeanMindMap.LPO :=
  ⟨fun h a => (h a).symm, fun h a => (h a).symm⟩

theorem llpo_iff : PaperLib.ConstructiveLogic.LLPO ↔ LeanMindMap.LLPO := Iff.rfl

/-- A binary sequence is `false` everywhere exactly when it has no `true` term. -/
theorem forall_false_iff_not_exists_true (a : Nat → Bool) :
    (∀ n, a n = false) ↔ ¬ ∃ n, a n = true := by
  constructor
  · intro h ⟨n, hn⟩
    rw [h n] at hn
    exact Bool.noConfusion hn
  · intro h n
    cases hn : a n with
    | false => rfl
    | true => exact absurd ⟨n, hn⟩ h

/-- The project states Markov's principle with the premise `¬ ∀ n, a n = false`. -/
theorem markovPrinciple_iff : PaperLib.ConstructiveLogic.MarkovPrinciple ↔ LeanMindMap.MP := by
  simp only [PaperLib.ConstructiveLogic.MarkovPrinciple, LeanMindMap.MP,
    forall_false_iff_not_exists_true]

/-- Omniscience of `ℕ` (`PaperLib.IsOmniscient` at the instance `α := ℕ`, universe `0`) is LPO
with the roles of `true` and `false` exchanged. -/
theorem isOmniscient_nat_iff : PaperLib.IsOmniscient.{0} Nat ↔ LeanMindMap.LPO := by
  constructor
  · intro h a
    rcases h (fun n => !a n) with ⟨n, hn⟩ | hall
    · refine Or.inl ⟨n, ?_⟩
      cases ha : a n with
      | false => rw [ha] at hn; exact absurd hn (by decide)
      | true => rfl
    · refine Or.inr fun n => ?_
      have := hall n
      cases ha : a n with
      | false => rfl
      | true => rw [ha] at this; exact absurd this (by decide)
  · intro h p
    rcases h (fun n => !p n) with ⟨n, hn⟩ | hall
    · refine Or.inl ⟨n, ?_⟩
      cases hp : p n with
      | false => rfl
      | true => rw [hp] at hn; exact absurd hn (by decide)
    · refine Or.inr fun n => ?_
      have := hall n
      cases hp : p n with
      | false => rw [hp] at this; exact absurd this (by decide)
      | true => rfl

end LeanMindMapBridge.FormalPapers

#print axioms LeanMindMapBridge.FormalPapers.excludedMiddleProp_iff
#print axioms LeanMindMapBridge.FormalPapers.weakExcludedMiddle_iff
#print axioms LeanMindMapBridge.FormalPapers.deMorganProp_iff
#print axioms LeanMindMapBridge.FormalPapers.lpo_iff
#print axioms LeanMindMapBridge.FormalPapers.llpo_iff
#print axioms LeanMindMapBridge.FormalPapers.forall_false_iff_not_exists_true
#print axioms LeanMindMapBridge.FormalPapers.markovPrinciple_iff
#print axioms LeanMindMapBridge.FormalPapers.isOmniscient_nat_iff
