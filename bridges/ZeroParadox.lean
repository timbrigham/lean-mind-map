import LeanMindMap
import ZeroParadox.Category.ChoiceCalibration
import ZeroParadox.Category.ChoicePerCarrier
import ZeroParadox.Category.ExcludedMiddleBridge
import ZeroParadox.Computability.ArrivalRungs

/-!
# Bridge: ZeroParadox → LeanMindMap

Each theorem is an iff between that project's statement of a principle and the one in
`LeanMindMap/Principles.lean`. The miner reads them as ordinary edges, in both directions.
-/

namespace LeanMindMapBridge.ZeroParadox

theorem excludedMiddle_iff : _root_.ZeroParadox.ExcludedMiddle ↔ LeanMindMap.LEM := Iff.rfl

theorem weakExcludedMiddle_iff :
    _root_.ZeroParadox.WeakExcludedMiddle ↔ LeanMindMap.WLEM := Iff.rfl

theorem lpo_iff : _root_.ZeroParadox.LPO ↔ LeanMindMap.LPO := Iff.rfl

theorem wlpo_iff : _root_.ZeroParadox.WLPO ↔ LeanMindMap.WLPO := Iff.rfl

theorem llpo_iff : _root_.ZeroParadox.LLPO ↔ LeanMindMap.LLPO := Iff.rfl

theorem markovPrinciple_iff : _root_.ZeroParadox.MarkovPrinciple ↔ LeanMindMap.MP := Iff.rfl

/-- The two prefix functions agree: the project's builds the list by appending, ours maps over
`List.range`. -/
theorem seqPrefix_eq_initSeg {β : Type} (a : Nat → β) :
    ∀ n, _root_.ZeroParadox.seqPrefix a n = LeanMindMap.initSeg a n
  | 0 => rfl
  | n + 1 => by
    rw [_root_.ZeroParadox.seqPrefix, seqPrefix_eq_initSeg a n]
    simp [LeanMindMap.initSeg, List.range_succ]

theorem ftd_iff : _root_.ZeroParadox.FTD ↔ LeanMindMap.FanD := by
  simp only [_root_.ZeroParadox.FTD, LeanMindMap.FanD, seqPrefix_eq_initSeg]

theorem bid_iff : _root_.ZeroParadox.BID ↔ LeanMindMap.BarInductionD := by
  simp only [_root_.ZeroParadox.BID, _root_.ZeroParadox.BarInduction,
    LeanMindMap.BarInductionD, seqPrefix_eq_initSeg]

/-- The project's choice fragment and `ChoiceBool` have the same body. -/
theorem choiceFragment_iff : _root_.ZeroParadox.ChoiceFragment ↔ LeanMindMap.ChoiceBool := Iff.rfl

/-- Unique choice into `Bool`, truncated (`UCAt Bool`), is the functional-relation form; the
project's `ucAt_iff_frr` at `Bool` states exactly this, up to unfolding `∃!`. -/
theorem ucAt_bool_iff : _root_.ZeroParadox.PerCarrier.UCAt Bool ↔ LeanMindMap.UniqueChoiceBool :=
  _root_.ZeroParadox.PerCarrier.ucAt_iff_frr Bool

end LeanMindMapBridge.ZeroParadox

#print axioms LeanMindMapBridge.ZeroParadox.excludedMiddle_iff
#print axioms LeanMindMapBridge.ZeroParadox.weakExcludedMiddle_iff
#print axioms LeanMindMapBridge.ZeroParadox.lpo_iff
#print axioms LeanMindMapBridge.ZeroParadox.wlpo_iff
#print axioms LeanMindMapBridge.ZeroParadox.llpo_iff
#print axioms LeanMindMapBridge.ZeroParadox.markovPrinciple_iff
#print axioms LeanMindMapBridge.ZeroParadox.seqPrefix_eq_initSeg
#print axioms LeanMindMapBridge.ZeroParadox.ftd_iff
#print axioms LeanMindMapBridge.ZeroParadox.bid_iff
#print axioms LeanMindMapBridge.ZeroParadox.choiceFragment_iff
#print axioms LeanMindMapBridge.ZeroParadox.ucAt_bool_iff
