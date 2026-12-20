import LeanMindMap
import Mettapedia.Logic.ReverseMathematics.Omniscience
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Prices.TerminationPrice

/-!
# Bridge: MeTTapedia → LeanMindMap

Each theorem is an iff between a statement of a principle in zariuq/MeTTapedia (at commit
adf800a1698f7b77b2258f08e96b78fa3ba36ec1, `lean/mettapedia/`) and the one in
`LeanMindMap/Principles.lean`. The miner reads them as ordinary edges, in both directions.

The repository's lakefile needs local checkouts that are not in the repository, so this file was
built on Lean v4.36.0 in a minimal project holding only nine of its files, copied unchanged: the
import closure of `Mettapedia.Logic.ReverseMathematics.Omniscience` and
`…LogicOverTheStep.Prices.TerminationPrice` (`Logic/ReverseMathematics/{Omniscience, WeakKoenig,
Halting, RCA0Models, Systems, Syntax, TuringIdeal, RelativeComputability}` and
`TerminationPrice`), with Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace LeanMindMapBridge.MeTTapedia

open Mettapedia.Logic.ReverseMathematics

theorem lpo_iff : Omniscience.LPO ↔ LeanMindMap.LPO := Iff.rfl

theorem wlpo_iff : Omniscience.WLPO ↔ LeanMindMap.WLPO := Iff.rfl

theorem llpo_iff : Omniscience.LLPO ↔ LeanMindMap.LLPO := Iff.rfl

/-- The project states Markov's principle with the premise `¬ ∀ n, α n = false`; its own
`mp_iff_dne_exists` turns that into the `¬¬∃` form used here. -/
theorem mp_iff : Omniscience.MP ↔ LeanMindMap.MP := Omniscience.mp_iff_dne_exists

/-- The project's `initial` is our `initSeg` at `Bool`, by definition. -/
theorem fan_iff :
    Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Prices.TerminationPrice.FAN
      ↔ LeanMindMap.FanD := Iff.rfl

end LeanMindMapBridge.MeTTapedia

#print axioms LeanMindMapBridge.MeTTapedia.lpo_iff
#print axioms LeanMindMapBridge.MeTTapedia.wlpo_iff
#print axioms LeanMindMapBridge.MeTTapedia.llpo_iff
#print axioms LeanMindMapBridge.MeTTapedia.mp_iff
#print axioms LeanMindMapBridge.MeTTapedia.fan_iff
