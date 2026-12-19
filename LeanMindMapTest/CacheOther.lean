import LeanMindMapTest.CacheJob
import LeanMindMapTest.Carrier

/-!
# The edge cache refuses an entry mined with other imports

This module imports one module more than the cache job did, so an instance from it could have
made a theorem instantiate that did not in the job: the job's entry must be refused and the
module mined live.
-/

open Lean Meta LeanMindMap

#eval show MetaM Unit from withPerStepBudgets do
  let (_, st) ← mineEdgesStats #[`LeanMindMapTest.Regressions] (← instanceTypes)
  unless st.cachedModules == 0 && st.refusedModules == 1 do
    throwError "other imports: expected refused, got read {st.cachedModules}, refused {st.refusedModules}"
  logInfo "PASS cache refused: other imports"
