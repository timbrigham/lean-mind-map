import LeanMindMapTest.CacheJob
import LeanMindMapTest.CacheJobTight

/-!
# The edge cache: used when the key matches, refused when it does not

This module imports exactly what the cache job imports (plus the job), so the job's entry for
`LeanMindMapTest.Regressions` has the current key. The invalidation control owed since
2026-12-13: the cached mining gives the same edges and the same price as live mining, and an
entry mined under other instantiation types or another per-step budget is refused, never used.
`LeanMindMapTest.CacheOther` covers other imports. Below: two entries for one module (the one
with the matching key is read), budget exhaustions carried from the job, and declarations and
local settings of this file that change mining (an instance, a local reducibility change)
refusing the entry.
-/

open Lean Meta LeanMindMap

namespace LeanMindMapTest.CacheUse

/-- What an edge says, for comparison. -/
def edgeKey (e : Edge) : Name × List Name × Array Expr × Expr × Nat × Option Expr × String :=
  (e.src, e.lps, e.hyps, e.concl, e.kind.idx, e.head?, e.note)

def scope : Array Name := #[`LeanMindMapTest.Regressions]

def expectCacheUsed : MetaM Unit := withPerStepBudgets do
  let types ← instanceTypes
  let (cached, cs) ← mineEdgesStats scope types
  unless cs.cachedModules == 1 && cs.refusedModules == 0 do
    throwError "cache not used: read {cs.cachedModules}, refused {cs.refusedModules}"
  let (live, ls) ← withOptions (mindmap.useCache.set · false) (mineEdgesStats scope types)
  unless ls.cachedModules == 0 do throwError "useCache false still read the cache"
  unless cached.map edgeKey == live.map edgeKey do
    throwError "cached edges differ from live mining: {cached.size} vs {live.size}"
  -- the shape keys stored by the job are the ones a price would compute
  let stored := cached.filter (·.conclKey?.isSome)
  unless stored.size ≥ 25 do throwError "only {stored.size} edges carry a stored shape key"
  for e in stored do
    unless e.conclKey? == some (← shapeKeySafe e.concl e.lps) do
      throwError "stored shape key of {e.src} differs from the computed one"
  unless cs.instantiated == ls.instantiated && cs.inspected == ls.inspected && cs.instantiated > 0 do
    throwError "stats differ: {repr cs} vs {repr ls}"
  -- the same price, report line for report line, apart from the cache line itself
  let r1 ← (← (← priceOf ``LeanMindMapTest.Regressions.typeParamImplication scope).render).toString
  let r2 ← withOptions (mindmap.useCache.set · false) do
    (← (← priceOf ``LeanMindMapTest.Regressions.typeParamImplication scope).render).toString
  let strip (t : String) := (t.splitOn "\n").filter (!·.startsWith "edge cache: ")
  unless strip r1 == strip r2 do throwError "price differs with the cache:\n{r1}\n---\n{r2}"
  unless (r1.splitOn "\nedge cache: 1 module read from the cache").length > 1 do
    throwError "the report does not say the cache was read:\n{r1}"
  logInfo m!"PASS cache used: {cached.size} edges ({cs.instantiated} instantiated) identical to \
    live mining; price identical apart from the cache line"

#eval expectCacheUsed

def expectRefused (what : String) (types : Array Expr) (opts : Options → Options) :
    MetaM Unit := withPerStepBudgets do
  let (es, st) ← withOptions opts (mineEdgesStats scope types)
  unless st.cachedModules == 0 && st.refusedModules == 1 do
    throwError "{what}: expected refused, got read {st.cachedModules}, refused {st.refusedModules}"
  let (live, _) ← withOptions (fun o => mindmap.useCache.set (opts o) false) (mineEdgesStats scope types)
  unless es.map edgeKey == live.map edgeKey do throwError "{what}: refused entry not mined live"

#eval do
  let types ← instanceTypes
  expectRefused "other instantiation types" (types.push (mkConst ``Int)) id
  expectRefused "another per-step budget" types (mindmap.matchHeartbeats.set · 1234)
  let t ← withOptions (mindmap.matchHeartbeats.set · 1234) do
    (← (← priceOf ``LeanMindMapTest.Regressions.typeParamImplication scope).render).toString
  unless (t.splitOn "1 entry REFUSED").length > 1 do
    throwError "a refused entry is not reported:\n{t}"
  logInfo "PASS cache refused: other instantiation types, another budget; mined live and reported"

-- `sortEdges` gives exactly the order of sorting with `Edge.lt`, which the reported chains
-- depend on.
#eval show MetaM Unit from withPerStepBudgets do
  let es ← mineEdges #[] (← instanceTypes)
  let rev := es.reverse
  unless (sortEdges rev).map edgeKey == (rev.qsort Edge.lt).map edgeKey do
    throwError "sortEdges and Edge.lt disagree"
  logInfo m!"PASS sortEdges: same order as Edge.lt on {es.size} edges"


/-- The live and cached runs under one budget: same edges, and the same budget exhaustions
counted (theorems, instance syntheses, shape keys). -/
def timeoutCounts : MetaM (Nat × Nat × Nat) :=
  return (← mineTimeoutStats.get, ← instTimeoutStats.get, ← keyTimeoutStats.get)

#eval show MetaM Unit from withOptions (mindmap.matchHeartbeats.set · 1) do withPerStepBudgets do
  let types ← instanceTypes
  let c0 ← timeoutCounts
  let (cached, cs) ← mineEdgesStats scope types
  let c1 ← timeoutCounts
  unless cs.cachedModules == 1 && cs.refusedModules == 0 do
    throwError "tight budget: cache not used: read {cs.cachedModules}, refused {cs.refusedModules}"
  let (live, _) ← withOptions (mindmap.useCache.set · false) (mineEdgesStats scope types)
  let c2 ← timeoutCounts
  unless cached.map edgeKey == live.map edgeKey do
    throwError "tight budget: cached edges differ from live mining: {cached.size} vs {live.size}"
  let d1 := (c1.1 - c0.1, c1.2.1 - c0.2.1, c1.2.2 - c0.2.2)
  let d2 := (c2.1 - c1.1, c2.2.1 - c1.2.1, c2.2.2 - c1.2.2)
  unless d1 == d2 && d1.1 > 0 do
    throwError "tight budget: exhaustions differ (theorems, syntheses, keys): cached {d1}, live {d2}"
  logInfo m!"PASS cache, two entries for one module: the matching one read; {d1.1} theorems \
    exhausted the budget in the job and are counted as in live mining"

def expectRefusedHere (what : String) : MetaM Unit := withPerStepBudgets do
  expectRefused what (← instanceTypes) id
  logInfo m!"PASS cache refused: {what}; mined live"


-- an option set explicitly to its default value is the same context
set_option mindmap.matchHeartbeats 20000 in
#eval show MetaM Unit from withPerStepBudgets do
  let (_, st) ← mineEdgesStats scope (← instanceTypes)
  unless st.cachedModules == 1 do throwError "an option set to its default refused the cache"
  logInfo "PASS cache read with an option set explicitly to its default"

section
attribute [local irreducible] Function.comp
#eval expectRefusedHere "a local reducibility change"
end

-- control: once the section is closed, the entry is read again
#eval show MetaM Unit from withPerStepBudgets do
  let (_, st) ← mineEdgesStats scope (← instanceTypes)
  unless st.cachedModules == 1 do throwError "control: the cache is not read after the section"
  logInfo "PASS cache read again once the local change is out of scope"

/-- An instance declared in the price file itself can make an imported theorem instantiate (it
stays for the rest of this file, so this test comes last). -/
instance localTestInst : Inhabited (Nat → Bool → Nat) := ⟨fun n _ => n⟩
#eval expectRefusedHere "an instance declared in this file"

end LeanMindMapTest.CacheUse
