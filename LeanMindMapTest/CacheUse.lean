import LeanMindMapTest.CacheJob

/-!
# The edge cache: used when the key matches, refused when it does not

This module imports exactly what the cache job imports (plus the job), so the job's entry for
`LeanMindMapTest.Regressions` has the current key. The invalidation control owed since
2026-12-13: the cached mining gives the same edges and the same price as live mining, and an
entry mined under other instantiation types or another per-step budget is refused, never used.
`LeanMindMapTest.CacheOther` covers other imports.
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
  unless (r1.splitOn "\nedge cache: 1 modules read from the cache").length > 1 do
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
  unless (t.splitOn "1 entries REFUSED").length > 1 do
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

end LeanMindMapTest.CacheUse
