import LeanMindMap
import LeanMindMapTest.Price

/-!
# Regressions from the `Mathlib.Order` golden slice

Each test is named after what the slice run hit (see `golden/MathlibOrder.golden`). They need no
Mathlib: each reproduces the SHAPE of the slice case with core Lean only.

The first slice run hit no crash, no budget exhaustion and no index mismatch. With type
instantiation on, the slice CRASHED once on the global heartbeat limit and then exhausted the
per-theorem budget on three theorems; both are locked below. Earlier it hit MISSES:
statements of the slice that imply excluded middle by a short choice-free argument, reported with
a search-null floor because no such implication is a declaration in the library. The tool is not
wrong to report a null there (it never derives an implication by itself), so the tests lock both
halves: null while the implication is absent, located (and kernel-checked) once it is present.
-/

open Lean Meta LeanMindMap

namespace LeanMindMapTest.Regressions

universe u

/-- Shape of `WellFounded.has_min` (`Mathlib.Order.WellFounded`), with a predicate for the set. -/
def HasMinCore : Prop :=
  ∀ {α : Type u} {r : α → α → Prop}, WellFounded r →
    ∀ s : α → Prop, (∃ x, s x) → ∃ a, s a ∧ ∀ x, s x → ¬ r x a

/-- Throw unless the floor of `n` has exactly the labels `floor` (kernel-checked answers). -/
def expectFloor (n : Name) (floor : List String) : MetaM Unit := do
  let r ← priceOf n
  unless r.floorLabels.toList == floor do
    throwError "{n}: floor {r.floorLabels}, expected {floor}"
  logInfo m!"PASS {n}: floor {r.floorLabels}"

-- regression_miss_hasMin_before: no implication to a principle is declared yet, so the floor is
-- a search null (the miss as the slice reported it).
#eval expectFloor ``HasMinCore []

/-- The minimum of `{n | (n = 0 ∧ p) ∨ n = 1}` decides `p`. -/
theorem lem_of_hasMinCore (H : HasMinCore.{0}) : LEM := by
  intro p
  obtain ⟨m, hm, hmin⟩ := H Nat.lt_wfRel.wf (fun n => (n = 0 ∧ p) ∨ n = 1) ⟨1, Or.inr rfl⟩
  cases hm with
  | inl h => exact Or.inl h.2
  | inr h =>
    subst h
    exact Or.inr fun hp => hmin 0 (Or.inl ⟨rfl, hp⟩) Nat.zero_lt_one

/-- regression_miss_hasMin_after: with the reduction declared, the floor reaches LEM through the
universe-`0` instance, and the specialization is recorded. -/
def expectHasMinAfter : MetaM Unit := do
  let r ← priceOf ``HasMinCore
  let some a := r.floor.find? (·.label == "LEM") | throwError "LEM not in floor {r.floorLabels}"
  unless a.term?.isSome do throwError "LEM chain failed its kernel check"
  unless a.spec.map (·.2) == [Level.zero] do throwError "specialization not recorded: {a.spec.map (·.2)}"
  unless r.exact.isEmpty do throwError "exact should be empty (no upper edge declared): {r.exact}"
  logInfo m!"PASS regression_miss_hasMin_after: floor {r.floorLabels}"

#eval expectHasMinAfter

/-- regression_typeParam_instantiated: in the first slice run, none of 18,490 theorems gave a
single-hypothesis edge, because a theorem that first quantifies over a type has no split into
closed hypotheses. As stated it still gives only its outright edge; instantiated at the
principles' types it gives a single-hypothesis edge per instance, labelled with the instance. -/
theorem typeParamImplication {α : Type} (h : ∀ a b : α, a = b) (a b : α) : b = a := (h a b).symm

def expectTypeParamInstantiated : MetaM Unit := do
  let asStated := (← mineEdges).filter (·.src == ``typeParamImplication)
  unless asStated.size == 1 && asStated[0]!.hyps.isEmpty do
    throwError "typeParamImplication as stated: expected one outright edge, got {asStated.size}"
  let inst := (← mineEdges #[] (← instanceTypes)).filter fun ed =>
    ed.src == ``typeParamImplication && ed.note == "α := Bool" && ed.hyps.size == 1
  unless inst.size == 1 do throwError "no single-hypothesis edge at α := Bool ({inst.size})"
  unless (← edgeStatus inst[0]!).1 do throwError "the Bool instance should be within the base"
  logInfo m!"PASS regression_typeParam_instantiated: {edgeLabel inst[0]!}"

#eval expectTypeParamInstantiated

/-- regression_mathlibWide_instantiation: a price scoped to all of Mathlib mined for more than
10 minutes without output (measured 2026-12-18: 99% of mining time was instantiating mined
theorems, about 9 ms a theorem over 163,248). Above `mindmap.instantiateMinedMax` theorems in
scope, mined theorems are mined as stated only, and the text report, its summary line and the
JSON all say so. The limit is set to 1 here to reproduce that over the test's own scope. -/
def expectInstLimit : MetaM Unit := do
  let skipped ← withOptions (mindmap.instantiateMinedMax.set · 1) do
    let (es, ms) ← mineEdgesStats #[] (← instanceTypes)
    unless ms.instSkipped.isSome do throwError "limit 1: instantiation not reported as skipped"
    unless ms.instantiated == 0 do throwError "limit 1: {ms.instantiated} instantiated edges"
    if es.any (·.note == "α := Bool") then throwError "limit 1: an instantiated edge survived"
    let r ← priceOf ``DecEqAll
    let t ← (← r.render).toString
    let last := (t.splitOn "\n").getLast!
    unless last.startsWith "summary: " && (last.splitOn "mined theorems NOT instantiated").length > 1 do
      throwError "limit 1: summary does not say so: {last}"
    unless (t.splitOn "WARNING: mined theorems NOT instantiated").length > 1 do
      throwError "limit 1: no warning in the report"
    let j := (← r.json).compress
    unless (j.splitOn "\"mined_instantiation_skipped\"").length > 1 do
      throwError "limit 1: JSON has no mined_instantiation_skipped warning"
    -- the graph JSON and the slice header say so too
    let g := (← principleGraphJson).compress
    unless (g.splitOn "\"mined_instantiation_skipped\"").length > 1 do
      throwError "limit 1: graph JSON has no mined_instantiation_skipped warning"
    let sl ← sliceReport #[]
    unless sl.any (fun l => (l.splitOn "mined theorems NOT instantiated").length > 1) do
      throwError "limit 1: the slice header does not say so"
    -- the priced statement itself is still instantiated: its Prop instance reaches LEM
    unless r.floorLabels.contains "LEM" do
      throwError "limit 1: the statement's own instantiation was lost: floor {r.floorLabels}"
    return ms.instSkipped
  -- control: at the default limit (set explicitly, so the control does not depend on the default
  -- or on the test scope's size) the test scope is instantiated and nothing is said
  withOptions (mindmap.instantiateMinedMax.set · 20000) do
  let (_, ms) ← mineEdgesStats #[] (← instanceTypes)
  unless ms.instSkipped.isNone && ms.instantiated > 0 do
    throwError "default limit: expected instantiation, got {ms.instantiated}, {repr ms.instSkipped}"
  let r ← priceOf ``DecEqAll
  if ((← (← r.render).toString).splitOn "NOT instantiated").length > 1 then
    throwError "default limit: report claims a skip"
  if (((← principleGraphJson).compress).splitOn "mined_instantiation_skipped").length > 1 then
    throwError "default limit: graph JSON claims a skip"
  logInfo m!"PASS regression_mathlibWide_instantiation: limit 1 skipped {repr skipped}, said so in \
    the warning, the summary and the JSON, and kept the statement's own instances; default limit \
    instantiated {ms.instantiated} edges and said nothing"

#eval expectInstLimit

/-- regression_slice_commandHeartbeats: the first slice run with instantiation on CRASHED with
"(deterministic) timeout at `isDefEq`, maximum number of heartbeats (200000)": every per-step
budget was respected, but their sum over 18,490 theorems ran into the global limit of the one
command and aborted the whole report. A tool query now runs without the global limit and only
under per-step budgets. Locked by pricing under a global limit far too small for the query. -/
def expectNoGlobalHeartbeatCrash : MetaM Unit := do
  let tiny {α : Type} (x : MetaM α) : MetaM α := withTheReader Core.Context
    (fun c => { c with toCold := { c.toCold with maxHeartbeats := 1 } }) x
  -- control: the same mining under the tiny global limit, without the wrapper, must abort
  let failed ← tryCatchRuntimeEx
    (tiny do let _ ← mineEdges #[] (← instanceTypes); Core.checkMaxHeartbeats "control"; pure false)
    (fun _ => pure true)
  unless failed do throwError "control did not fail: the test would not detect the crash"
  let r ← tiny (priceOf ``HasMinCore)
  unless r.floorLabels.contains "LEM" do throwError "floor {r.floorLabels}"
  logInfo m!"PASS regression_slice_commandHeartbeats: unwrapped control aborts; priced under \
    maxHeartbeats 1 (thousand)"

#eval expectNoGlobalHeartbeatCrash

-- regression_slice_mineBudget: with instantiation on, mining three Mathlib theorems
-- (`Filter.EventuallyEq.const_smul`, `Filter.EventuallyEq.smul`, `Filter.mulActionFilter.eq_1`)
-- exhausted the per-theorem budget. Each such theorem must be skipped, counted and NAMED in the
-- report, and mining must go on. Mathlib is not a test dependency, so the case is reproduced
-- here by shrinking the budget until a local theorem exhausts it.
def expectMineBudgetNamed : MetaM Unit := do
  let names0 := (← mineTimeoutNames.get).size
  let count0 ← mineTimeoutStats.get
  let lowBudget {α : Type} (x : MetaM α) : MetaM α := withTheReader Core.Context (fun c =>
    { c with toCold := { c.toCold with
      options := mindmap.matchHeartbeats.set c.toCold.options 1 } }) x
  let _ ← lowBudget (withPerStepBudgets
    (mineEdges #[`LeanMindMapTest.Regressions] (← instanceTypes)))
  let names := (← mineTimeoutNames.get).extract names0
  unless names.size > 0 do throwError "no theorem exhausted the shrunk budget: the test is vacuous"
  unless names.size == (← mineTimeoutStats.get) - count0 do throwError "count and names disagree"
  -- control: at the default budget the same theorems are mined
  let _ ← withPerStepBudgets (mineEdges #[`LeanMindMapTest.Regressions] (← instanceTypes))
  unless (← mineTimeoutNames.get).size == names0 + names.size do
    throwError "at the default budget a theorem still exhausted it"
  logInfo m!"PASS regression_slice_mineBudget: {names.size} theorems skipped and named at budget 1"

#eval expectMineBudgetNamed

/-- regression_slice_footprintSplit: the slice split its witnesses by footprint (9,305 within the
base, 9,168 using `Classical.choice`). A theorem proved by `Classical.em` must be counted outside
the base and one proved by `rfl` inside it. -/
theorem viaEm (p : Prop) : p ∨ ¬p := Classical.em p
theorem viaRfl : (2 : Nat) + 2 = 4 := rfl

def expectFootprintSplit : MetaM Unit := do
  let (a, _) ← witnessStatus ``viaEm
  let (b, _) ← witnessStatus ``viaRfl
  unless !a && b do throwError "footprint split wrong: viaEm usable {a}, viaRfl usable {b}"
  logInfo m!"PASS regression_slice_footprintSplit"

#eval expectFootprintSplit

/-- regression_universeLink: a universe-polymorphic statement proved equivalent to LEM came out
"the two directions specialize the statement's universes differently" (found 2026-12-21 on
Mathlib's `Set.empty_ssubset` and on a ZeroParadox `_all_iff_em` row). Unification had only linked
the statement's universe to another unassigned metavariable, in one direction and not the other.
Both statements below must come out exact LEM, with no specialization note. -/
def polyEM : Prop := ∀ (_ : Type u) (p : Prop), p ∨ ¬p
theorem polyEM_iff_lem : polyEM.{u} ↔ LEM := ⟨fun h p => h PUnit p, fun h _ p => h p⟩
def polyEM2 : Prop := ∀ {α : Type u} (_ : α → Prop) (p : Prop), p ∨ ¬p
theorem lem_of_polyEM2 (h : polyEM2.{u}) : LEM := fun p => h (fun (_ : PUnit) => True) p
theorem polyEM2_of_lem (h : LEM) : polyEM2.{u} := fun _ p => h p

def expectUniverseLink : MetaM Unit := do
  for n in [``polyEM, ``polyEM2] do
    let r ← priceOf n
    unless r.exact.contains "LEM" do
      throwError "{n}: exact {r.exact}; notes {r.exactNotes}"
    unless r.exactNotes.isEmpty do throwError "{n}: unexpected notes {r.exactNotes}"
  logInfo m!"PASS regression_universeLink"

#eval expectUniverseLink

end LeanMindMapTest.Regressions
