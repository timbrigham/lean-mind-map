import Lean

/-!
# The miner

Reads every theorem in scope as one or more implication edges `H₁ → … → Hₖ → C`, where the `Hᵢ`
are hypotheses that no later part of the statement depends on. An `Iff` conclusion contributes
an edge in each direction. Edges carry the name of the theorem that witnesses them.

Also holds the registry of principles (built-in ones are added in `LeanMindMap.Price`, users add
their own with `mindmap_principle`) and the search options.
-/

open Lean Meta

namespace LeanMindMap

/-- How an edge's witness is applied to its hypotheses. -/
inductive EdgeKind where
  /-- `thm h₁ … hₖ : C`. -/
  | apply
  /-- `Iff.mp (thm h₁ … hₖ₋₁) hₖ`. -/
  | iffMp
  /-- `Iff.mpr (thm h₁ … hₖ₋₁) hₖ`. -/
  | iffMpr
  deriving Inhabited, BEq, Repr

/-- One implication mined from one theorem. `hyps` and `concl` are closed terms over the level
parameters `lps` of the witness theorem `src`. -/
structure Edge where
  src : Name
  lps : List Name
  hyps : Array Expr
  concl : Expr
  kind : EdgeKind := .apply
  /-- The witness term the hypotheses are applied to, over `lps`, when it is not the bare
  constant `src`: the theorem applied to the types and instances it was instantiated at, or (for
  an instantiation step of a searched statement) `fun h => h T …`. -/
  head? : Option Expr := none
  /-- The instantiation, e.g. `α := Nat`; empty for an edge read off a theorem as stated. -/
  note : String := ""
  /-- The shape key of `concl`, when it was computed in advance (by a cache job). It depends only
  on the edge and the environment, which a cache entry's key fixes. -/
  conclKey? : Option String := none
  deriving Inhabited

/-- The `src` of an edge that instantiates a searched statement (no theorem witnesses it; the
witness is `fun h => h T …`). -/
def instantiateStep : Name := `LeanMindMap.«instantiated»

/-- The witness term of an edge at universe levels `us` for its `lps`. -/
def Edge.headTerm (ed : Edge) (us : List Level) : Expr :=
  match ed.head? with
  | some h => h.instantiateLevelParams ed.lps us
  | none => mkConst ed.src us

def EdgeKind.idx : EdgeKind → Nat
  | .apply => 0
  | .iffMp => 1
  | .iffMpr => 2

/-- A total order on the edges of distinct splits: by witness name, then kind, then arity, then
instantiation. -/
def Edge.lt (a b : Edge) : Bool :=
  let sa := a.src.toString
  let sb := b.src.toString
  if sa != sb then sa < sb
  else if a.kind.idx != b.kind.idx then a.kind.idx < b.kind.idx
  else if a.hyps.size != b.hyps.size then a.hyps.size < b.hyps.size
  else a.note < b.note

/-- `Edge.lt` for two edges of the same witness: the rest of its comparison. -/
def Edge.ltSame (a b : Edge) : Bool :=
  if a.kind.idx != b.kind.idx then a.kind.idx < b.kind.idx
  else if a.hyps.size != b.hyps.size then a.hyps.size < b.hyps.size
  else a.note < b.note

/-- `es` sorted by `Edge.lt`, without its cost on large inputs. Mining emits a theorem's edges
together, so `es` falls into runs of one witness; the runs are sorted by the witness's name
(runs of the same name, if any, are joined), and each run by `Edge.ltSame`, which a cache job
has already done (a linear check skips it). The same order as sorting with `Edge.lt` (tested).
Measured 2026-12-18 on 1.7 million edges from a Mathlib edge cache: sorting with `Edge.lt`
directly took 39 s (two name-to-string conversions per comparison); strings computed once,
15 s; ranks through hash maps and a sort per theorem, 6.9 s. -/
def sortEdges (es : Array Edge) : Array Edge := Id.run do
  let mut runs : Array (String × Nat × Nat) := #[]
  let mut i := 0
  while i < es.size do
    let n := es[i]!.src
    let mut j := i + 1
    while j < es.size && es[j]!.src == n do j := j + 1
    runs := runs.push (n.toString, i, j)
    i := j
  let byName := runs.qsort (·.1 < ·.1)
  let mut out : Array Edge := Array.mkEmpty es.size
  let mut r := 0
  while r < byName.size do
    let (nm, a, b) := byName[r]!
    let mut grp := es.extract a b
    let mut q := r + 1
    while q < byName.size && byName[q]!.1 == nm do
      grp := grp ++ es.extract byName[q]!.2.1 byName[q]!.2.2
      q := q + 1
    let mut sorted := true
    for k in [1:grp.size] do
      if Edge.ltSame grp[k]! grp[k-1]! then sorted := false; break
    out := out ++ (if sorted then grp else grp.qsort Edge.ltSame)
    r := q
  return out

register_option mindmap.maxDepth : Nat := {
  defValue := 6
  descr := "LeanMindMap: the longest chain of implications searched, in edges" }

register_option mindmap.maxNodes : Nat := {
  defValue := 200
  descr := "LeanMindMap: the most distinct statements visited by one search direction" }

/-- User-registered principles: `(label, declaration)`. -/
initialize principleExt : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- `n` with its noun: `1 module`, `2 modules`. -/
def countWord (n : Nat) (one : String) (many : String := one ++ "s") : String :=
  s!"{n} {if n == 1 then one else many}"

/-- The module a constant comes from; `none` for the module being elaborated. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Module roots that are never mined unless asked for by prefix: the toolchain itself. -/
def toolchainRoots : List Name := [`Init, `Lean, `Std, `Lake]

/-- The tool's own modules that are always mined: the principles, the arrows between them, and
the fan family (`LeanMindMap.Fan`).
The rest of `LeanMindMap` is the tool's implementation, and is never mined. -/
def alwaysMined : List Name := [`LeanMindMap.Principles, `LeanMindMap.Arrows, `LeanMindMap.Fan]

/-- Whether module `m` (or the current module, `none`) is in scope. The current module and
`alwaysMined` are always in scope. With no prefixes, every module outside the toolchain and the
tool's implementation is in scope; otherwise exactly the modules named by one of the prefixes. -/
def moduleInScope (prefixes : Array Name) : Option Name → Bool
  | none => true
  | some m =>
    alwaysMined.contains m ||
      (if prefixes.isEmpty then
         !toolchainRoots.contains m.getRoot && !Name.isPrefixOf `LeanMindMap m
       else prefixes.any (·.isPrefixOf m))

/-- Whether constant `n` is in the mining scope (see `moduleInScope`). -/
def inScope (env : Environment) (prefixes : Array Name) (n : Name) : Bool :=
  moduleInScope prefixes (moduleOf? env n)

register_option mindmap.matchHeartbeats : Nat := {
  defValue := 20000
  descr := "LeanMindMap: heartbeat budget (in thousands, like maxHeartbeats) for ONE statement \
    match or shape key. A match that exhausts it is counted and reported, never hidden" }

register_option mindmap.index : Bool := {
  defValue := true
  descr := "LeanMindMap: pre-filter candidate edges by shape key before definitional matching \
    (false: try every edge, the reference path)" }

/-- Statement matches that exhausted their budget. Each one may hide a true match. -/
initialize timeoutStats : IO.Ref Nat ← IO.mkRef 0
/-- Shape keys that exhausted their budget. Each falls back to the wildcard, which hides nothing. -/
initialize keyTimeoutStats : IO.Ref Nat ← IO.mkRef 0

/-- Run `x` under its own heartbeat budget. Exhausting it gives `none` and bumps `counter`; it does
not abort the whole report. Interrupts and ordinary errors propagate. -/
def withBudget {α : Type} (counter : IO.Ref Nat) (x : MetaM α) : MetaM (Option α) := do
  let hb := mindmap.matchHeartbeats.get (← getOptions)
  tryCatchRuntimeEx
    (withCurrHeartbeats <|
      withTheReader Core.Context
        (fun c => { c with toCold := { c.toCold with maxHeartbeats := hb * 1000 } })
        (some <$> x))
    (fun ex => do
      if ex.isRuntime && !ex.isInterrupt then
        counter.modify (· + 1)
        return none
      throw ex)


/-- Every split of a statement `ty` (over level parameters `lps`) into non-dependent hypotheses and
a conclusion, as edges witnessed by `src` (or by `head?` applied to the hypotheses). -/
def splitEdges (n : Name) (lps : List Name) (ty : Expr) (head? : Option Expr := none)
    (note : String := "") : MetaM (Array Edge) :=
  forallTelescope ty fun xs body => do
    let mut acc : Array Edge := #[]
    for k in [0:xs.size + 1] do
      let pre := xs.extract 0 k
      let rest := xs.extract k xs.size
      let concl ← mkForallFVars rest body
      let isPre (f : FVarId) := pre.any (·.fvarId! == f)
      if concl.hasAnyFVar isPre then continue
      let mut ok := true
      let mut hs : Array Expr := #[]
      for x in pre do
        let t ← inferType x
        -- a binder over a type is not a hypothesis; data hypotheses (a function into `Bool`,
        -- a subtype) are kept, since they can be supplied as arguments
        if t.hasAnyFVar isPre || t.isSort then ok := false; break
        hs := hs.push t
      unless ok do continue
      acc := acc.push { src := n, lps, hyps := hs, concl, head?, note }
      if k == xs.size then
        if let some (a, b) := body.iff? then
          unless a.hasAnyFVar isPre || b.hasAnyFVar isPre do
            acc := acc.push
              { src := n, lps, hyps := hs.push a, concl := b, kind := .iffMp, head?, note }
            acc := acc.push
              { src := n, lps, hyps := hs.push b, concl := a, kind := .iffMpr, head?, note }
    return acc

/-- Every split of one theorem's statement, as stated. -/
def edgesOf (n : Name) (ci : ConstantInfo) : MetaM (Array Edge) :=
  splitEdges n ci.levelParams ci.type

/-! ## Instantiation at concrete types

A theorem that first quantifies over a type, `∀ {α : Type u} [inst : C α], …`, has no split into
closed hypotheses. It is instantiated ON DEMAND at the types the principles mention (`Prop`,
`Bool`, `Nat`, `Nat → Bool`, and the closed types in the registered principles' statements), with
its instance arguments synthesized. Each instance is a separate edge, labelled with its
instantiation; an answer through it holds for that instance only. Its witness is the theorem
applied to the types and instances, and the base-axiom rule applies to that whole term (an
instance can use `Classical.choice` even when the theorem does not). -/

register_option mindmap.instantiate : Bool := {
  defValue := true
  descr := "LeanMindMap: instantiate type-quantified theorems and statements at the principles' \
    types (Prop, Bool, Nat, Nat → Bool, and those in registered principles)" }

/-- Instance syntheses that exhausted their budget during instantiation. -/
initialize instTimeoutStats : IO.Ref Nat ← IO.mkRef 0
/-- Theorems whose mining (as stated and instantiated) exhausted its budget; they give no edge. -/
initialize mineTimeoutStats : IO.Ref Nat ← IO.mkRef 0
/-- Their names, so a report can list them. -/
initialize mineTimeoutNames : IO.Ref (Array Name) ← IO.mkRef #[]

/-- Run a whole tool command without the global heartbeat limit. Every unit of work inside it
(one theorem mined, one match, one shape key, one synthesis) runs under its own budget, which is
counted and reported when exhausted. Under the global limit, the sum over a large library
aborted the command (regression_slice_commandHeartbeats). -/
def withPerStepBudgets {α : Type} (x : MetaM α) : MetaM α :=
  withTheReader Core.Context
    (fun c => { c with toCold := { c.toCold with maxHeartbeats := 0 } }) x

/-- One instantiation of the leading type binders of a statement. -/
structure Inst where
  /-- Values of the statement's original level parameters, over `lps`. -/
  levels : List Level
  /-- Level parameters still free in the instance. -/
  lps : List Name
  /-- The types and instance arguments supplied, in binder order. -/
  args : Array Expr
  /-- The statement that remains. -/
  ty : Expr
  /-- E.g. `α := Nat`. -/
  note : String
  deriving Inhabited

/-- The instantiations of the LEADING type binders of `ty` (at most three of them, interleaved
instance binders synthesized) at each of `types`, up to `maxInst` combinations. A binder over
propositions (`p : Prop`) is never instantiated: no candidate type has type `Prop`. -/
def leadingInstances (ty : Expr) (lps : List Name) (types : Array Expr) (maxInst : Nat := 32) :
    MetaM (Array Inst) := withNewMCtxDepth do
  let us ← mkFreshLevelMVars lps.length
  let out ← IO.mkRef (#[] : Array Inst)
  let finish (t : Expr) (args : Array Expr) (notes : Array String) : MetaM Unit := do
    let t ← instantiateMVars t
    let args ← args.mapM instantiateMVars
    -- an unconstrained level stays a parameter; any other leftover level metavariable becomes 0
    let mut free : List Name := []
    let mut subst : List (LMVarId × Name) := []
    for (u, p) in us.zip lps do
      if !(← isLevelMVarAssigned u.mvarId!) then
        free := free ++ [p]
        subst := subst ++ [(u.mvarId!, p)]
    let fix (e : Expr) : Expr := e.replaceLevel fun l => match l with
      | .mvar m => some ((subst.lookup m).map Level.param |>.getD .zero)
      | _ => none
    let levels ← us.mapM fun u => do
      return (fix (mkSort (← instantiateLevelMVars u))).sortLevel!
    out.modify (·.push { levels, lps := free, args := args.map fix, ty := fix t,
                         note := ", ".intercalate notes.toList })
  let rec go (fuel : Nat) (t : Expr) (args : Array Expr) (notes : Array String) (nTypes : Nat) :
      MetaM Unit := do
    if (← out.get).size ≥ maxInst then return
    match fuel, t with
    | 0, _ => return
    | fuel + 1, .forallE nm dom body bi =>
      let dom ← instantiateMVars dom
      -- a binder over types (`Sort u`, `u` not literally zero); `p : Prop` ranges over propositions
      let overTypes := match dom with
        | .sort l => !l.isZero
        | _ => false
      if overTypes && nTypes < 3 then
        for T in types do
          let s ← saveState
          let ok ← try isDefEq (← inferType T) dom catch _ => pure false
          if ok then
            let note := s!"{nm} := {← ppExpr T}"
            go fuel (body.instantiate1 T) (args.push T) (notes.push note) (nTypes + 1)
          s.restore
        return
      if bi.isInstImplicit && nTypes > 0 then
        let r ← withBudget instTimeoutStats (try synthInstance? dom catch _ => pure none)
        let some (some inst) := r | return
        go fuel (body.instantiate1 inst) (args.push inst) notes nTypes
        return
      if nTypes > 0 then finish t args notes
    | _, _ => if nTypes > 0 then finish t args notes
  let ty0 := ty.instantiateLevelParams lps us
  go 16 (← whnfD ty0) #[] #[] 0
  out.get

/-- Edges of a type-quantified theorem at each instantiation, including the outright proof of each
instance (with no hypotheses), which lets a statement be found to imply a principle through one of
its instances. -/
def instEdgesOf (n : Name) (ci : ConstantInfo) (types : Array Expr) : MetaM (Array Edge) := do
  let mut acc : Array Edge := #[]
  for i in ← leadingInstances ci.type ci.levelParams types do
    let head := mkAppN (mkConst n i.levels) i.args
    acc := acc ++ (← splitEdges n i.lps i.ty (some head) i.note)
  return acc

register_option mindmap.scanByModule : Bool := {
  defValue := true
  descr := "LeanMindMap: enumerate constants module by module, skipping out-of-scope modules \
    before looking at any constant (false: walk the whole constant table, then filter)" }

register_option mindmap.instantiateMinedMax : Nat := {
  defValue := 20000
  descr := "LeanMindMap: instantiate mined type-quantified theorems only when at most this many \
    theorems are in scope (0: no limit). Above it they are mined as stated only, and the report \
    says so. Instantiation is most of the mining cost (about 9 ms a theorem, measured on Mathlib \
    2026-12-18). The priced statement itself is still instantiated" }

register_option mindmap.profile : Bool := {
  defValue := false
  descr := "LeanMindMap: print per-stage timings with each price report" }

register_option mindmap.logFile : String := {
  defValue := ""
  descr := "LeanMindMap: append the timings of each price and table command to this file, one line \
    when a stage starts and one when it ends (empty: no log). A relative path is read from the \
    working directory. The report itself does not change" }

/-- Append one line to `path`. The file is locked for the write: without that, processes sharing a log
lose lines (measured on Windows 2026-12-26). Returns the ms waited for the lock,
and throws when it is not free within `maxWait` ms. -/
def appendLocked (path line : String) (maxWait : Nat := 1000) : IO Nat := do
  let h ← IO.FS.Handle.mk path .append
  let t0 ← IO.monoMsNow
  while !(← h.tryLock) do
    if (← IO.monoMsNow) - t0 ≥ maxWait then
      throw <| IO.userError s!"{path} is locked by another program"
    IO.sleep 2
  let waited := (← IO.monoMsNow) - t0
  h.putStrLn line
  h.flush
  h.unlock
  return waited

/-- The log of the current command: why it stopped, if it did, and the ms waited for a locked file.
The process has one, so a command inside another, or beside it, resets it for both. -/
structure LogState where
  error : Option String := none
  waited : Nat := 0
  deriving Inhabited

initialize logState : IO.Ref LogState ← IO.mkRef {}

/-- Append one line to `mindmap.logFile`, after the time (UTC). The first line that cannot be written
is the last one tried for the command. All its lines together wait about a second for a locked file, not
a second each. -/
def logLine (line : String) : CoreM Unit := do
  let path := mindmap.logFile.get (← getOptions)
  let st ← logState.get
  if path.isEmpty || st.error.isSome then return
  let write : IO Nat := do
    let now := Std.Time.DateTime.ofTimestampWithZone (← Std.Time.Timestamp.now) .UTC
    appendLocked path s!"{now.toISO8601String}  {line}" (1000 - st.waited)
  match ← write.toBaseIO with
  | .ok ms => logState.set { waited := st.waited + ms }
  | .error e => logState.set { st with error := some (toString e) }

/-- Run `x`, logging when it starts and how long it took. An `x` that throws or is stopped leaves its
start line without an end line. -/
def logTimed {α : Type} (what : String) (x : MetaM α) : MetaM α := do
  if (mindmap.logFile.get (← getOptions)).isEmpty then return ← x
  logLine s!"start  {what}"
  let t0 ← IO.monoMsNow
  let a ← x
  let t1 ← IO.monoMsNow
  logLine s!"done   {what}: {t1 - t0} ms"
  return a

/-- `logTimed` for a whole command. One warning when `x` finishes and a line could not be
written; none when `x` throws. -/
def logCommand {α : Type} (what : String) (x : MetaM α) : MetaM α := do
  logState.set {}
  let a ← logTimed what x
  if let some e := (← logState.get).error then
    logWarning m!"mindmap.logFile: the log of this command is missing or incomplete: {e}"
  return a

/-- Counters for profiling: `(calls, nanoseconds)`. -/
initialize matchStats : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)
initialize kernelStats : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

/-- What one mining pass looked at. -/
structure MineStats where
  /-- Constants enumerated. -/
  visited : Nat := 0
  /-- Theorems in scope whose statements were inspected. -/
  inspected : Nat := 0
  edges : Nat := 0
  /-- Of `edges`, those read off an instantiation of a type-quantified theorem. -/
  instantiated : Nat := 0
  /-- Mined theorems were not instantiated, because more than `mindmap.instantiateMinedMax`
  theorems were left to mine live (modules read from the cache aside): `some (theorems left to
  mine, the limit)`. -/
  instSkipped : Option (Nat × Nat) := none
  /-- Modules read from a cache entry of the current key, not mined. -/
  cachedModules : Nat := 0
  /-- Modules whose cache entry was refused (another key: other imports, types or budget) and
  that were mined live instead. -/
  refusedModules : Nat := 0
  /-- Why no cache entry could be checked, when the key could not be computed. -/
  cacheUnusable : Option String := none
  deriving Inhabited, Repr

/-! ## Persisted edge cache

Mining a large scope is dominated by instantiation (about 9 ms a theorem over Mathlib, measured
2026-12-18). A cache job is a Lean file of the user's project, written by `lake exe mindmap-cache`
(`LeanMindMap/CacheGen.lean`), that imports the project and runs `#mindmap_cache_modules` on a
list of modules (`#mindmap_cache_mine` takes module prefixes instead): it mines each module
(instantiated, whatever the size of the scope; a theorem that exhausts its budget is recorded,
not mined) and stores the edges in its `.olean`. Lake builds the jobs in parallel. A price that
imports the jobs uses a module's stored edges instead of mining it, but only when the entry's
key (`cacheKey`) matches the price's context; otherwise the entry is refused, never used, and
the module mined live; the report says how many were refused. -/

/-- One module's mined edges, stored in a cache job's `.olean`. -/
structure CacheEntry where
  module : Name
  /-- `cacheKey` of the environment the entry was mined in. -/
  key : UInt64
  edges : Array Edge
  visited : Nat
  inspected : Nat
  instantiated : Nat
  /-- Theorems whose mining exhausted its budget. -/
  notMined : Array Name
  /-- Instance syntheses and shape keys that exhausted their budget while mining the module, so
  that a price reading the entry counts and reports them as live mining would. -/
  instTimeouts : Nat := 0
  keyTimeouts : Nat := 0
  deriving Inhabited

register_option mindmap.useCache : Bool := {
  defValue := true
  descr := "LeanMindMap: read mined edges from imported cache jobs (#mindmap_cache_mine) when \
    their key matches (false: mine every module live)" }

/-- The cache's entries. The extension's NAME carries the layout version of `CacheEntry` and
`Edge`: Lean matches the entries stored in an `.olean` to an extension by name and ignores those
under a name no extension has, so a job built with another layout is ignored (and its modules
mined live), never decoded with this one. Bump the version whenever either structure changes. -/
initialize edgeCacheExt : SimplePersistentEnvExtension CacheEntry (Array CacheEntry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanMindMap.edgeCacheV2
    addEntryFn := Array.push
    addImportedFn := fun _ => #[] }

/-- Whether imported module `i` is a cache job (it stored at least one entry). -/
def isCacheModule (env : Environment) (i : Nat) : Bool :=
  !(edgeCacheExt.getModuleEntries env i).isEmpty

/-- The options that change what mining finds (budgets and limits of synthesis, unfolding and
matching). -/
def cacheKeyOptions : List Name :=
  [`mindmap.matchHeartbeats, `synthInstance.maxHeartbeats, `synthInstance.maxSize, `maxRecDepth,
   `maxSynthPendingDepth, `smartUnfolding, `backward.synthInstance.canonInstances,
   `backward.isDefEq.respectTransparency, `backward.isDefEq.lazyWhnfCore,
   `backward.isDefEq.lazyProjDelta, `backward.isDefEq.implicitBump,
   `backward.isDefEq.respectTransparency.types,
   `backward.isDefEq.respectTransparency.instanceSearchTypes,
   `backward.isDefEq.throwOnStuckAfterApp, `backward.whnf.reducibleClassField]

/-- Lake's content hash of a file's bytes, as Lake writes it into the file's `.hash` file
(`Lake.computeBinFileHash`: `mixHash 1723 (hash bytes)`, as 16 lowercase hex digits). -/
def lakeFileHash (f : System.FilePath) : IO String := do
  let v : UInt64 := mixHash 1723 (hash (← IO.FS.readBinFile f))
  let hex := String.ofList (Nat.toDigits 16 v.toNat)
  return "".pushn '0' (16 - hex.length) ++ hex

/-- The stamp of one compiled part of a module (`.olean`, `.olean.server`, `.olean.private`): its
content hash as Lake computes it. Read from the `.hash` file Lake writes beside the part when that
file is at least as new as the part; computed from the part's bytes when the part is newer
(rewritten by hand, `lean -o`, touched or copied) or has no hash file. So a part with unchanged
bytes keeps its stamp, and a part with changed bytes changes it. `none` when the part does not
exist. Not caught: an OLDER part copied back with its old modification time beside a newer hash
file, which Lake's own up-to-date check trusts too. -/
def partStamp (f : System.FilePath) : IO (Option UInt64) := do
  let some md ← (some <$> f.metadata) <|> pure none | return none
  let hf : System.FilePath := f.toString ++ ".hash"
  if let some hmd ← (some <$> hf.metadata) <|> pure none then
    if hmd.modified ≥ md.modified then
      return some (hash (← IO.FS.readFile hf).trimAscii.toString)
  return some (hash (← lakeFileHash f))

/-- What a module's mined edges depend on, in the environment where they are mined or read:
- every imported module other than the cache's own, by ALL its compiled parts (`.olean`,
  `.olean.server`, `.olean.private`; a file outside the module system imports all three), each
  by `partStamp`. The toolchain's own modules, whose files carry no hash, are keyed on Lean's
  git hash instead. So any change to a module's compiled files refuses the entries,
  lean-mind-map's own included, also when the price is not run through Lake; a module rebuilt
  by Lake to identical files keeps its stamp;
- the instances in effect (instances declared, erased or opened as scoped in the current file
  change them), the default instances, and reducibility changes to imported constants made in
  the current file or opened as scoped;
- the instantiation types, and the options in `cacheKeyOptions` (an option set to its default
  value counts as unset).
`.error reason` when a module's `.olean` is not found where the search path says (e.g. it is
loaded from Lake's artifact cache): then no entry can be checked and none is used.
Not covered: other context of the current file that could change unification, such as
unification hints declared in it or options not in `cacheKeyOptions`; and an OLDER compiled part
copied back into the build folder with its old modification time kept (`cp -p`, a restored
backup), beside the newer `.hash` file: the hash then wins, as it does for Lake. Edge notes are printed in
the job, so options of the pretty printer in the price file do not change them. -/
def cacheKey (types : Array Expr) : MetaM (Except String UInt64) := do
  let env ← getEnv
  let opts ← getOptions
  let mut own : Array Nat := #[]
  for i in [0:env.header.moduleNames.size] do
    unless isCacheModule env i do own := own.push i
  let idx := own.qsort fun a b => Name.quickLt env.header.moduleNames[a]! env.header.moduleNames[b]!
  -- the toolchain's library, and each package's search-path entry, resolved once
  let realStr (p : System.FilePath) : IO String := do
    return ((← (IO.FS.realPath p <|> pure p)).toString.map Char.toLower)
  let toolchainLib ← realStr ((← IO.appDir) / ".." / "lib" / "lean")
  let sp ← searchPathRef.get
  let mut base : Std.HashMap Name (Option (System.FilePath × Bool)) := {}
  let mut h : UInt64 := 1723
  for i in idx do
    let m := env.header.moduleNames[i]!
    h := mixHash h (hash m)
    let root := m.getRoot
    let b? ← match base[root]? with
      | some b => pure b
      | none => do
        let pkg := root.toString (escape := false)
        let e? ← sp.findM? fun p => (p / pkg).isDir <||> ((p / pkg).addExtension "olean").pathExists
        let b ← e?.mapM fun e => do return (e, (← realStr e) == toolchainLib)
        pure b
    base := base.insert root b?
    let some (dir, inToolchain) := b? | return .error s!"{m}: no .olean on the search path"
    let f := modToFilePath dir m "olean"
    let stamp ← partStamp f
    if stamp.isNone then
      return .error s!"{m}: {f} does not exist (loaded from elsewhere, e.g. Lake's artifact cache)"
    -- the toolchain's own files carry no hash: Lean's version identifies them
    if inToolchain then
      h := mixHash h (hash Lean.githash)
      continue
    h := mixHash h (hash stamp.get!)
    for ext in [".server", ".private"] do
      h := mixHash h (hash ((← partStamp (f.toString ++ ext)).getD 0))
  -- order-independent sums over the instance and reducibility tables
  let inst := Meta.instanceExtension.getState env
  let mut instH : UInt64 := 0
  for (n, e) in inst.instanceNames do instH := instH + mixHash (hash n) (hash e.priority)
  let mut erasedH : UInt64 := 0
  for n in inst.erased do erasedH := erasedH + hash n
  let defaults := Meta.defaultInstanceExtension.getState env
  let mut defH : UInt64 := 0
  for p in defaults.priorities do defH := defH + hash p
  for (c, is) in defaults.defaultInstances do defH := defH + mixHash (hash c) (hash is)
  -- changes to IMPORTED constants' reducibility made outside their own module (their own
  -- module's settings are covered by its `.olean`); a constant declared in the price file
  -- cannot change how an imported theorem is mined
  let imported (n : Name) : Bool := (env.getModuleIdxFor? n).isSome
  let mut redH : UInt64 := 0
  for (n, st) in (reducibilityExtraExt.getState env).toList do
    if imported n then redH := redH + mixHash (hash n) (hash (reprStr st))
  h := mixHash h (mixHash instH (mixHash erasedH (mixHash defH redH)))
  for T in types do h := mixHash h (hash T)
  for o in cacheKeyOptions do
    let v : Option DataValue := opts.find? o
    let dflt : Option DataValue ← (do return some (← getOptionDefaultValue o)) <|> pure none
    let eff : Option DataValue := if v == dflt then none else v
    h := mixHash h (hash (toString eff))
  return .ok h

/-- The `module` of the entry that marks a cache library's root file (it imports the jobs and
stores no edges), so that the root, like the jobs, is left out of `cacheKey`. -/
def cacheRootMarker : Name := `LeanMindMap.«cache root»

/-- The cache entries of the imported cache jobs, by module (a module can have several, e.g. from
two caches). -/
def cacheEntries : MetaM (Std.HashMap Name (Array CacheEntry)) := do
  let env ← getEnv
  let mut m : Std.HashMap Name (Array CacheEntry) := {}
  for i in [0:env.header.moduleNames.size] do
    for e in edgeCacheExt.getModuleEntries env i do
      unless e.module == cacheRootMarker do m := m.insert e.module ((m.getD e.module #[]).push e)
  return m

/-- Mine one theorem, as stated and (with `inst`) instantiated, under its own budget: one
pathological statement cannot exhaust the command. `none` when the budget ran out. -/
def mineTheorem (n : Name) (ci : ConstantInfo) (inst : Bool) (types : Array Expr) :
    MetaM (Option (Array Edge × Array Edge)) :=
  withBudget mineTimeoutStats do
    let base ← try edgesOf n ci catch _ => pure #[]
    let es ← if inst then (try instEdgesOf n ci types catch _ => pure #[]) else pure #[]
    return (base, es)

/-- Mine every theorem in scope, with statistics. With `types` non-empty (and
`mindmap.instantiate` on), type-quantified theorems are also instantiated at them. A module with
a cache entry of the current key is read from the cache, not mined. -/
def mineEdgesStats (prefixes : Array Name := #[]) (types : Array Expr := #[]) :
    MetaM (Array Edge × MineStats) := do
  let env ← getEnv
  let mut inst := !types.isEmpty && mindmap.instantiate.get (← getOptions)
  let maxInst := mindmap.instantiateMinedMax.get (← getOptions)
  let mut out : Array Edge := #[]
  let mut st : MineStats := {}
  let mut nInst := 0
  let mut cands : Array (Name × ConstantInfo) := #[]
  if mindmap.scanByModule.get (← getOptions) then
    -- the cache serves instantiated mining only (its entries were mined that way)
    let cache ← if inst && mindmap.useCache.get (← getOptions) then cacheEntries else pure {}
    let key? ← if cache.isEmpty then pure (.ok 0) else cacheKey types
    if let .error why := key? then st := { st with cacheUnusable := some why }
    let key := match key? with | .ok k => some k | .error _ => none
    -- skip whole modules before touching any constant
    for i in [0:env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]!
      unless moduleInScope prefixes (some m) do continue
      if let some es := cache[m]? then
        if let some e := es.find? (some ·.key == key) then
          out := out ++ e.edges
          nInst := nInst + e.instantiated
          -- the job's budget exhaustions count as if mined here
          mineTimeoutNames.modify (· ++ e.notMined)
          mineTimeoutStats.modify (· + e.notMined.size)
          instTimeoutStats.modify (· + e.instTimeouts)
          keyTimeoutStats.modify (· + e.keyTimeouts)
          st := { st with visited := st.visited + e.visited, inspected := st.inspected + e.inspected,
                          cachedModules := st.cachedModules + 1 }
          continue
        st := { st with refusedModules := st.refusedModules + 1 }
      for n in env.header.moduleData[i]!.constNames do
        if let some ci := env.find? n then cands := cands.push (n, ci)
    cands := env.constants.foldStage2 (fun acc n ci => acc.push (n, ci)) cands
  else
    for (n, ci) in env.constants.toList do
      if inScope env prefixes n then cands := cands.push (n, ci)
      else st := { st with visited := st.visited + 1 }
  -- the limit counts the theorems still to be mined live
  if inst && maxInst != 0 then
    let nThm := cands.foldl (fun k (n, ci) => if ci matches .thmInfo _ && !n.isInternal then k + 1
      else k) 0
    if nThm > maxInst then
      inst := false
      st := { st with instSkipped := some (nThm, maxInst) }
  for (n, ci) in cands do
    st := { st with visited := st.visited + 1 }
    let .thmInfo _ := ci | continue
    if n.isInternal then continue
    st := { st with inspected := st.inspected + 1 }
    let r ← mineTheorem n ci inst types
    if r.isNone then mineTimeoutNames.modify (·.push n)
    let (base, es) := r.getD (#[], #[])
    nInst := nInst + es.size
    out := out ++ base ++ es
  -- a fixed order, so the chain the search reports never depends on how constants were enumerated
  let sorted := sortEdges out
  return (sorted, { st with edges := sorted.size, instantiated := nInst })

/-- Mine every theorem in scope. -/
def mineEdges (prefixes : Array Name := #[]) (types : Array Expr := #[]) : MetaM (Array Edge) :=
  return (← mineEdgesStats prefixes types).1

/-- Two closed statements are definitionally equal (default transparency), each read at fresh
universe levels. A match that exhausts its budget counts as no match AND is recorded in
`timeoutStats`, which the report prints. -/
def stmtMatch (a : Expr) (aps : List Name) (b : Expr) (bps : List Name) : MetaM Bool := do
  let t0 ← IO.monoNanosNow
  let r ← withBudget timeoutStats <| withNewMCtxDepth do
    let la ← mkFreshLevelMVars aps.length
    let lb ← mkFreshLevelMVars bps.length
    try
      withTransparency .default <|
        isDefEq (a.instantiateLevelParams aps la) (b.instantiateLevelParams bps lb)
    catch _ => pure false
  let t1 ← IO.monoNanosNow
  matchStats.modify fun (c, t) => (c + 1, t + (t1 - t0))
  return r.getD false

/-- The wildcard shape key: compatible with every key. -/
def wildKey : String := "*"

/-- A coarse shape of a closed statement, meant to be preserved by definitional equality at
default transparency: the number of binders after reducing every binder telescope, and the head of
the weak-head-normal body (a constant, a bound variable by position, or a sort). Anything else,
or a key whose computation fails or runs out of budget, is the wildcard. Used only to SKIP
definitional matching for pairs with different keys; whether that never skips a true match is
checked by running the index-free reference path and comparing reports. -/
def shapeKey (e : Expr) (lps : List Name) : MetaM String := do
  let r ← withBudget keyTimeoutStats <| withTransparency .default do
    let e := e.instantiateLevelParams lps (lps.map fun _ => .zero)
    forallTelescopeReducing e fun xs body => do
      let b ← whnfD body
      match b.getAppFn with
      | .const n _ => return s!"{xs.size}|{n}"
      | .fvar f =>
        match xs.findIdx? (·.fvarId! == f) with
        | some i => return s!"{xs.size}|#{i}"
        | none => return wildKey
      | .sort _ => return s!"{xs.size}|sort"
      | _ => return wildKey
  return (r.getD wildKey)

/-- `shapeKey`, with any ordinary error mapped to the wildcard. -/
def shapeKeySafe (e : Expr) (lps : List Name) : MetaM String :=
  try shapeKey e lps catch _ => pure wildKey

/-- The shape key of an edge's conclusion: the stored one (from a cache job), else computed. -/
def Edge.conclKey (ed : Edge) : MetaM String :=
  match ed.conclKey? with
  | some k => pure k
  | none => shapeKeySafe ed.concl ed.lps

/-- Two shape keys may belong to definitionally equal statements. -/
def keysCompatible (a b : String) : Bool := a == wildKey || b == wildKey || a == b

/-! ## Axiom footprints and the base set

An edge is only as cheap as its witness. In a library where excluded middle is itself a theorem
(proved from `Classical.choice`), an edge whose witness uses `Classical.choice` can make any
statement imply excluded middle. Such edges are kept apart: by default an edge is used in a
chain only when its witness's axioms lie within the BASE set. -/

register_option mindmap.baseAxioms : String := {
  defValue := "propext,Quot.sound"
  descr := "LeanMindMap: comma-separated axioms an edge's witness may use and still count. \
    Edges whose witness uses any other axiom (Classical.choice, sorryAx, a user axiom) are \
    recorded as outside-base and never used in a chain" }

register_option mindmap.allowOutsideBase : Bool := {
  defValue := false
  descr := "LeanMindMap: also use outside-base edges in chains (unsafe in a classical library: \
    excluded middle becomes reachable from anything)" }

/-- The base axioms from the options. -/
def baseAxioms (opts : Options) : List Name :=
  ((mindmap.baseAxioms.get opts).splitOn ",").filterMap fun s =>
    let t := s.replace " " ""
    if t.isEmpty then none else some t.toName

/-- Memoized axiom footprints, by constant. A constant's meaning never changes once declared, so
entries stay valid for the life of the process. -/
initialize footprintMemo : IO.Ref (Std.HashMap Name (Array Name)) ← IO.mkRef {}

/-- The constants a declaration's axiom footprint depends on, mirroring `collectAxioms`: the type
and value, and for an inductive type the types of its constructors (inlined, so an inductive and
its constructors do not form a cycle). -/
def footprintRefs (ci : ConstantInfo) : Array Name :=
  let base := ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]
  base

/-- Axiom footprint of `c`, memoized. A dependency cycle (mutual inductives) is cut; a result
computed across a cut is not memoized. Checked against `collectAxioms` by the test
`expectFootprintAgrees`. -/
partial def footprintGo (env : Environment) (onStack : Std.HashSet Name) (c : Name) :
    StateT (Std.HashMap Name (Array Name)) IO (Array Name × Bool) := do
  if let some r := (← get)[c]? then return (r, false)
  if onStack.contains c then return (#[], true)
  let some ci := env.find? c | return (#[], false)
  let onStack := onStack.insert c
  let mut acc : Array Name := if ci matches .axiomInfo _ then #[c] else #[]
  let mut cut := false
  let mut refs := footprintRefs ci
  if let .inductInfo iv := ci then
    for k in iv.ctors do
      if let some cc := env.find? k then refs := refs ++ cc.type.getUsedConstants
  for r in refs do
    if r == c then continue
    let (a, t) ← footprintGo env onStack r
    cut := cut || t
    for x in a do
      unless acc.contains x do acc := acc.push x
  unless cut do modify (·.insert c acc)
  return (acc, cut)

/-- Axiom footprint of a constant (memoized across calls). -/
def footprint (c : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let memo ← footprintMemo.get
  let ((a, _), memo') ← (footprintGo env {} c).run memo
  footprintMemo.set memo'
  return a

/-- Whether a witness counts under the base-axiom rule, and the axioms outside the base. -/
def witnessStatus (c : Name) : MetaM (Bool × Array Name) := do
  let opts ← getOptions
  let base := baseAxioms opts
  let outside := (← footprint c).filter (!base.contains ·)
  return (outside.isEmpty || mindmap.allowOutsideBase.get opts, outside)

/-- Axiom footprint of an edge's whole witness: the theorem, plus any types and synthesized
instances it was instantiated at. -/
def edgeFootprint (ed : Edge) : MetaM (Array Name) := do
  match ed.head? with
  | none => footprint ed.src
  | some h =>
    let mut acc : Array Name := #[]
    for c in h.getUsedConstants do
      for a in ← footprint c do
        unless acc.contains a do acc := acc.push a
    return acc

/-- Whether an edge counts under the base-axiom rule, and its axioms outside the base. -/
def edgeStatus (ed : Edge) : MetaM (Bool × Array Name) := do
  let opts ← getOptions
  let base := baseAxioms opts
  let outside := (← edgeFootprint ed).filter (!base.contains ·)
  return (outside.isEmpty || mindmap.allowOutsideBase.get opts, outside)

/-- Mine each imported module that `pick` accepts in full (instantiated at `types`, with no size
limit) and store its edges as a cache entry of the current module. Returns the entries. -/
def mineCacheEntries (pick : Name → Bool) (types : Array Expr) : MetaM (Array CacheEntry) := do
  let env ← getEnv
  let key ← match ← cacheKey types with
    | .ok k => pure k
    | .error why => throwError "edge cache: cannot key this job: {why}"
  let mut acc : Array CacheEntry := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless pick m do continue
    if isCacheModule env i then continue
    let notMined0 := (← mineTimeoutNames.get).size
    let inst0 ← instTimeoutStats.get
    let key0 ← keyTimeoutStats.get
    let mut e : CacheEntry := { module := m, key, edges := #[], visited := 0, inspected := 0,
                                instantiated := 0, notMined := #[] }
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      e := { e with visited := e.visited + 1 }
      let .thmInfo _ := ci | continue
      if n.isInternal then continue
      e := { e with inspected := e.inspected + 1 }
      let r ← mineTheorem n ci true types
      if r.isNone then mineTimeoutNames.modify (·.push n)
      let (base, es) := r.getD (#[], #[])
      -- the shape keys a price would otherwise compute for every edge, every time
      -- in `Edge.lt` order already, so that `sortEdges` only checks it when a price loads them
      let keyed ← ((base ++ es).qsort Edge.ltSame).mapM fun ed => do
        return { ed with conclKey? := some (← shapeKeySafe ed.concl ed.lps) }
      e := { e with edges := e.edges ++ keyed, instantiated := e.instantiated + es.size }
    e := { e with notMined := (← mineTimeoutNames.get).extract notMined0,
                  instTimeouts := (← instTimeoutStats.get) - inst0,
                  keyTimeouts := (← keyTimeoutStats.get) - key0 }
    modifyEnv (edgeCacheExt.addEntry · e)
    acc := acc.push e
  return acc

end LeanMindMap
