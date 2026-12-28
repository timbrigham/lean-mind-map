import LeanMindMap.Mine
import LeanMindMap.Arrows
import LeanMindMap.Fan
import LeanMindMap.Separations

/-!
# `#mindmap_price`

`#mindmap_price S` places the statement `S` against the principles:

* the **floor**: principles `P` with a located chain `S → … → P`;
* the **upper bounds**: principles `P` with a located chain `P → … → S`;
* **exact**: a principle in both, where both composed proofs elaborated and passed the kernel; or,
  when no single principle is exact, a pair of floor principles that together imply `S`, with the
  whole iff `S ↔ P ∧ Q` kernel-checked;
* **separations**: cited non-implications from `separations/` (never kernel-checked), closed under
  the kernel-checked arrows by two rules only (see `deriveSeparations`).

Every chain is assembled into a proof term and sent to the kernel; an answer whose term fails is
reported as failed, never as found. Every empty answer is a search null: it reports that no path
was located within the search bounds, which is not a proof that none exists.

`mindmap_principle "label" decl` adds a principle (any closed `Prop` constant) to the registry.
`#mindmap_graph "file.json"` writes the principle-to-principle edges located in scope.
-/

open Lean Meta Elab Command

namespace LeanMindMap

/-- The built-in principles, labelled. -/
def builtinPrinciples : Array (String × Name) := #[
  ("LEM", ``LEM), ("WLEM", ``WLEM), ("LPO", ``LPO), ("WLPO", ``WLPO), ("LLPO", ``LLPO),
  ("MP", ``MP), ("FAN_D", ``FanD), ("FAN_C", ``FanC), ("BI_D", ``BarInductionD), ("ACC", ``CountableChoice),
  ("DC", ``DependentChoice), ("MP_or", ``MPOr), ("AC!", ``UniqueChoice),
  ("AC!_Bool", ``UniqueChoiceBool), ("AC_Bool", ``ChoiceBool)]

/-- Built-in principles followed by registered ones. -/
def allPrinciples : CoreM (Array (String × Name)) := do
  return builtinPrinciples ++ principleExt.getState (← getEnv)

/-- The principle constant as a closed statement over its own level parameters. -/
def principleStmt (n : Name) : CoreM (Expr × List Name) := do
  let ci ← getConstInfo n
  return (mkConst n (ci.levelParams.map .param), ci.levelParams)

/-- Closed binder domains in `e` that are types (not propositions), outermost first. -/
partial def closedTypesIn (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    match e with
    | .forallE _ d b _ | .lam _ d b _ =>
      let mut acc := acc
      if !d.hasLooseBVars && !d.hasMVar && !d.hasFVar && !acc.contains d then
        let isTy ← try
            let s ← whnfD (← inferType d)
            pure (s.isSort && !(← isProp d))
          catch _ => pure false
        if isTy then acc := acc.push d
      go b (← go d acc)
    | .app f a => go a (← go f acc)
    | .mdata _ x => go x acc
    | _ => return acc
  go e #[]

/-- The types type-quantified theorems and statements are instantiated at: `Prop`, `Bool`, `Nat`,
`Nat → Bool`, then the closed types in the principles' statements, without repeats. -/
def instanceTypes : MetaM (Array Expr) := do
  let natBool := mkForall `n .default (mkConst ``Nat) (mkConst ``Bool)
  let mut acc : Array Expr := #[mkSort .zero, mkConst ``Bool, mkConst ``Nat, natBool]
  for (_, n) in ← allPrinciples do
    let ci ← getConstInfo n
    let some v := ci.value? | continue
    unless ci.levelParams.isEmpty do continue
    for d in ← closedTypesIn v do
      -- a universe (Type) is not a useful instance: its elements are types, which would invite
      -- instantiating the statement's next binders as well
      if d.isSort then continue
      unless acc.contains d do acc := acc.push d
  return acc

/-- A statement visited by a search, with the edge that reached it. -/
structure Node where
  e : Expr
  lps : List Name
  /-- `(index of the previous node, index of the edge)`. -/
  parent : Option (Nat × Nat) := none
  /-- Shape key of `e` (the wildcard when the index is off). -/
  key : String := wildKey
  deriving Inhabited

/-- Shape keys of the single-hypothesis edges, bucketed. With `enabled = false` every key is the
wildcard and every edge is a candidate: the reference path. -/
structure SearchIndex where
  enabled : Bool
  hypKey : Array String
  conclKey : Array String
  byHyp : Std.HashMap String (Array Nat)
  byConcl : Std.HashMap String (Array Nat)
  deriving Inhabited

def buildIndex (single : Array Edge) (enabled : Bool) : MetaM SearchIndex := do
  if !enabled then
    let w := Array.replicate single.size wildKey
    return { enabled, hypKey := w, conclKey := w, byHyp := {}, byConcl := {} }
  let mut hk : Array String := #[]
  let mut ck : Array String := #[]
  let mut byHyp : Std.HashMap String (Array Nat) := {}
  let mut byConcl : Std.HashMap String (Array Nat) := {}
  for j in [0:single.size] do
    let ed := single[j]!
    let h ← shapeKeySafe ed.hyps[0]! ed.lps
    let c ← ed.conclKey
    hk := hk.push h
    ck := ck.push c
    byHyp := byHyp.insert h ((byHyp.getD h #[]).push j)
    byConcl := byConcl.insert c ((byConcl.getD c #[]).push j)
  return { enabled, hypKey := hk, conclKey := ck, byHyp, byConcl }

/-- Merge two ascending index arrays. -/
def mergeAsc (a b : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty (a.size + b.size)
  let mut i := 0
  let mut j := 0
  while i < a.size || j < b.size do
    if j ≥ b.size || (i < a.size && a[i]! < b[j]!) then
      out := out.push a[i]!; i := i + 1
    else
      out := out.push b[j]!; j := j + 1
  return out

/-- Candidate edges for a statement with key `k`, in ascending order, so the search visits them in
the same order as the reference path. -/
def SearchIndex.candidates (idx : SearchIndex) (forward : Bool) (k : String) (n : Nat) :
    Array Nat :=
  if !idx.enabled || k == wildKey then Array.range n
  else
    let m := if forward then idx.byHyp else idx.byConcl
    mergeAsc (m.getD k #[]) (m.getD wildKey #[])

/-- `e` unfolded to its head normal form, or `none` when that fails. It runs under the budget of one
match, and running out of heartbeats or of recursion depth is counted: a definition that is slow or
long to unfold must not abort the report, or be unfolded without a limit. -/
def whnfWithin (e : Expr) : MetaM (Option Expr) := do
  let r ← withBudget timeoutStats
    (try some <$> withTransparency .default (whnf e) catch _ => pure none)
  return r.join

/-- Breadth-first search over single-hypothesis edges, from `S` forward (`hyp → concl`) or
backward (`concl → hyp`), within the depth and node bounds. The index only skips pairs whose
shape keys differ; the order of visits is the reference order. -/
def search (S : Expr) (Sps : List Name) (single : Array Edge) (idx : SearchIndex)
    (forward : Bool) (maxDepth maxNodes : Nat) (types : Array Expr := #[]) :
    MetaM (Array Node × Array Nat × Array Edge) := do
  let sk ← if idx.enabled then shapeKeySafe S Sps else pure wildKey
  let mut nodes : Array Node := #[{ e := S, lps := Sps, key := sk }]
  let mut frontier : Array Nat := #[0]
  -- edges that matched but whose witness is outside the base axioms: recorded, never traversed
  let mut outside : Array Nat := #[]
  -- instantiation steps created during this search, indexed after `single`
  let mut edges := single
  let instOn := forward && !types.isEmpty && mindmap.instantiate.get (← getOptions)
  for _ in [0:maxDepth] do
    if frontier.isEmpty then break
    let mut next : Array Nat := #[]
    for i in frontier do
      let n := nodes[i]!
      for j in idx.candidates forward n.key single.size do
        if nodes.size ≥ maxNodes then break
        let ed := single[j]!
        let (src, dst) := if forward then (ed.hyps[0]!, ed.concl) else (ed.concl, ed.hyps[0]!)
        let dk := if forward then idx.conclKey[j]! else idx.hypKey[j]!
        unless ← stmtMatch src ed.lps n.e n.lps do continue
        unless (← edgeStatus ed).1 do
          unless outside.contains j do outside := outside.push j
          continue
        let mut seen := false
        for m in nodes do
          unless keysCompatible dk m.key do continue
          if ← stmtMatch dst ed.lps m.e m.lps then seen := true; break
        unless seen do
          next := next.push nodes.size
          nodes := nodes.push { e := dst, lps := ed.lps, parent := some (i, j), key := dk }
      -- forward only: a conjunction implies each of its parts (`And.left`, `And.right`)
      -- (a definition that unfolds to a conjunction counts)
      let unfolded? ← if forward then whnfWithin n.e else pure none
      let ew := unfolded?.getD n.e
      if forward && ew.isAppOfArity ``And 2 && !ew.hasLooseBVars then
        let A := ew.appFn!.appArg!
        let B := ew.appArg!
        for (part, proj) in [(A, ``And.left), (B, ``And.right)] do
          if nodes.size ≥ maxNodes then break
          let head := Expr.lam `h n.e (mkApp3 (mkConst proj) A B (.bvar 0)) .default
          let ed : Edge := { src := proj, lps := n.lps, hyps := #[n.e], concl := part,
                             head? := some head }
          edges := edges.push ed
          let j := edges.size - 1
          let dk ← if idx.enabled then shapeKeySafe part n.lps else pure wildKey
          let mut seen := false
          for m in nodes do
            unless keysCompatible dk m.key do continue
            if ← stmtMatch part n.lps m.e m.lps then seen := true; break
          unless seen do
            next := next.push nodes.size
            nodes := nodes.push { e := part, lps := n.lps, parent := some (i, j), key := dk }
      -- forward only: a type-quantified statement implies each of its instances (never the
      -- converse, so an answer through an instance is never generalized)
      unless instOn do continue
      -- `leadingInstances` starts with the same unfolding, so skip it when that failed
      if unfolded?.isNone then continue
      for inst in ← (try leadingInstances n.e n.lps types catch _ => pure #[]) do
        if nodes.size ≥ maxNodes then break
        let Sv := n.e.instantiateLevelParams n.lps inst.levels
        let head := Expr.lam `h Sv (mkAppN (.bvar 0) inst.args) .default
        let ed : Edge := { src := instantiateStep, lps := inst.lps, hyps := #[Sv],
                           concl := inst.ty, head? := some head, note := inst.note }
        edges := edges.push ed
        let j := edges.size - 1
        unless (← edgeStatus ed).1 do
          outside := outside.push j
          continue
        let dk ← if idx.enabled then shapeKeySafe inst.ty inst.lps else pure wildKey
        let mut seen := false
        for m in nodes do
          unless keysCompatible dk m.key do continue
          if ← stmtMatch inst.ty inst.lps m.e m.lps then seen := true; break
        unless seen do
          next := next.push nodes.size
          nodes := nodes.push { e := inst.ty, lps := inst.lps, parent := some (i, j), key := dk }
    frontier := next
  return (nodes, outside, edges)

/-- Edge indices from node `k` back to the start node, nearest first. -/
partial def pathBack (nodes : Array Node) (k : Nat) : List Nat :=
  match nodes[k]!.parent with
  | none => []
  | some (i, j) => j :: pathBack nodes i

/-- Apply one edge's witness to a proof `p` of its single hypothesis. -/
def applyEdge (p : Expr) (ed : Edge) : MetaM Expr := do
  let us ← mkFreshLevelMVars ed.lps.length
  let thm := ed.headTerm us
  let hyp := ed.hyps[0]!.instantiateLevelParams ed.lps us
  unless ← withTransparency .default (isDefEq (← inferType p) hyp) do
    throwError "witness {ed.src}: the hypothesis does not match"
  match ed.kind with
  | .apply => return mkApp thm p
  | k =>
    let ty ← whnfR (← instantiateMVars (← inferType thm))
    let some (a, b) := ty.iff? | throwError "witness {ed.src}: not an iff"
    return mkApp4 (mkConst (if k == .iffMp then ``Iff.mp else ``Iff.mpr)) a b thm p

/-- Replace every unassigned universe metavariable by `0`. -/
def zeroLevelMVars (e : Expr) : Expr :=
  e.replaceLevel fun l => match l with
    | .mvar _ => some .zero
    | _ => none

/-- Compose a chain of edges into a term of type `src → tgt`. Universe metavariables are left for
the caller to settle. -/
def compose (src tgt : Expr) (chain : List Edge) : MetaM Expr :=
  withLocalDeclD `h src fun h => do
    let mut p := h
    for ed in chain do p ← applyEdge p ed
    unless ← withTransparency .default (isDefEq (← inferType p) tgt) do
      throwError "the chain does not end at the target"
    instantiateMVars (← mkLambdaFVars #[h] p)

/-- Send `value : type` to the kernel as an auxiliary theorem, without keeping it.
`none` means the kernel accepted it. -/
def kernelCheck (type value : Expr) : MetaM (Option MessageData) := do
  let st := CollectLevelParams.main value (CollectLevelParams.main type {})
  let decl := Declaration.thmDecl
    { name := `_leanMindMap_kernel_check, levelParams := st.params.toList, type, value }
  let t0 ← IO.monoNanosNow
  let r := (← getEnv).toKernelEnv.addDecl (← getOptions) decl
  -- branch on the result before stopping the clock, so the check is inside the timing
  let t1 ← match r with
    | .ok _ => IO.monoNanosNow
    | .error _ => IO.monoNanosNow
  kernelStats.modify fun (c, t) => (c + 1, t + (t1 - t0))
  match r with
  | .ok _ => return none
  | .error ex => return some (ex.toMessageData (← getOptions))

/-- Time of one stage, with the matching and kernel work done inside it. -/
structure StageTime where
  name : String
  ms : Nat
  matchCalls : Nat
  matchMs : Nat
  kernelCalls : Nat
  kernelMs : Nat
  deriving Inhabited, Repr

/-- Run `x`, recording wall time and the matcher and kernel counters it moved. `log` is the command
the stage belongs to, as named in `mindmap.logFile`. -/
def timed {α : Type} (name : String) (x : MetaM α) (log : String := "timed") :
    MetaM (α × StageTime) := logTimed s!"{log} | {name}" do
  let (m0c, m0t) ← matchStats.get
  let (k0c, k0t) ← kernelStats.get
  let t0 ← IO.monoNanosNow
  let a ← x
  let t1 ← IO.monoNanosNow
  let (m1c, m1t) ← matchStats.get
  let (k1c, k1t) ← kernelStats.get
  return (a, { name, ms := (t1 - t0) / 1000000, matchCalls := m1c - m0c,
               matchMs := (m1t - m0t) / 1000000, kernelCalls := k1c - k0c,
               kernelMs := (k1t - k0t) / 1000000 })

/-- The axioms used by the witnesses of a chain (the union of their footprints). -/
def chainAxioms (chain : List Edge) : MetaM (List Name) := do
  let mut acc : Array Name := #[]
  for ed in chain do
    for a in ← edgeFootprint ed do
      unless acc.contains a do acc := acc.push a
  return (acc.qsort (·.toString < ·.toString)).toList

/-- The axiom footprint of a composed term: the union of the footprints of every constant in it. -/
def termFootprint (t : Expr) : MetaM (List Name) := do
  let mut acc : Array Name := #[]
  for c in t.getUsedConstants do
    for a in ← footprint c do
      unless acc.contains a do acc := acc.push a
  return (acc.qsort (·.toString < ·.toString)).toList

/-- The source name of a step that the pair search or the table put together, such as `X → P ∧ Q` from
two chains `X → P` and `X → Q`. Its label is its note, which says where the step comes from. -/
def combineStep : Name := `LeanMindMap.«combined»

def edgeLabel (ed : Edge) : String :=
  if ed.src == instantiateStep then s!"instantiated {ed.note}" else
  if ed.src == combineStep then ed.note else
  let base := match ed.kind with
    | .apply => toString ed.src
    | .iffMp => s!"{ed.src}.mp"
    | .iffMpr => s!"{ed.src}.mpr"
  if ed.note.isEmpty then base else s!"{base} (instantiated {ed.note})"

def chainLabel (chain : List Edge) : String :=
  if chain.isEmpty then "(the statement unfolds to the principle itself)"
  else " → ".intercalate (chain.map edgeLabel)

/-- One located answer: a principle and a composed, kernel-checked (or failed) proof. -/
structure Answer where
  label : String
  princ : Name
  chain : List Edge
  term? : Option Expr
  failure? : Option MessageData
  /-- The statement as the checked proof uses it: its universe parameters, possibly specialized. -/
  stmtInst : Expr
  /-- Universe parameters of the statement that the chain specialized, with their values. -/
  spec : List (Name × Level) := []

/-- For each principle matched by a visited node, compose its chain and kernel-check it.
The statement's own universe parameters may be specialized by the chain (a universe-polymorphic
statement implies a principle stated at `Type` only through its `Type` instance); any such
specialization is recorded and reported. -/
def answers (S : Expr) (Sps : List Name) (nodes : Array Node) (single : Array Edge)
    (forward : Bool) : MetaM (Array Answer) := do
  let mut out : Array Answer := #[]
  for (label, pn) in ← allPrinciples do
    let (P, Pps) ← principleStmt pn
    let some k ← nodes.size.foldM (init := none) (fun i _ acc => do
        if acc.isSome then return acc
        if ← stmtMatch nodes[i]!.e nodes[i]!.lps P Pps then return some i else return none)
      | continue
    let back := (pathBack nodes k).map (single[·]!)
    let chain := if forward then back.reverse else back
    let attempt : MetaM (Expr × Expr × List (Name × Level)) := do
      let us ← mkFreshLevelMVars Sps.length
      let Si := S.instantiateLevelParams Sps us
      let (src, tgt) := if forward then (Si, P) else (P, Si)
      let t ← compose src tgt chain
      -- an unconstrained statement universe stays a parameter; a constrained one is recorded
      let mut spec : List (Name × Level) := []
      for (u, p) in us.zip Sps do
        -- a universe that unification only linked to another unassigned metavariable is still
        -- unconstrained, whichever way the link points
        match ← instantiateLevelMVars u with
        | .mvar m => assignLevelMVar m (.param p)
        | l => spec := spec ++ [(p, (zeroLevelMVars (mkSort l)).sortLevel!)]
      return (zeroLevelMVars (← instantiateMVars t), zeroLevelMVars (← instantiateMVars Si), spec)
    try
      let (t, Si, spec) ← attempt
      let ty := if forward then mkForall `h .default Si P else mkForall `h .default P Si
      let fail ← kernelCheck ty t
      out := out.push { label, princ := pn, chain, term? := if fail.isNone then some t else none,
                        failure? := fail, stmtInst := Si, spec }
    catch ex =>
      out := out.push
        { label, princ := pn, chain, term? := none, failure? := some ex.toMessageData, stmtInst := S }
  return out

def nullLine (nEdges maxDepth maxNodes : Nat) : MessageData :=
  m!"search null (no path located in {nEdges} edges; depth ≤ {maxDepth}, ≤ {maxNodes} statements)"

def answerLine (a : Answer) : MetaM MessageData := do
  match a.failure? with
  | some f => return m!"  {a.label}: FAILED to check ({f}); chain: {chainLabel a.chain}"
  | none =>
    let ax ← chainAxioms a.chain
    let tax ← match a.term? with
      | some t => termFootprint t
      | none => pure []
    let spec : MessageData := if a.spec.isEmpty then m!"" else
      m!" (statement specialized at {a.spec.map fun (p, l) => m!"{p} := {l}"})"
    return m!"  {a.label}: kernel-checked{spec}; chain axioms {ax}; composed term axioms {tax}; \
      chain: {chainLabel a.chain}"

/-! ## Separations (cited, not kernel-checked)

A cited entry says `X ↛ Z`: principle `X` does not imply principle `Z` (over the entry's base
theory). Entries are closed under the kernel-checked arrows by exactly two rules:

* **R1.** `X → Y` proved and `X ↛ Z` cited give `Y ↛ Z`. Sound: if `Y → Z` held, composing it with
  `X → Y` would give `X → Z`, contradicting `X ↛ Z` (contrapositive of composition).
* **R2.** `X ↛ Z` cited and `W → Z` proved give `X ↛ W`. Sound: if `X → W` held, composing it with
  `W → Z` would give `X → Z`, contradicting `X ↛ Z` (contrapositive of composition).

Arrows compose, so applying R1 and R2 repeatedly gives exactly the pairs `(Y, W)` with `X → … → Y`
and `W → … → Z` for one cited `X ↛ Z`; each conclusion rests on ONE cited entry. A non-implication
is never derived from anything else (never from a search null, never from a floor alone). The
same two rules, with the statement `S` in place of a principle, give the report's conclusions:
R1 through an upper bound `U → S`, and R2 through a floor principle `S → Z`. -/

/-- Kernel-checked arrows from each principle: its floor (itself included, by the empty chain),
keeping only answers that passed the kernel and did not specialize universes. -/
def principleArrows (single : Array Edge) (idx : SearchIndex) (maxDepth maxNodes : Nat)
    (types : Array Expr) : MetaM (Array (String × Array Answer)) := do
  let mut out : Array (String × Array Answer) := #[]
  for (l, pn) in ← allPrinciples do
    let (P, Pps) ← principleStmt pn
    let (nodes, _, es) ← search P Pps single idx true maxDepth maxNodes types
    let as ← answers P Pps nodes es true
    out := out.push (l, as.filter fun a => a.term?.isSome && a.spec.isEmpty)
  return out

/-- A non-implication `y ↛ w` between principles, from one cited entry. -/
structure SepFact where
  y : String
  w : String
  entry : Separation
  /-- The kernel-checked chain `entry.src → … → y` used by R1 (empty when `y` is `entry.src`). -/
  fwd : List Edge
  /-- The kernel-checked chain `w → … → entry.tgt` used by R2 (empty when `w` is `entry.tgt`). -/
  bwd : List Edge
  deriving Inhabited

/-- The fact is the cited entry itself, with no rule applied. -/
def SepFact.isCited (f : SepFact) : Bool := f.y == f.entry.src && f.w == f.entry.tgt

def SepFact.size (f : SepFact) : Nat := f.fwd.length + f.bwd.length

def SepFact.provenance (f : SepFact) : String :=
  let e := f.entry
  s!"cited entry {e.id} ({e.src} does not imply {e.tgt}, {e.authors} {e.year}, see below)" ++
    (if f.y == e.src then "" else s!"; R1 with {e.src} → {f.y} by {chainLabel f.fwd}") ++
    (if f.w == e.tgt then "" else s!"; R2 with {f.w} → {e.tgt} by {chainLabel f.bwd}")

/-- Close the cited entries under R1 and R2 (one entry per conclusion and condition set, the
shortest chains kept). A conclusion carries its entry's conditions unchanged: R1 and R2 use only
unconditional (proved) arrows, so a separation that holds under conditions `C` yields
consequences that hold under the same `C`, and nothing unconditional. Callers pass conditional and
unconditional entries separately. Throws on an entry whose labels are not principles, and on any
conclusion `y ↛ w` that a kernel-checked chain `y → w` contradicts. -/
def deriveSeparations (entries : Array Separation) (arrows : Array (String × Array Answer)) :
    MetaM (Array SepFact) := do
  let mut out : Array SepFact := #[]
  for e in entries do
    let some (_, fromX) := arrows.find? (·.1 == e.src)
      | throwError "separations: {e.path}: \"from\" is {e.src}, which is not a principle label"
    unless arrows.any (·.1 == e.tgt) do
      throwError "separations: {e.path}: \"to\" is {e.tgt}, which is not a principle label"
    for y in fromX do
      for (wl, fromW) in arrows do
        let some z := fromW.find? (·.label == e.tgt) | continue
        let f : SepFact := { y := y.label, w := wl, entry := e, fwd := y.chain, bwd := z.chain }
        match out.findIdx? (fun g => g.y == f.y && g.w == f.w &&
            g.entry.conditions == f.entry.conditions) with
        | none => out := out.push f
        | some i => if f.size < out[i]!.size then out := out.set! i f
  for f in out do
    let some (_, fromY) := arrows.find? (·.1 == f.y) | continue
    if let some a := fromY.find? (·.label == f.w) then
      throwError "separations: CONFLICT: {f.y} does not imply {f.w} ({f.provenance}), but a \
        kernel-checked chain proves {f.y} → {f.w}: {chainLabel a.chain}"
  let labels := (← allPrinciples).map (·.1)
  let pos (l : String) : Nat := (labels.findIdx? (· == l)).getD labels.size
  return out.qsort fun a b => pos a.y < pos b.y || (pos a.y == pos b.y && pos a.w < pos b.w)

/-- One conclusion about the statement. -/
structure SepConclusion where
  /-- The principle the statement does not imply (R1), or that does not imply it (R2). -/
  other : String
  /-- The upper bound (R1) or floor principle (R2) the conclusion goes through. -/
  via : String
  /-- The kernel-checked chain between `via` and the statement. -/
  viaChain : List Edge
  /-- Universe specialization of the statement in that chain, if any. -/
  spec : List (Name × Level)
  fact : SepFact
  deriving Inhabited

/-- The separations section of a price report. -/
structure SepSection where
  dir : String := ""
  /-- `none`: the directory does not exist (distinct from a directory with no entries). -/
  entries : Option (Array Separation) := none
  /-- Non-implications between principles from UNCONDITIONAL entries. -/
  facts : Array SepFact := #[]
  /-- The statement does not imply `other` (R1 through an upper bound), unconditionally. -/
  notImplies : Array SepConclusion := #[]
  /-- `other` does not imply the statement (R2 through a floor principle), unconditionally. -/
  notImpliedBy : Array SepConclusion := #[]
  /-- The same three, from CONDITIONAL entries; each carries its entry's conditions. -/
  condFacts : Array SepFact := #[]
  condNotImplies : Array SepConclusion := #[]
  condNotImpliedBy : Array SepConclusion := #[]
  deriving Inhabited

/-- Add `c` unless a conclusion about the same principle, under the same conditions, with chains no
longer is present. On a tie, the shorter chain to the statement wins (a principle exact with the
statement first). -/
def addConclusion (xs : Array SepConclusion) (c : SepConclusion) : Array SepConclusion :=
  let sz (c : SepConclusion) := c.viaChain.length + c.fact.size
  match xs.findIdx? (fun d => d.other == c.other &&
      d.fact.entry.conditions == c.fact.entry.conditions) with
  | none => xs.push c
  | some i =>
    let d := xs[i]!
    if sz c < sz d || (sz c == sz d && c.viaChain.length < d.viaChain.length) then xs.set! i c
    else xs

/-- The statement's conclusions from `facts`: R1 through each kernel-checked upper bound, R2
through each kernel-checked floor principle. Each carries its fact's conditions. Throws on a
conclusion that a kernel-checked chain of the same specialization contradicts. -/
def statementConclusions (facts : Array SepFact) (fl ul : Array Answer) :
    MetaM (Array SepConclusion × Array SepConclusion) := do
  let mut notImplies : Array SepConclusion := #[]
  let mut notImpliedBy : Array SepConclusion := #[]
  for u in ul do
    for f in facts do
      unless f.y == u.label do continue
      if let some a := fl.find? fun a => a.label == f.w && a.spec == u.spec then
        throwError "separations: CONFLICT: the statement does not imply {f.w} (R1 through {u.label}; \
          {f.provenance}), but it is kernel-checked to imply it: {chainLabel a.chain}"
      notImplies := addConclusion notImplies
        { other := f.w, via := u.label, viaChain := u.chain, spec := u.spec, fact := f }
  for z in fl do
    for f in facts do
      unless f.w == z.label do continue
      if let some a := ul.find? fun a => a.label == f.y && a.spec == z.spec then
        throwError "separations: CONFLICT: {f.y} does not imply the statement (R2 through \
          {z.label}; {f.provenance}), but it is kernel-checked to imply it: {chainLabel a.chain}"
      notImpliedBy := addConclusion notImpliedBy
        { other := f.y, via := z.label, viaChain := z.chain, spec := z.spec, fact := f }
  let labels := (← allPrinciples).map (·.1)
  let pos (l : String) : Nat := (labels.findIdx? (· == l)).getD labels.size
  return (notImplies.qsort (pos ·.other < pos ·.other),
          notImpliedBy.qsort (pos ·.other < pos ·.other))

/-- Load the cited entries, close them under R1 and R2, and draw the statement's conclusions from
its kernel-checked upper bounds (R1) and floor (R2). A floor principle's own separations are
never carried to the statement: the statement may be stronger than its floor. -/
def separationSection (floor upper : Array Answer) (single : Array Edge) (idx : SearchIndex)
    (maxDepth maxNodes : Nat) (types : Array Expr) : MetaM SepSection := do
  let (dir, entries?) ← loadSeparationsFor (mindmap.separationsDir.get (← getOptions))
  let some entries := entries? | return { dir }
  if entries.isEmpty then return { dir, entries := some #[] }
  let arrows ← principleArrows single idx maxDepth maxNodes types
  let facts ← deriveSeparations (entries.filter (!·.isConditional)) arrows
  let condFacts ← deriveSeparations (entries.filter (·.isConditional)) arrows
  let fl := floor.filter (·.term?.isSome)
  let ul := upper.filter (·.term?.isSome)
  let (notImplies, notImpliedBy) ← statementConclusions facts fl ul
  let (condNotImplies, condNotImpliedBy) ← statementConclusions condFacts fl ul
  return { dir, entries := some entries, facts, notImplies, notImpliedBy, condFacts,
           condNotImplies, condNotImpliedBy }

/-- Upper bounds `B` with "the statement does not imply `B`": the statement is strictly below. -/
def SepSection.strictlyBelow (s : SepSection) (upperLabels : Array String) : Array String :=
  (s.notImplies.filter (upperLabels.contains ·.other)).map (·.other)

/-- Floor principles `A` with "`A` does not imply the statement": the statement is strictly above. -/
def SepSection.strictlyAbove (s : SepSection) (floorLabels : Array String) : Array String :=
  (s.notImpliedBy.filter (floorLabels.contains ·.other)).map (·.other)

def specNote (spec : List (Name × Level)) : String :=
  if spec.isEmpty then "" else
    s!" (for the statement specialized at {spec.map fun (p, l) => s!"{p} := {l}"})"

/-- The rendered section, one line per string. -/
def SepSection.lines (s : SepSection) (floorLabels upperLabels exact : Array String) :
    Array String := Id.run do
  let mut ls : Array String := #["separations (CITED, not kernel-checked):"]
  let some entries := s.entries
    | return ls.push s!"  not loaded: {s.dir} was not found (option mindmap.separationsDir \
        overrides); no separation is reported"
  let nCond := (entries.filter (·.isConditional)).size
  ls := ls.push s!"  {entries.size} cited entries ({nCond} conditional) in {s.dir}; \
    {s.facts.size} unconditional non-implications \
    between principles after closing under R1 (X → Y proved, X does not imply Z: Y does not \
    imply Z) and R2 (X does not imply Z, W → Z proved: X does not imply W). Each conclusion rests \
    on ONE cited entry, over that entry's base theory, plus kernel-checked chains"
  ls := ls.push "  the statement does not imply (R1 through an upper bound U, since U → statement):"
  if s.notImplies.isEmpty then ls := ls.push "    none derived (not evidence of an implication)"
  for c in s.notImplies do
    ls := ls.push s!"    {c.other}: R1 with {c.via} → statement by {chainLabel c.viaChain}\
      {specNote c.spec}; {c.via} does not imply {c.other}: {c.fact.provenance}"
  ls := ls.push "  principles that do not imply the statement (R2 through a floor principle Z, \
    since statement → Z):"
  if s.notImpliedBy.isEmpty then ls := ls.push "    none derived (not evidence of an implication)"
  for c in s.notImpliedBy do
    ls := ls.push s!"    {c.other}: R2 with statement → {c.via} by {chainLabel c.viaChain}\
      {specNote c.spec}; {c.other} does not imply {c.via}: {c.fact.provenance}"
  let below := s.strictlyBelow upperLabels
  let above := s.strictlyAbove floorLabels
  ls := ls.push s!"  strictly below upper bounds {below.toList}; strictly above floor principles \
    {above.toList}"
  for a in above do
    for b in below do
      ls := ls.push s!"  strictly between {a} and {b}"
  for p in exact do
    ls := ls.push s!"  exact at {p}: {p} is an upper bound and in the floor, so {p}'s separations \
      are the statement's (listed above)"
  ls := ls.push "  never used: a floor principle's own separations (the statement may be stronger \
    than its floor)"
  -- conditional entries: never above; their consequences carry the same conditions
  let condAll := s.condNotImplies.map (true, ·) ++ s.condNotImpliedBy.map (false, ·)
  let mut condSets : Array (Array String) := #[]
  for (_, c) in condAll do
    unless condSets.contains c.fact.entry.conditions do
      condSets := condSets.push c.fact.entry.conditions
  if condAll.isEmpty && nCond > 0 then
    ls := ls.push s!"  Conditional separations: {s.condFacts.size} between principles from \
      {nCond} conditional entries; none reaches the statement"
  for cs in condSets do
    ls := ls.push s!"  Conditional separations (hold only if: {"; ".intercalate cs.toList}; \
      derived ones carry the same conditions):"
    for (r1, c) in condAll do
      unless c.fact.entry.conditions == cs do continue
      if r1 then
        ls := ls.push s!"    the statement does not imply {c.other}: R1 with {c.via} → statement by \
          {chainLabel c.viaChain}{specNote c.spec}; {c.via} does not imply {c.other}: \
          {c.fact.provenance}"
      else
        ls := ls.push s!"    {c.other} does not imply the statement: R2 with statement → {c.via} by \
          {chainLabel c.viaChain}{specNote c.spec}; {c.other} does not imply {c.via}: \
          {c.fact.provenance}"
  let mut used : Array Separation := #[]
  for c in s.notImplies ++ s.notImpliedBy ++ s.condNotImplies ++ s.condNotImpliedBy do
    unless used.any (·.id == c.fact.entry.id) do used := used.push c.fact.entry
  unless used.isEmpty do
    ls := ls.push "  cited entries used:"
    for e in used.qsort (·.id < ·.id) do
      let venue := (e.venue.map (", " ++ ·)).getD ""
      let notes := (e.notes.map (" NOTES: " ++ ·)).getD ""
      let conds := if e.isConditional then
        s!" CONDITIONS (holds only if): {"; ".intercalate e.conditions.toList}" else ""
      ls := ls.push s!"    {e.id}: {e.src} does not imply {e.tgt}; base: {e.base}; {e.authors}, \
        {e.title} ({e.year}){venue}; located: {e.located}{conds}{notes}"
  return ls

/-! ## The carrier call-out

A proof's footprint says nothing about where a principle is needed if the STATEMENT already
depends on `Classical.choice`: a statement about Mathlib's `ℝ` mentions constants (the field
operations, `Real.pi`) whose definitions use choice. An edge whose witness states
something about those constants is outside the base for the same reason, so a search null may
say more about the carrier than about the statement. The call-out measures this: it collects the axiom footprint of the statement's
TYPE (never its proof) and names the constants through which axioms outside the base enter. It
reads definitions, not type names. -/

/-- The axiom footprint of a statement's type, and the constants that carry axioms outside the
base into it. -/
structure CarrierReport where
  /-- The footprint of the statement's type, sorted. -/
  axioms : Array Name := #[]
  /-- Those of `axioms` outside the base, sorted. -/
  outside : Array Name := #[]
  /-- Constants in the statement through which outside-base axioms enter, each with its
  outside-base axioms, sorted by name. These are the entry points in the statement, not the lemmas
  deep inside them where the axiom is used. Statement definitions (see `isStatementDef`)
  are unfolded, so a named statement reports what it is about rather than its own name. -/
  carriers : Array (Name × Array Name) := #[]
  deriving Inhabited

/-- A definition whose type is syntactically `… → Prop`: a statement or a predicate. Its value is
unfolded. (A type such as `Set α`, which is `α → Prop` only after unfolding, does not count.) -/
def isStatementDef (ci : ConstantInfo) : Bool :=
  ci matches .defnInfo _ && ci.type.getForallBody == .sort .zero

/-- Measure the carrier of statement `S` (see `CarrierReport`). -/
def carrierOf (S : Expr) : MetaM CarrierReport := do
  let base := baseAxioms (← getOptions)
  let env ← getEnv
  let axioms := ((← termFootprint S).toArray)
  let outside := axioms.filter (!base.contains ·)
  if outside.isEmpty then return { axioms, outside }
  let mut carriers : Array (Name × Array Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut queue : Array Name := S.getUsedConstants
  let mut i := 0
  while i < queue.size do
    let c := queue[i]!
    i := i + 1
    if seen.contains c then continue
    seen := seen.insert c
    let out := ((← footprint c).filter (!base.contains ·)).qsort (·.toString < ·.toString)
    if out.isEmpty then continue
    match env.find? c with
    | some ci =>
      if isStatementDef ci then
        if let some v := ci.value? then
          queue := queue ++ v.getUsedConstants
          continue
      carriers := carriers.push (c, out)
    | none => carriers := carriers.push (c, out)
  return { axioms, outside, carriers := carriers.qsort (·.1.toString < ·.1.toString) }

/-- A carrier constant as printed: a private name by its user-facing name (the JSON keeps the
full name). -/
def carrierName (n : Name) : Name := (privateToUserName? n).getD n

/-- "1 constant", "2 constants". -/
def constantsWord (n : Nat) : String := if n == 1 then "1 constant" else s!"{n} constants"

/-- The detail lines of the carrier section: one line per carrier constant, with its axioms
outside the base. -/
def CarrierReport.lines (c : CarrierReport) : Array String :=
  let head := "carrier (axioms of the statement's own type, not of any proof):"
  if c.outside.isEmpty then #[head, s!"  within the base: {c.axioms.toList}"] else
  #[head, s!"  the type uses {c.outside.toList} outside the base, through \
    {constantsWord c.carriers.size}:"] ++
    c.carriers.map fun (n, ax) => s!"    {carrierName n}: {ax.toList}"

/-- The carrier's part of the summary line. -/
def CarrierReport.summary (c : CarrierReport) : String :=
  if c.outside.isEmpty then "carrier within the base" else
  s!"CARRIER: the statement's type itself uses {c.outside.toList} through \
    {constantsWord c.carriers.size} (listed above). A witness whose own statement mentions them is outside the base \
    too, so a search null may reflect the carrier, not the statement; restating it over a carrier \
    within the base may price it (cf. LeanMindMap/Examples/CReal.lean)"

def CarrierReport.json (c : CarrierReport) : Json :=
  Json.mkObj [("statement_axioms", Json.arr (c.axioms.map (Json.str ∘ toString))),
    ("outside_base", Json.arr (c.outside.map (Json.str ∘ toString))),
    ("carriers", Json.arr (c.carriers.map fun (n, ax) => Json.mkObj [
      ("constant", Json.str (toString n)), ("axioms", Json.arr (ax.map (Json.str ∘ toString)))])),
    ("called_out", Json.bool !c.outside.isEmpty)]

/-- `S ↔ P ∧ Q`, kernel-checked, from the floor chains `S → P` and `S → Q` and a chain back. -/
structure ExactPair where
  a : String
  b : String
  /-- The chain of `P ∧ Q → S`. -/
  back : List Edge
  /-- The composed term of `P ∧ Q → S`, and the instance of `S` it is about. -/
  term : Expr
  stmtInst : Expr
  /-- Universe parameters of the statement that the chains specialized, with their values. -/
  spec : List (Name × Level) := []

def ExactPair.label (p : ExactPair) : String := s!"{p.a} ∧ {p.b}"

/-- Everything `#mindmap_price` computes, before rendering. -/
structure PriceResult where
  stmt : Expr
  /-- The axiom footprint of the statement's type and its carriers (see `CarrierReport`). -/
  carrier : CarrierReport := {}
  nEdges : Nat
  maxDepth : Nat
  maxNodes : Nat
  fwdSize : Nat
  bwdSize : Nat
  floor : Array Answer
  upper : Array Answer
  /-- Labels whose assembled `S ↔ P` passed the kernel. -/
  exact : Array String
  exactNotes : Array MessageData
  /-- `S ↔ P ∧ Q` for two floor principles; looked for only when the first search finds no exact
  principle. A pair stays listed next to a single principle that it is then found equivalent to. -/
  exactPairs : Array ExactPair := #[]
  condFloor : Array MessageData
  condUpper : Array MessageData
  /-- The named proof (if any), then outright proofs located, each with its axioms. -/
  proofs : Array (Name × Array Name)
  mineStats : MineStats := {}
  /-- For a type-quantified statement, its price at each instantiation: the instantiation, floor
  labels, upper-bound labels, and outright proofs located with their axioms. These answers hold
  for that instance only. -/
  instances : Array (String × Array String × Array String × Array (Name × Array Name)) := #[]
  /-- Matches or shape keys that exhausted their heartbeat budget during this query. -/
  timeouts : Nat := 0
  /-- Edges that matched during the search but were not traversed because their witness uses
  axioms outside the base set; each with those axioms. -/
  outsideBase : Array (String × Array Name) := #[]
  /-- Cited separations and what R1 and R2 give for the statement. -/
  seps : SepSection := {}
  /-- The module prefixes the query was scoped to (empty: everything outside the toolchain). -/
  scope : Array Name := #[]
  /-- Theorems this query did not mine because their budget ran out, sorted. -/
  notMined : Array Name := #[]
  stages : Array StageTime := #[]

/-- Labels of the answers whose composed proof passed the kernel. -/
def PriceResult.floorLabels (r : PriceResult) : Array String :=
  (r.floor.filter (·.term?.isSome)).map (·.label)

def PriceResult.upperLabels (r : PriceResult) : Array String :=
  (r.upper.filter (·.term?.isSome)).map (·.label)

/-- Exact answers: a principle on both sides, each side kernel-checked, then the iff checked. -/
def exactOf (floor upper : Array Answer) : MetaM (Array String × Array MessageData) := do
  let mut exact : Array String := #[]
  let mut exactNotes : Array MessageData := #[]
  for f in floor do
    let some u := upper.find? (·.label == f.label) | continue
    let (some tf, some tu) := (f.term?, u.term?) | continue
    let (P, _) ← principleStmt f.princ
    -- both directions must speak about the same universe instance of the statement
    unless f.stmtInst == u.stmtInst do
      exactNotes := exactNotes.push
        m!"  {f.label}: the two directions specialize the statement's universes differently"
      continue
    let Si := f.stmtInst
    let iffTy := mkApp2 (mkConst ``Iff) Si P
    let iffTm := mkApp4 (mkConst ``Iff.intro) Si P tf tu
    match ← kernelCheck iffTy iffTm with
    | none =>
      exact := exact.push f.label
      unless f.spec.isEmpty do
        exactNotes := exactNotes.push
          m!"  note: {f.label} is exact for the statement specialized at {f.spec.map fun (p, l) => m!"{p} := {l}"}"
    | some e => exactNotes := exactNotes.push m!"  {f.label}: FAILED to check the iff ({e})"
  return (exact, exactNotes)

/-- An edge's witness applied to one argument per hypothesis, at its own universe parameters. -/
def edgeApplyAll (ed : Edge) (args : Array Expr) : MetaM Expr := do
  let thm := ed.headTerm (ed.lps.map .param)
  match ed.kind with
  | .apply => return mkAppN thm args
  | k =>
    let base := mkAppN thm args.pop
    mkAppM (if k == .iffMp then ``Iff.mp else ``Iff.mpr) #[base, args.back!]

/-- The result of `x`, or its error as a message. Running out of recursion depth or heartbeats counts
as an error; an interrupt propagates. -/
def orError {α : Type} (x : MetaM α) : MetaM (Except MessageData α) :=
  tryCatchRuntimeEx (.ok <$> x) fun ex =>
    if ex.isInterrupt then throw ex else return .error ex.toMessageData

/-- Compose `chain` from the closed statement `P` to an instance of `S`, and check it: the term and
the instance of `S` it is about, or why it does not compose or the kernel refuses it. -/
def composeTo (P S : Expr) (Sps : List Name) (chain : List Edge) :
    MetaM (Except MessageData (Expr × Expr)) := do
  let r ← orError do
    let us ← mkFreshLevelMVars Sps.length
    let Si := S.instantiateLevelParams Sps us
    let t ← compose P Si chain
    for (u, p) in us.zip Sps do
      if let .mvar m ← instantiateLevelMVars u then assignLevelMVar m (.param p)
    return (zeroLevelMVars (← instantiateMVars t), zeroLevelMVars (← instantiateMVars Si))
  match r with
  | .error e => return .error e
  | .ok (t, Si) =>
    match ← kernelCheck (mkForall `h .default P Si) t with
    | none => return .ok (t, Si)
    | some e => return .error e

/-- A chain that was located but does not compose or check: for the pair `a ∧ b`, or for the single
principle `a` when `b` is `a`. -/
structure FailedChain where
  a : String
  b : String
  error : MessageData
  chain : List Edge

def FailedChain.isPair (f : FailedChain) : Bool := f.a != f.b

/-- What failed, without the reason. -/
def FailedChain.label (f : FailedChain) : String := if f.isPair then s!"{f.a} ∧ {f.b}" else f.a

def FailedChain.chainText (f : FailedChain) : String :=
  s!"{if f.isPair then "chain back" else "chain"}: {chainLabel f.chain}"

/-- `P ∧ Q → S` for two principles `P` and `Q`, with its chain; the term is kernel-checked. -/
structure ConjUpper where
  a : String
  b : String
  chain : List Edge
  term : Expr
  stmtInst : Expr

/-- Backward-search nodes that are (or unfold to) a conjunction of two principles, as kernel-checked
`P ∧ Q → S`, and those whose chain does not compose or check. -/
def conjUppers (S : Expr) (Sps : List Name) (nodes : Array Node) (es : Array Edge) :
    MetaM (Array ConjUpper × Array FailedChain) := do
  let princs ← allPrinciples
  let mut out := #[]
  let mut failed : Array FailedChain := #[]
  for k in [0:nodes.size] do
    -- a definition that unfolds to a conjunction counts, as in the forward search
    let e := (← whnfWithin nodes[k]!.e).getD nodes[k]!.e
    unless e.isAppOfArity ``And 2 && !e.hasLooseBVars do continue
    let mut la : Option (String × Expr) := none
    let mut lb : Option (String × Expr) := none
    for (l, pn) in princs do
      let (P, Pps) ← principleStmt pn
      unless Pps.isEmpty do continue
      if la.isNone then
        if ← stmtMatch e.appFn!.appArg! nodes[k]!.lps P [] then la := some (l, P)
      if lb.isNone then
        if ← stmtMatch e.appArg! nodes[k]!.lps P [] then lb := some (l, P)
    let (some (a, PA), some (b, PB)) := (la, lb) | continue
    let chain := (pathBack nodes k).map (es[·]!)
    match ← composeTo (mkApp2 (mkConst ``And) PA PB) S Sps chain with
    | .ok (term, stmtInst) => out := out.push { a, b, chain, term, stmtInst }
    | .error error => failed := failed.push { a, b, error, chain }
  return (out, failed)

/-- `P → Q → R` as one edge `P ∧ Q → R`. -/
def curryEdge (ed : Edge) (P Q : Expr) : MetaM (Option Edge) := do
  let conj := mkApp2 (mkConst ``And) P Q
  let r ← orError <| withLocalDeclD `h conj fun h => do
    mkLambdaFVars #[h] (← edgeApplyAll ed #[mkApp3 (mkConst ``And.left) P Q h,
      mkApp3 (mkConst ``And.right) P Q h])
  let .ok head := r | return none
  -- the label is the lemma's own, with its `.mp` or `.mpr`
  return some { src := combineStep, lps := ed.lps, hyps := #[conj], concl := ed.concl,
                head? := some head, note := edgeLabel ed }

/-- `P ∧ Q → S` as one edge `P → Q → S`, so that a search from `P` can use it. -/
def splitEdge (P Q S term : Expr) (lps : List Name) (chain : List Edge) : Edge :=
  { src := combineStep, lps, hyps := #[P, Q], concl := S, note := chainLabel chain,
    head? := some (.lam `p P (.lam `q Q (mkApp term
      (mkApp4 (mkConst ``And.intro) P Q (.bvar 1) (.bvar 0))) .default) .default) }

/-- `X → P ∧ Q` from proofs `tp : X → P` and `tq : X → Q`, as one edge. -/
def joinEdge (X : Expr) (lps : List Name) (P Q tp tq : Expr) (note : String) : Edge :=
  { src := combineStep, lps, hyps := #[X], concl := mkApp2 (mkConst ``And) P Q, note,
    head? := some (.lam `h X (mkApp4 (mkConst ``And.intro) P Q (mkApp tp (.bvar 0))
      (mkApp tq (.bvar 0))) .default) }

/-- Refused edges by label, each once, with their axioms outside the base. -/
def outsideLabels (eds : Array Edge) : MetaM (Array (String × Array Name)) := do
  let mut out : Array (String × Array Name) := #[]
  for ed in eds do
    let l := edgeLabel ed
    unless out.any (·.1 == l) do out := out.push (l, (← edgeStatus ed).2)
  return out

/-- The answers of a first search, then those that a repeated search with more edges adds. The first
ones keep their chains (the new edges can offer a detour), and stay when the repeated search does not
reach them again (at the node bound, new edges can crowd out old answers). -/
def mergeAnswers (old new : Array Answer) : Array Answer :=
  let kept := old.filter (·.term?.isSome)
  kept ++ new.filter fun a => !kept.any (·.label == a.label)

/-- What two floor principles prove together. -/
structure PairResult where
  pairs : Array ExactPair := #[]
  /-- For each single principle `R` that an exact pair amounts to, the direction `S → R` or `R → S`
  that was not already located, as a kernel-checked edge. A search that also has these edges finds
  `R` exact, with what `R` implies and what implies `R`. -/
  links : Array Edge := #[]
  notes : Array MessageData := #[]
  /-- Chains that were located but do not compose or check, for no pair or principle that was
  reported by another chain. -/
  failed : Array FailedChain := #[]
  /-- Matched edges whose witness is outside the base. -/
  refused : Array Edge := #[]

/-- What `singlesOf` needs beyond the pair, shared between the pairs of one statement. -/
structure PairCtx where
  single : Array Edge
  idx : SearchIndex
  maxDepth : Nat
  maxNodes : Nat
  types : Array Expr
  /-- The two-hypothesis edges whose hypotheses are both principles that a pair may use. -/
  lemmas : Array Edge
  /-- What each principle searched so far implies, with the refused edges its search met. -/
  arrows : IO.Ref (Array (String × Array Answer × Array Edge))

/-- The two-hypothesis edges with both hypotheses among `ps`. -/
def lemmasAmong (edges : Array Edge) (ps : Array Expr) : MetaM (Array Edge) :=
  edges.filterM fun ed => do
    unless ed.hyps.size == 2 do return false
    let among (h : Expr) := ps.anyM fun P => stmtMatch h ed.lps P []
    return (← among ed.hyps[0]!) && (← among ed.hyps[1]!)

/-- What the principle `R` implies, searched once. -/
def PairCtx.from (c : PairCtx) (label : String) (R : Expr) : MetaM (Array Answer × Array Edge) := do
  if let some (_, r) := (← c.arrows.get).find? (·.1 == label) then return r
  let (ns, out, es) ← search R [] c.single c.idx true c.maxDepth c.maxNodes c.types
  let r := (← answers R [] ns es true, out.map (es[·]!))
  c.arrows.modify (·.push (label, r))
  return r

/-- The single principles `R` that an exact pair `S ↔ P ∧ Q` amounts to: `P ∧ Q → R` is proved, and
either `R → S` is already located or `R` proves both `P` and `Q`. `R` may be `P` itself, when `P`
proves `Q`. `P ∧ Q → R` is searched from the conjunction and from each lemma `P → Q → X`, never from
a lemma that needs a consequence of `P` or `Q`. Returns the missing directions as edges, the
principles they concern, the refused edges it met, and the principles whose chain does not compose or
check. `located` holds the labels of the floor and
of the upper bounds already found. -/
def singlesOf (c : PairCtx) (Sps : List Name) (located : Array String × Array String)
    (fa fb : Answer) (back : ConjUpper) :
    MetaM (Array Edge × Array String × Array Edge × Array FailedChain) := do
  let (P, _) ← principleStmt fa.princ
  let (Q, _) ← principleStmt fb.princ
  let Si := back.stmtInst
  let conj := mkApp2 (mkConst ``And) P Q
  let part (l : String) (ch : List Edge) : String := if ch.isEmpty then l else chainLabel ch
  let note (a b : List Edge) := s!"{fa.label} ∧ {fb.label} [{part fa.label a}; {part fb.label b}]"
  let join := joinEdge Si Sps P Q fa.term?.get! fb.term?.get! (note fa.chain fb.chain)
  let link (X Y t : Expr) (chain : List Edge) : Edge :=
    { src := combineStep, lps := Sps, hyps := #[X], concl := Y, head? := some t, note := chainLabel chain }
  let mut refused : Array Edge := #[]
  let mut starts : Array (Expr × List Edge) := #[(conj, [])]
  for ed in c.lemmas do
    if ed.concl.hasLevelParam then continue
    let is (i : Nat) (X : Expr) := stmtMatch ed.hyps[i]! ed.lps X []
    let straight := (← is 0 P) && (← is 1 Q)
    unless straight || ((← is 0 Q) && (← is 1 P)) do continue
    unless (← edgeStatus ed).1 do refused := refused.push ed; continue
    if straight then
      if let some e ← curryEdge ed P Q then starts := starts.push (ed.concl, [e])
    else
      -- the hypotheses come in the other order: swap the parts first
      let swap : Edge := { src := ``And.symm, lps := [], hyps := #[conj],
                           concl := mkApp2 (mkConst ``And) Q P,
                           head? := some (mkApp2 (mkConst ``And.symm) P Q) }
      if let some e ← curryEdge ed Q P then starts := starts.push (ed.concl, [swap, e])
  let mut links : Array Edge := #[]
  let mut found : Array String := #[]
  let mut done : Array String := #[]
  let mut failed : Array FailedChain := #[]
  let fail (l : String) (error : MessageData) (chain : List Edge) : FailedChain :=
    { a := l, b := l, error, chain }
  for (start, pre) in starts do
    let (nodes, out, es) ← search start [] c.single c.idx true c.maxDepth c.maxNodes c.types
    refused := refused ++ out.map (es[·]!)
    for r in ← answers start [] nodes es true do
      if r.term?.isNone || done.contains r.label then continue
      done := done.push r.label
      let (R, Rps) ← principleStmt r.princ
      unless Rps.isEmpty do continue
      let mut new : Array Edge := #[]
      -- `R → S`, through both parts
      unless located.2.contains r.label do
        let (as, out) ← c.from r.label R
        refused := refused ++ out
        let get (l : String) := as.find? fun x => x.label == l && x.term?.isSome
        let (some ra, some rb) := (get fa.label, get fb.label) | continue
        let e := joinEdge R [] P Q ra.term?.get! rb.term?.get! (note ra.chain rb.chain)
        let t := Expr.lam `h R (mkApp back.term (mkApp e.head?.get! (.bvar 0)).headBeta) .default
        if let some err ← kernelCheck (mkForall `h .default R Si) t then
          failed := failed.push (fail r.label err (e :: back.chain))
          continue
        new := new.push (link R Si t (e :: back.chain))
      unless located.1.contains r.label do
        let chain := join :: pre ++ r.chain
        match ← orError do return zeroLevelMVars (← instantiateMVars (← compose Si R chain)) with
        | .error err =>
          failed := failed.push (fail r.label err chain)
          continue
        | .ok t =>
          if let some err ← kernelCheck (mkForall `h .default Si R) t then
            failed := failed.push (fail r.label err chain)
            continue
          new := new.push (link Si R t chain)
      unless new.isEmpty do
        links := links ++ new
        found := found.push r.label
  return (links, found, refused, failed)

/-- The exact pairs of a statement with no exact principle: for floor principles `P` and `Q`,
neither an upper bound on its own, a proof of `P ∧ Q → S` read off a conjunction that the backward
search reached, or off a two-hypothesis edge `P → Q → R` whose conclusion it reached. Nothing is
reported without a kernel-checked proof of the whole iff. A pair with one part that proves the other
is not reported: that part is exact on its own (see `singlesOf`). -/
def pairsOf (S : Expr) (Sps : List Name) (floor upper : Array Answer) (edges single : Array Edge)
    (idx : SearchIndex) (bwd : Array Node) (bE : Array Edge) (maxDepth maxNodes : Nat)
    (types : Array Expr) : MetaM PairResult := do
  let labels (as : Array Answer) := (as.filter (·.term?.isSome)).map (·.label)
  let located := (labels floor, labels upper)
  let mut fl : Array (Answer × Expr) := #[]
  for a in floor do
    let (P, Pps) ← principleStmt a.princ
    if a.term?.isSome && Pps.isEmpty && !located.2.contains a.label then fl := fl.push (a, P)
  if fl.size < 2 then return {}
  let partOf (e : Expr) (lps : List Name) : MetaM (Option (Answer × Expr)) :=
    fl.findM? fun (_, P) => stmtMatch e lps P []
  let mut refused : Array Edge := #[]
  let (uppers0, failed0) ← conjUppers S Sps bwd bE
  let mut uppers := uppers0
  let isPart (l : String) := fl.any fun (x, _) => x.label == l
  let mut failed := failed0.filter fun f => f.isPair && isPart f.a && isPart f.b
  let mut failedSingles : Array FailedChain := #[]
  for ed in edges do
    unless ed.hyps.size == 2 do continue
    let ck ← if idx.enabled then ed.conclKey else pure wildKey
    let some k ← bwd.size.foldM (init := none) (fun i _ acc => do
        if acc.isSome then return acc
        unless keysCompatible ck bwd[i]!.key do return none
        if ← stmtMatch ed.concl ed.lps bwd[i]!.e bwd[i]!.lps then return some i else return none)
      | continue
    let some (fa, P) ← partOf ed.hyps[0]! ed.lps | continue
    let some (fb, Q) ← partOf ed.hyps[1]! ed.lps | continue
    if fa.label == fb.label then continue
    unless (← edgeStatus ed).1 do refused := refused.push ed; continue
    let some step ← curryEdge ed P Q | continue
    let chain := step :: (pathBack bwd k).map (bE[·]!)
    match ← composeTo (mkApp2 (mkConst ``And) P Q) S Sps chain with
    | .ok (term, stmtInst) =>
      uppers := uppers.push { a := fa.label, b := fb.label, chain, term, stmtInst }
    | .error error => failed := failed.push { a := fa.label, b := fb.label, error, chain }
  let mut pairs : Array ExactPair := #[]
  let mut links : Array Edge := #[]
  -- the single principles that a pair amounts to
  let mut found : Array String := #[]
  let mut ctx? : Option PairCtx := none
  let mut mismatched : Array (String × String) := #[]
  let same (a b c d : String) := (a == c && b == d) || (a == d && b == c)
  for u in uppers do
    if u.a == u.b || pairs.any (fun p => same p.a p.b u.a u.b) then continue
    if found.contains u.a || found.contains u.b then continue
    let at? (l : String) := fl.find? fun (x, _) => x.label == l
    let (some (fa, P), some (fb, Q)) := (at? u.a, at? u.b) | continue
    let Si := u.stmtInst
    -- all three proofs must speak about the same universe instance of the statement
    unless fa.stmtInst == Si && fb.stmtInst == Si do
      unless mismatched.any (fun (a, b) => same a b u.a u.b) do
        mismatched := mismatched.push (u.a, u.b)
      continue
    let conj := mkApp2 (mkConst ``And) P Q
    let mp := (joinEdge Si Sps P Q fa.term?.get! fb.term?.get! "").head?.get!
    let iffTm := mkApp4 (mkConst ``Iff.intro) Si conj mp u.term
    if let some e ← kernelCheck (mkApp2 (mkConst ``Iff) Si conj) iffTm then
      failed := failed.push { a := u.a, b := u.b, error := e, chain := u.chain }
      continue
    pairs := pairs.push { a := u.a, b := u.b, back := u.chain, term := u.term, stmtInst := Si,
                          spec := fa.spec }
    let ctx ← match ctx? with
      | some c => pure c
      | none => pure { single, idx, maxDepth, maxNodes, types, lemmas := ← lemmasAmong edges (fl.map (·.2)),
                       arrows := ← IO.mkRef #[] }
    ctx? := some ctx
    let (ls, new, out, bad) ← singlesOf ctx Sps (located.1 ++ found, located.2 ++ found) fa fb u
    links := links ++ ls
    found := found ++ new
    refused := refused ++ out
    failedSingles := failedSingles ++ bad
  let notes := (mismatched.filter fun (a, b) => !pairs.any (fun p => same p.a p.b a b)).map
    fun (a, b) => m!"  {a} ∧ {b}: the directions specialize the statement's universes differently"
  let single' := found
  let mut told : Array (String × String) := #[]
  let mut toTell : Array FailedChain := #[]
  for f in failed do
    if pairs.any (fun p => same p.a p.b f.a f.b) || told.any (fun (c, d) => same c d f.a f.b) then
      continue
    told := told.push (f.a, f.b)
    toTell := toTell.push f
  for f in failedSingles do
    if found.contains f.a || told.contains (f.a, f.a) then continue
    told := told.push (f.a, f.a)
    toTell := toTell.push f
  pairs := pairs.filter fun p => !single'.contains p.a && !single'.contains p.b
  return { pairs, links, notes, failed := toTell, refused }

/-- Conditional answers from multi-hypothesis edges. -/
def conditionals (edges : Array Edge) (fwd bwd : Array Node) :
    MetaM (Array MessageData × Array MessageData) := do
  let princs ← allPrinciples
  let isPrinciple (e : Expr) (lps : List Name) : MetaM (Option String) := do
    for (l, n) in princs do
      let (P, Pps) ← principleStmt n
      if ← stmtMatch e lps P Pps then return some l
    return none
  let mut condFloor : Array MessageData := #[]
  let mut condUpper : Array MessageData := #[]
  for ed in edges do
    if ed.hyps.size < 2 then continue
    unless (← edgeStatus ed).1 do continue
    if let some q ← isPrinciple ed.concl ed.lps then
      for i in [0:ed.hyps.size] do
        let mut hit := false
        for n in fwd do
          if ← stmtMatch ed.hyps[i]! ed.lps n.e n.lps then hit := true; break
        if hit then
          let side := (ed.hyps.eraseIdx! i).toList.map fun h => m!"{h}"
          condFloor := condFloor.push m!"  {q} by {edgeLabel ed} given {side}"
          break
    let mut reaches := false
    for n in bwd do
      if ← stmtMatch ed.concl ed.lps n.e n.lps then reaches := true; break
    if reaches then
      let hp ← ed.hyps.mapM (isPrinciple · ed.lps)
      if hp.any Option.isSome then
        let named := hp.filterMap id
        let side := ((ed.hyps.zip hp).filter (·.2.isNone)).toList.map fun (h, _) => m!"{h}"
        condUpper := condUpper.push m!"  {named.toList} by {edgeLabel ed} given {side}"
  return (condFloor, condUpper)

/-- The named proof, then up to five outright proofs located, each with its axioms. -/
def outrightProofs (S : Expr) (Sps : List Name) (proof? : Option Name) (edges : Array Edge)
    (useIndex : Bool) : MetaM (Array (Name × Array Name)) := do
  let sk ← if useIndex then shapeKeySafe S Sps else pure wildKey
  let mut proofs : Array (Name × Array Name) := #[]
  if let some n := proof? then proofs := proofs.push (n, ← collectAxioms n)
  let mut found : Nat := 0
  for ed in edges do
    if found ≥ 5 then break
    -- an instantiated theorem is named with its instantiation, and priced with its instances
    let nm := if ed.note.isEmpty then ed.src else Name.mkSimple (edgeLabel ed)
    if ed.hyps.isEmpty && !proofs.any (·.1 == nm) && (proof? != some ed.src) then
      if sk != wildKey then
        unless keysCompatible sk (← ed.conclKey) do continue
      if ← stmtMatch ed.concl ed.lps S Sps then
        let ax ← if ed.head?.isNone then collectAxioms ed.src else edgeFootprint ed
        proofs := proofs.push (nm, ax)
        found := found + 1
  return proofs

/-- Price statement `S` (with optional named proof). -/
def priceCompute (S : Expr) (Sps : List Name) (proof? : Option Name) (prefixes : Array Name) :
    MetaM PriceResult := do
  let what := s!"price {proof?.getD (S.constName?.getD `statement)}"
  logCommand what <| withPerStepBudgets do
  let opts ← getOptions
  let maxDepth := mindmap.maxDepth.get opts
  let maxNodes := mindmap.maxNodes.get opts
  let useIndex := mindmap.index.get opts
  let timeouts0 ← timeoutStats.get
  let mine0 ← mineTimeoutStats.get
  let inst0 ← instTimeoutStats.get
  let mineNames0 := (← mineTimeoutNames.get).size
  -- the statement's own footprint, measured first (footprints are memoized for the search)
  let (carrier, tCarrier) ← timed (log := what) "0. carrier (statement type footprint)" (carrierOf S)
  let types ← if mindmap.instantiate.get opts then instanceTypes else pure #[]
  let ((edges, mineStats), tMine) ← timed (log := what) "a. scan + mine" (mineEdgesStats prefixes types)
  let single := edges.filter (·.hyps.size == 1)
  let (idx, tIdx) ← timed (log := what) "e. shape-key index build" (buildIndex single useIndex)
  let (((fwd, fOut, fEdges), (bwd, bOut, bEdges)), tClose) ← timed (log := what) "c. closure (fwd + bwd search)" do
    return (← search S Sps single idx true maxDepth maxNodes types,
            ← search S Sps single idx false maxDepth maxNodes types)
  let ((floor, upper), tAns) ← timed (log := what) "d. principle match + compose + kernel" do
    return (← answers S Sps fwd fEdges true, ← answers S Sps bwd bEdges false)
  let refused := fOut.map (fEdges[·]!) ++ bOut.map (bEdges[·]!)
  let ((fwd, bwd, floor, upper, exact, exactNotes, pairs, refused), tExact) ←
      timed (log := what) "d'. exact iff + kernel, exact pairs" do
    let (exact, notes) ← exactOf floor upper
    unless exact.isEmpty do return (fwd, bwd, floor, upper, exact, notes, #[], refused)
    let pr ← pairsOf S Sps floor upper edges single idx bwd bEdges maxDepth maxNodes types
    let refused := refused ++ pr.refused
    let failLines (fs : Array FailedChain) := fs.map fun f =>
      m!"  {f.label}: FAILED to check ({f.error}); {f.chainText}"
    if pr.links.isEmpty then
      return (fwd, bwd, floor, upper, exact, notes ++ pr.notes ++ failLines pr.failed, pr.pairs, refused)
    -- a pair amounts to one principle: search again with that known (first, so that the node bound
    -- cannot cut it off)
    let single := pr.links ++ single
    let idx ← buildIndex single useIndex
    let (fwd, fOut, fEdges) ← search S Sps single idx true maxDepth maxNodes types
    let (bwd, bOut, bEdges) ← search S Sps single idx false maxDepth maxNodes types
    let floor := mergeAnswers floor (← answers S Sps fwd fEdges true)
    let upper := mergeAnswers upper (← answers S Sps bwd bEdges false)
    let (exact, notes) ← exactOf floor upper
    -- the second search can find that one part is enough
    let alone (l : String) := upper.any fun u => u.label == l && u.term?.isSome
    -- nor is a principle reported as failed when the second search finds it exact
    let failed := pr.failed.filter fun f => f.isPair || !exact.contains f.a
    return (fwd, bwd, floor, upper, exact, notes ++ pr.notes ++ failLines failed,
      pr.pairs.filter fun p => !alone p.a && !alone p.b,
      refused ++ fOut.map (fEdges[·]!) ++ bOut.map (bEdges[·]!))
  let outsideBase ← outsideLabels refused
  let ((condFloor, condUpper), tCond) ← timed (log := what) "b. conditional matching" (conditionals edges fwd bwd)
  let (proofs, tOut) ← timed (log := what) "b'. outright-proof matching"
    (outrightProofs S Sps proof? edges useIndex)
  -- each instance of a type-quantified statement, priced on its own
  let (instances, tInst) ← timed (log := what) "f. instances of the statement" do
    let mut out := #[]
    for i in ← (try leadingInstances S Sps types catch _ => pure #[]) do
      let (fn, _, fe) ← search i.ty i.lps single idx true maxDepth maxNodes types
      let (bn, _, be) ← search i.ty i.lps single idx false maxDepth maxNodes types
      let fl := ((← answers i.ty i.lps fn fe true).filter (·.term?.isSome)).map (·.label)
      let ul := ((← answers i.ty i.lps bn be false).filter (·.term?.isSome)).map (·.label)
      -- the statement's own proof, instantiated, is not news about the instance
      let pr ← (← outrightProofs i.ty i.lps none edges useIndex).filterM fun (n, _) =>
        return !(proof?.any fun p => (toString n).startsWith (toString p ++ " (instantiated"))
      out := out.push (i.note, fl, ul, pr)
    return out
  let (seps, tSep) ← timed (log := what) "g. separations (cited)"
    (separationSection floor upper single idx maxDepth maxNodes types)
  let timeouts := (← timeoutStats.get) - timeouts0 + ((← mineTimeoutStats.get) - mine0) +
    ((← instTimeoutStats.get) - inst0)
  return { stmt := S, carrier, nEdges := edges.size, maxDepth, maxNodes, fwdSize := fwd.size,
           bwdSize := bwd.size, floor, upper, exact, exactNotes, exactPairs := pairs, condFloor,
           condUpper, proofs,
           mineStats, timeouts, outsideBase, instances, seps, scope := prefixes,
           notMined := ((← mineTimeoutNames.get).extract mineNames0).qsort
             (·.toString < ·.toString),
           stages := #[tCarrier, tMine, tIdx, tClose, tAns, tExact, tCond, tOut, tInst, tSep] }

/-- The edge-cache line of a report, when a cache was imported. -/
def MineStats.cacheLine (ms : MineStats) : Option String :=
  if ms.cachedModules == 0 && ms.refusedModules == 0 then none else
  some (s!"edge cache: {countWord ms.cachedModules "module"} read from the cache" ++
    (if ms.refusedModules == 0 then "" else
      s!"; {countWord ms.refusedModules "entry" "entries"} REFUSED (mined in another context: other imports or \
        module contents, instances, reducibility settings, instantiation types or budget options) \
        and mined live. Remedies: `lake build MindMapCache` when a module changed; \
        `lake lean` instead of `lake env lean` when the package sets options in its lakefile; \
        regenerating with `lake exe mindmap-cache` when this file imports other modules than the \
        jobs. Instances, options and `open`s of this file itself cannot be cached: move them \
        into an imported module") ++
    ((ms.cacheUnusable.map (s!"; no entry could be checked ({·})")).getD ""))

/-- The JSON warning for mined theorems not instantiated (see `mindmap.instantiateMinedMax`). -/
def instSkippedJson : Option (Nat × Nat) → Array Json
  | none => #[]
  | some (n, cap) => #[Json.mkObj [
      ("kind", Json.str "mined_instantiation_skipped"), ("theorems_in_scope", (n : Json)),
      ("limit", (cap : Json)), ("option", Json.str "mindmap.instantiateMinedMax"),
      ("effect", Json.str "answers through an instance of a mined theorem are not searched; \
        every search null may be incomplete")]]

/-- Render a result. Every empty section is labelled a search null. -/
def PriceResult.render (r : PriceResult) : MetaM MessageData := do
  let null := nullLine r.nEdges r.maxDepth r.maxNodes
  let section_ (title : String) (xs : Array MessageData) : MessageData :=
    m!"{title}\n" ++ (if xs.isEmpty then m!"  {null}" else MessageData.joinSep xs.toList "\n")
  let proofLines := r.proofs.map fun (n, ax) => m!"  {n}: {ax}"
  let floorLines ← r.floor.mapM answerLine
  let upperLines ← r.upper.mapM answerLine
  let pairLines ← r.exactPairs.mapM fun p => do
    return m!"  {p.label}: exact pair, the iff with both principles together \
      is kernel-checked{specNote p.spec}, and neither is a located upper bound alone; \
      chain axioms {← chainAxioms p.back}; composed term axioms {← termFootprint p.term}; \
      chain back: {if p.back.isEmpty then "(the statement unfolds to the conjunction)"
        else chainLabel p.back}"
  let exactLines := r.exact.map (fun l => m!"  {l}: both chains and the assembled iff kernel-checked")
    ++ pairLines ++ r.exactNotes
  let warn : MessageData := if r.timeouts == 0 then m!"" else
    m!"WARNING: {r.timeouts} statement matches, theorem minings or instance syntheses exhausted their heartbeat budget \
      (mindmap.matchHeartbeats) and were treated as no match; every search null below may be \
      incomplete\n"
  let instNote : Option String := r.mineStats.instSkipped.map fun (n, cap) =>
    s!"mined theorems NOT instantiated: {n} theorems to mine{if r.mineStats.cachedModules > 0
      then " (besides the modules read from the cache, which are instantiated)" else ""}, above \
      mindmap.instantiateMinedMax = {cap}; an answer through an instance of a mined theorem is \
      not searched, so a search null may be incomplete (raise the option, or 0 for no limit)"
  let warn := warn ++ (instNote.map (m!"WARNING: {·}\n")).getD m!""
  -- detail scrolls up; the last line is the summary
  let labels (xs : Array String) : String := if xs.isEmpty then "none located" else s!"{xs.toList}"
  let summary := s!"summary: floor {labels r.floorLabels}; upper bounds {labels r.upperLabels}; \
    exact {labels (r.exact ++ r.exactPairs.map (·.label))}; {r.carrier.summary}" ++
    (if r.mineStats.instSkipped.isSome then "; mined theorems NOT instantiated (see the warning above)"
     else "")
  return m!"mind map price of {r.stmt}\n" ++ warn ++
    section_ "proof axioms (the named proof, then outright proofs located):" proofLines ++ "\n" ++
    section_ "floor (principles the statement implies):" floorLines ++ "\n" ++
    section_ "upper bounds (principles that imply the statement):" upperLines ++ "\n" ++
    section_ "exact:" exactLines ++ "\n" ++
    section_ "conditional floor (with side hypotheses):" r.condFloor ++ "\n" ++
    section_ "conditional upper bounds (with side hypotheses):" r.condUpper ++ "\n" ++
    (if r.instances.isEmpty then m!"" else
      m!"instances (each answer holds for that instance only, never for the statement):\n" ++
      MessageData.joinSep (r.instances.toList.map fun (note, fl, ul, pr) =>
        m!"  {note}: floor {fl}; upper bounds {ul}; outright proofs \
          {pr.toList.map fun (n, ax) => m!"{n} {ax}"}") "\n" ++ "\n") ++
    m!"{"\n".intercalate (r.seps.lines r.floorLabels r.upperLabels r.exact).toList}\n" ++
    m!"base axioms:{baseAxioms (← getOptions)}" ++
    (if mindmap.allowOutsideBase.get (← getOptions) then m!" (outside-base edges ALLOWED)" else m!"") ++
    (if r.outsideBase.isEmpty then m!"; no matched edge was outside the base\n" else
      m!"; matched edges NOT used (witness outside the base):\n" ++
      MessageData.joinSep (r.outsideBase.toList.map fun (l, ax) => m!"  {l}: uses {ax}") "\n" ++ "\n") ++
    m!"visited: {r.fwdSize} statements forward, {r.bwdSize} backward" ++
    (match r.mineStats.cacheLine with
     | none => m!""
     | some l => m!"\n{l}") ++
    (if mindmap.profile.get (← getOptions) then
      m!"\nprofile: scan visited {r.mineStats.visited} constants, inspected \
        {r.mineStats.inspected} theorems, kept {r.mineStats.edges} edges\n" ++
      MessageData.joinSep (r.stages.toList.map fun s =>
        m!"  {s.name}: {s.ms} ms (matching {s.matchCalls} calls / {s.matchMs} ms; \
          kernel {s.kernelCalls} calls / {s.kernelMs} ms)") "\n"
    else m!"") ++
    m!"\n{"\n".intercalate r.carrier.lines.toList}\n{summary}"

/-- Resolve an identifier to the statement it names or proves. -/
def statementOf (n : Name) : MetaM (Expr × List Name × Option Name) := do
  let ci ← getConstInfo n
  if ci.type == .sort .zero then
    return (mkConst n (ci.levelParams.map .param), ci.levelParams, none)
  else if ← isProp ci.type then
    return (ci.type, ci.levelParams, some n)
  else
    throwError "{n} is neither a statement (a constant of type Prop) nor a proof of one"

/-- Price the statement named or proved by `n`. -/
def priceOf (n : Name) (prefixes : Array Name := #[]) : MetaM PriceResult := do
  let (S, Sps, proof?) ← statementOf n
  priceCompute S Sps proof? prefixes

/-- `#mindmap_price S` or `#mindmap_price S in Mod.Prefix …`. -/
syntax (name := mindmapPrice) "#mindmap_price " ident (" in " ident+)? : command

@[command_elab mindmapPrice] def elabMindmapPrice : CommandElab := fun stx => do
  let id := stx[1]
  let prefixes : Array Name :=
    if stx[2].getNumArgs > 0 then stx[2][1].getArgs.map (·.getId) else #[]
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    logInfo (← (← priceOf n prefixes).render)

/-- `mindmap_principle "label" decl` registers `decl : Prop` as a principle. -/
syntax (name := mindmapPrinciple) "mindmap_principle " str ident : command

@[command_elab mindmapPrinciple] def elabMindmapPrinciple : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD ""
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let ci ← getConstInfo n
  unless ci.type == .sort .zero do throwError "{n} is not a constant of type Prop"
  modifyEnv (principleExt.addEntry · (label, n))

/-! ## Slice reports

A slice report prices a whole library slice at once, from the principles' side: for each
principle `P`, the statements located that imply `P` (P is in their floor) and the statements
located that `P` implies (P is one of their upper bounds), each with its chain. Its text is
deterministic (no timings), so a saved copy serves as a golden baseline for regression diffs. -/

/-- One statement on one line, whitespace collapsed. -/
def oneLine (e : Expr) : MetaM String := do
  let s := toString (← ppExpr e)
  return " ".intercalate ((s.splitOn "\n").map (fun l => l.replace "  " " ")) |>.replace "  " " "

/-- The deterministic report lines for the slice given by `prefixes`. -/
def sliceReport (prefixes : Array Name) : MetaM (Array String) := withPerStepBudgets do
  let opts ← getOptions
  let maxDepth := mindmap.maxDepth.get opts
  let maxNodes := mindmap.maxNodes.get opts
  let timeouts0 ← timeoutStats.get
  let keyTimeouts0 ← keyTimeoutStats.get
  let instTimeouts0 ← instTimeoutStats.get
  let mineTimeouts0 ← mineTimeoutStats.get
  let mineNames0 := (← mineTimeoutNames.get).size
  let types ← if mindmap.instantiate.get opts then instanceTypes else pure #[]
  let (edges, ms) ← mineEdgesStats prefixes types
  let single := edges.filter (·.hyps.size == 1)
  let base := baseAxioms opts
  -- witnesses by footprint
  let mut seenSrc : Std.HashSet Name := {}
  let (nBase, nChoice, nOther) ← do
    let mut b : Nat := 0
    let mut c : Nat := 0
    let mut o : Nat := 0
    for ed in edges do
      if seenSrc.contains ed.src then continue
      seenSrc := seenSrc.insert ed.src
      let fp ← footprint ed.src
      if fp.contains ``Classical.choice then c := c + 1
      else if fp.all base.contains then b := b + 1
      else o := o + 1
    pure (b, c, o)
  let countIn (p : Edge → Bool) : MetaM (Nat × Nat) := do
    let mut inB : Nat := 0
    let mut outB : Nat := 0
    for ed in edges do
      unless p ed do continue
      if (← edgeStatus ed).1 then inB := inB + 1 else outB := outB + 1
    return (inB, outB)
  let (eIn, eOut) ← countIn fun _ => true
  let (sIn, sOut) ← countIn (·.hyps.size == 1)
  let idx ← buildIndex single (mindmap.index.get opts)
  let mut lines : Array String := #[
    s!"slice: {prefixes.toList}",
    s!"base axioms: {base}; outside-base edges allowed: {mindmap.allowOutsideBase.get opts}",
    s!"search bounds: depth <= {maxDepth}, <= {maxNodes} statements per closure",
    s!"constants visited {ms.visited}; theorems inspected {ms.inspected}; edges {edges.size} (of which instantiated {ms.instantiated})" ++
      (match ms.instSkipped with
       | none => ""
       | some (n, cap) => s!"; mined theorems NOT instantiated ({n} to mine > \
          mindmap.instantiateMinedMax = {cap})") ++
      ((ms.cacheLine.map ("; " ++ ·)).getD ""),
    s!"instantiation types: {(← types.mapM fun T => return toString (← ppExpr T)).toList}",
    s!"witnesses (distinct): within base {nBase}; use Classical.choice {nChoice}; other axioms {nOther}",
    s!"edges usable (witness within base): {eIn}; not usable: {eOut}",
    s!"single-hypothesis edges usable: {sIn}; not usable: {sOut}"]
  -- statements located that imply a principle, with the principle and the chain from there
  let mut floorNodes : Array (String × Node × String) := #[]
  for (label, pn) in ← allPrinciples do
    let (P, Pps) ← principleStmt pn
    for forward in [false, true] do
      let (nodes, outside, all) ← search P Pps single idx forward maxDepth maxNodes types
      let title := if forward then s!"{label} implies (statements with upper bound {label})"
        else s!"implies {label} (statements with {label} in their floor)"
      lines := lines.push s!"{title}: {nodes.size - 1} located"
      for k in [1:nodes.size] do
        let path := pathBack nodes k
        let chain := (if forward then path.reverse else path).map (edgeLabel all[·]!)
        let st ← oneLine nodes[k]!.e
        unless forward do floorNodes := floorNodes.push (label, nodes[k]!, " → ".intercalate chain)
        lines := lines.push s!"  {st}  via {" → ".intercalate chain}"
      let outs := outside.toList.map (edgeLabel all[·]!)
      unless outs.isEmpty do
        lines := lines.push s!"  matched but not used (witness outside the base): {outs}"
  -- a THEOREM of the slice lands when its statement (or an instance of it) is one of the
  -- statements located that imply a principle: the principle is then in its floor
  let sliceThm (ed : Edge) : Bool := ed.hyps.isEmpty && ed.src != instantiateStep &&
    !(`LeanMindMap).isPrefixOf ed.src && !(`LeanMindMapArrows).isPrefixOf ed.src
  let mut hits : Array String := #[]
  let mut thms : Std.HashSet Name := {}
  if !floorNodes.isEmpty then
    for ed in edges do
      unless sliceThm ed do continue
      let k ← if idx.enabled then shapeKeySafe ed.concl ed.lps else pure wildKey
      for (label, nd, chain) in floorNodes do
        unless keysCompatible k nd.key do continue
        if ← stmtMatch ed.concl ed.lps nd.e nd.lps then
          hits := hits.push s!"  {edgeLabel ed}: {label} in its floor via {chain}"
          thms := thms.insert ed.src
  lines := lines.push s!"slice theorems with a principle in their floor: {thms.size}"
  lines := lines ++ hits
  lines := lines.push s!"budget exhaustions: matches {(← timeoutStats.get) - timeouts0}; \
    shape keys {(← keyTimeoutStats.get) - keyTimeouts0}; instance syntheses \
    {(← instTimeoutStats.get) - instTimeouts0}; theorems mined {(← mineTimeoutStats.get) - mineTimeouts0}"
  let names := ((← mineTimeoutNames.get).extract mineNames0).qsort (·.toString < ·.toString)
  for n in names do
    lines := lines.push s!"  theorem not mined (budget exhausted): {n}"
  return lines

/-- `#mindmap_slice Mod.Prefix …` prints the slice report; `#mindmap_slice … to "file"` also
writes it to a file. -/
syntax (name := mindmapSlice) "#mindmap_slice " ident+ (" to " str)? : command

@[command_elab mindmapSlice] def elabMindmapSlice : CommandElab := fun stx => do
  let prefixes := stx[1].getArgs.map (·.getId)
  let path? := if stx[2].getNumArgs > 0 then stx[2][1].isStrLit? else none
  liftTermElabM do
    let lines ← sliceReport prefixes
    let text := "\n".intercalate lines.toList ++ "\n"
    if let some p := path? then IO.FS.writeFile p text
    logInfo text

/-- `#mindmap_graph "file.json"` writes every single-hypothesis edge in scope whose hypothesis and
conclusion are both principles, as a JSON array of `{from, to, witness}`. -/
syntax (name := mindmapGraph) "#mindmap_graph " str : command

@[command_elab mindmapGraph] def elabMindmapGraph : CommandElab := fun stx => do
  let path := stx[1].isStrLit?.getD "graph.json"
  liftTermElabM do
    let princs ← allPrinciples
    let which (e : Expr) (lps : List Name) : MetaM (Option String) := do
      for (l, n) in princs do
        let (P, Pps) ← principleStmt n
        if ← stmtMatch e lps P Pps then return some l
      return none
    let mut rows : Array Json := #[]
    for ed in ← mineEdges do
      unless ed.hyps.size == 1 do continue
      let some a ← which ed.hyps[0]! ed.lps | continue
      let some b ← which ed.concl ed.lps | continue
      if a == b then continue
      rows := rows.push (Json.mkObj [("from", a), ("to", b), ("witness", edgeLabel ed)])
    IO.FS.writeFile path ((Json.arr rows).pretty ++ "\n")
    logInfo m!"wrote {rows.size} principle edges to {path}"

/-! ## The principle graph as JSON, for CI

Deterministic: object keys are sorted (Lean's `Json` objects are sorted maps), arrays follow the
principle registry order and file-name order, and no timestamp, timing or path outside the
repository appears. Separations are labelled CITED; none is kernel-checked. -/

def separationJson (e : Separation) : Json :=
  Json.mkObj <| [("id", Json.str e.id), ("file", Json.str (e.id ++ ".json")),
    ("from", Json.str e.src), ("to", Json.str e.tgt), ("base", Json.str e.base),
    ("located", Json.str e.located), ("status", Json.str "cited, not kernel-checked"),
    ("citation", Json.mkObj <| [("authors", Json.str e.authors), ("title", Json.str e.title),
      ("year", (e.year : Json))] ++ (e.venue.toList.map fun v => ("venue", Json.str v)))] ++
    (e.notes.toList.map fun n => ("notes", Json.str n)) ++
    [("conditions", Json.arr (e.conditions.map Json.str))]

def chainJson (chain : List Edge) : Json := Json.arr (chain.toArray.map (Json.str ∘ edgeLabel))

def namesJson (ns : List Name) : Json := Json.arr (ns.toArray.map (Json.str ∘ toString))

/-- A non-implication between principles, with its provenance, labelled cited. -/
def sepFactJson (f : SepFact) : Json :=
  let rule := (if f.y == f.entry.src then [] else ["R1"]) ++
    (if f.w == f.entry.tgt then [] else ["R2"])
  let cond := if f.entry.isConditional then ", holds only if the conditions hold" else ""
  Json.mkObj [("from", Json.str f.y), ("to", Json.str f.w), ("entry", Json.str f.entry.id),
    ("conditions", Json.arr (f.entry.conditions.map Json.str)),
    ("status", Json.str ((if f.isCited then "cited, not kernel-checked"
      else "derived from a cited entry by R1/R2, not kernel-checked") ++ cond)),
    ("rules", Json.arr (rule.toArray.map Json.str)),
    ("r1_chain", chainJson f.fwd), ("r2_chain", chainJson f.bwd)]

/-- The schema version of every JSON object the commands emit. -/
def lmmSchema : Nat := 1

/-- The principles, every kernel-checked arrow between them (with the witnesses of its chain and
their axioms), and the cited separations with those derived by R1 and R2. -/
def principleGraphJson (prefixes : Array Name := #[]) : MetaM Json := withPerStepBudgets do
  let opts ← getOptions
  let maxDepth := mindmap.maxDepth.get opts
  let maxNodes := mindmap.maxNodes.get opts
  let types ← if mindmap.instantiate.get opts then instanceTypes else pure #[]
  let (edges, ms) ← mineEdgesStats prefixes types
  let single := edges.filter (·.hyps.size == 1)
  let idx ← buildIndex single (mindmap.index.get opts)
  let arrows ← principleArrows single idx maxDepth maxNodes types
  let principles := (← allPrinciples).map fun (l, n) =>
    Json.mkObj [("label", Json.str l), ("decl", Json.str (toString n))]
  let mut arrowRows : Array Json := #[]
  for (x, as) in arrows do
    for a in as do
      if a.label == x then continue
      let some t := a.term? | continue
      arrowRows := arrowRows.push <| Json.mkObj [("from", Json.str x), ("to", Json.str a.label),
        ("chain", chainJson a.chain), ("witness_axioms", namesJson (← chainAxioms a.chain)),
        ("term_axioms", namesJson (← termFootprint t)), ("status", Json.str "kernel-checked")]
  let sepJ ← match (← loadSeparationsFor (mindmap.separationsDir.get opts)).2 with
    | none => pure <| Json.mkObj [("loaded", Json.bool false)]
    | some entries => do
      let facts ← deriveSeparations (entries.filter (!·.isConditional)) arrows
      let condFacts ← deriveSeparations (entries.filter (·.isConditional)) arrows
      pure <| Json.mkObj [("loaded", Json.bool true),
        ("entries", Json.arr (entries.map separationJson)),
        ("non_implications", Json.arr (facts.map sepFactJson)),
        ("conditional_non_implications", Json.arr (condFacts.map sepFactJson))]
  return Json.mkObj [("lmm_schema", (lmmSchema : Json)), ("kind", Json.str "graph"),
    ("search_bounds", Json.mkObj [("max_depth", (maxDepth : Json)), ("max_nodes", (maxNodes : Json))]),
    ("base_axioms", namesJson (baseAxioms opts)),
    ("scope", Json.arr (prefixes.map (Json.str ∘ toString))),
    ("principles", Json.arr principles), ("arrows", Json.arr arrowRows),
    ("separations", sepJ), ("budget_warnings", Json.arr (instSkippedJson ms.instSkipped))]

/-- JSON text with object keys in ascending order, one key or element per line, two-space indent
(`Json.pretty` lists keys in descending order, and `Json.compress` puts all on one line). -/
partial def jsonSortedText (j : Json) (ind : String := "") : String :=
  let ind' := ind ++ "  "
  match j with
  | .arr xs =>
    if xs.isEmpty then "[]" else
      "[\n" ++ ",\n".intercalate (xs.toList.map fun x => ind' ++ jsonSortedText x ind') ++
        "\n" ++ ind ++ "]"
  | .obj kvs =>
    let fs := jsonFields kvs
    if fs.isEmpty then "{}" else
      "{\n" ++ ",\n".intercalate (fs.toList.map fun (k, v) =>
        ind' ++ (Json.str k).compress ++ ": " ++ jsonSortedText v ind') ++ "\n" ++ ind ++ "}"
  | x => x.compress

/-- Write `principleGraphJson prefixes` to `path` (`jsonSortedText`, with a final newline). -/
def writePrincipleGraph (path : System.FilePath) (prefixes : Array Name := #[]) : MetaM Unit := do
  let j ← principleGraphJson prefixes
  IO.FS.writeFile path (jsonSortedText j ++ "\n")

/-! ## Programmatic entry points

Each `…_json` command logs EXACTLY ONE info message whose text is one JSON object (keys sorted,
on one line, `"lmm_schema": 1`). Errors are Lean errors, never JSON. The price JSON is built from
the same `PriceResult` the text report renders, so the two cannot disagree. -/

/-- Log `j` as the command's single info message. -/
def logJson (j : Json) : MetaM Unit := logInfo (MessageData.ofFormat (Std.Format.text j.compress))

/-- One answer of a price: the principle, the chain with its witnesses' axioms, the composed term's
axioms, and the kernel's verdict. `forward`: the statement implies the principle. -/
def answerJson (a : Answer) (forward : Bool) : MetaM Json := do
  let (status, tax) ← match a.failure?, a.term? with
    | some f, _ => pure (s!"FAILED: {← f.toString}", [])
    | none, some t => pure ("kernel-checked", ← termFootprint t)
    | none, none => pure ("FAILED", [])
  let (src, tgt) := if forward then ("statement", a.label) else (a.label, "statement")
  return Json.mkObj [("from", Json.str src), ("to", Json.str tgt), ("principle", Json.str a.label),
    ("chain", chainJson a.chain), ("witness_axioms", namesJson (← chainAxioms a.chain)),
    ("term_axioms", namesJson tax), ("status", Json.str status),
    ("specialization", Json.arr (a.spec.toArray.map fun (p, l) => Json.str s!"{p} := {l}"))]

def proofsJson (ps : Array (Name × Array Name)) : Json :=
  Json.arr (ps.map fun (n, ax) => Json.mkObj [("name", Json.str (toString n)),
    ("axioms", namesJson ax.toList)])

/-- The separations section, as data. -/
def SepSection.json (s : SepSection) (floorLabels upperLabels : Array String) : Json :=
  match s.entries with
  | none => Json.mkObj [("loaded", Json.bool false), ("status", Json.str "cited, not kernel-checked")]
  | some entries =>
    let concl (rule : String) (c : SepConclusion) : Json := Json.mkObj [
      ("principle", Json.str c.other), ("rule", Json.str rule), ("via", Json.str c.via),
      ("via_chain", chainJson c.viaChain),
      ("specialization", Json.arr (c.spec.toArray.map fun (p, l) => Json.str s!"{p} := {l}")),
      ("fact", sepFactJson c.fact), ("status", Json.str "cited, not kernel-checked")]
    let used := ((s.notImplies ++ s.notImpliedBy ++ s.condNotImplies ++ s.condNotImpliedBy).foldl (fun (acc : Array Separation) c =>
      if acc.any (·.id == c.fact.entry.id) then acc else acc.push c.fact.entry) #[]).qsort
      (·.id < ·.id)
    Json.mkObj [("loaded", Json.bool true), ("status", Json.str "cited, not kernel-checked"),
      ("entries_loaded", (entries.size : Json)), ("non_implications_between_principles", (s.facts.size : Json)),
      ("not_implies", Json.arr (s.notImplies.map (concl "R1"))),
      ("not_implied_by", Json.arr (s.notImpliedBy.map (concl "R2"))),
      ("strictly_below", Json.arr ((s.strictlyBelow upperLabels).map Json.str)),
      ("strictly_above", Json.arr ((s.strictlyAbove floorLabels).map Json.str)),
      ("conditional", Json.mkObj [
        ("status", Json.str "cited, not kernel-checked; each holds only if its conditions hold"),
        ("non_implications_between_principles", (s.condFacts.size : Json)),
        ("not_implies", Json.arr (s.condNotImplies.map (concl "R1"))),
        ("not_implied_by", Json.arr (s.condNotImpliedBy.map (concl "R2")))]),
      ("entries_used", Json.arr (used.map separationJson))]

/-- The price as one JSON object, from the same result the text report renders. -/
def PriceResult.json (r : PriceResult) : MetaM Json := do
  let opts ← getOptions
  let nulls : Array Json := (#[("floor", r.floor.isEmpty), ("upper_bounds", r.upper.isEmpty),
      ("exact", r.exact.isEmpty && r.exactPairs.isEmpty && r.exactNotes.isEmpty), ("conditional_floor", r.condFloor.isEmpty),
      ("conditional_upper_bounds", r.condUpper.isEmpty), ("outright_proofs", r.proofs.isEmpty)]
    |>.filter (·.2)).map fun (sec, _) => Json.mkObj [("section", Json.str sec),
      ("edges", (r.nEdges : Json)), ("max_depth", (r.maxDepth : Json)),
      ("max_nodes", (r.maxNodes : Json))]
  let msgs (xs : Array MessageData) : MetaM Json := do
    return Json.arr (← xs.mapM fun m => do
      return Json.str (String.join (((← m.toString).toList.dropWhile (· == ' ')).map toString)))
  return Json.mkObj [("lmm_schema", (lmmSchema : Json)), ("kind", Json.str "price"),
    ("statement", Json.str (← oneLine r.stmt)),
    ("carrier", r.carrier.json),
    ("search_bounds", Json.mkObj [("max_depth", (r.maxDepth : Json)),
      ("max_nodes", (r.maxNodes : Json))]),
    ("base_axioms", namesJson (baseAxioms opts)),
    ("outside_base_allowed", Json.bool (mindmap.allowOutsideBase.get opts)),
    ("scope", Json.arr (r.scope.map (Json.str ∘ toString))),
    ("floor", Json.arr (← r.floor.mapM (answerJson · true))),
    ("upper_bounds", Json.arr (← r.upper.mapM (answerJson · false))),
    ("exact", Json.arr (r.exact.map Json.str)), ("exact_notes", ← msgs r.exactNotes),
    ("exact_pairs", Json.arr (← r.exactPairs.mapM fun p => return Json.mkObj [
      ("principles", Json.arr #[Json.str p.a, Json.str p.b]), ("chain_back", chainJson p.back),
      ("witness_axioms", namesJson (← chainAxioms p.back)),
      ("term_axioms", namesJson (← termFootprint p.term)),
      ("status", Json.str "kernel-checked"),
      ("specialization", Json.arr (p.spec.toArray.map fun (n, l) => Json.str s!"{n} := {l}"))])),
    ("conditional_floor", ← msgs r.condFloor),
    ("conditional_upper_bounds", ← msgs r.condUpper),
    ("outright_proofs", proofsJson r.proofs),
    ("instantiations", Json.arr (r.instances.map fun (note, fl, ul, pr) => Json.mkObj [
      ("instance", Json.str note), ("floor", Json.arr (fl.map Json.str)),
      ("upper_bounds", Json.arr (ul.map Json.str)), ("outright_proofs", proofsJson pr),
      ("status", Json.str "holds for this instance only")])),
    ("separations", r.seps.json r.floorLabels r.upperLabels),
    ("search_nulls", Json.arr nulls),
    ("budget_warnings", Json.arr ((if r.timeouts == 0 then #[] else #[Json.mkObj [
      ("kind", Json.str "heartbeat_budget"), ("count", (r.timeouts : Json)),
      ("option", Json.str "mindmap.matchHeartbeats"),
      ("effect", Json.str "treated as no match; every search null may be incomplete")]]) ++
      instSkippedJson r.mineStats.instSkipped)),
    ("skipped", Json.mkObj [
      ("outside_base", Json.arr (r.outsideBase.map fun (l, ax) => Json.mkObj
        [("witness", Json.str l), ("axioms", namesJson ax.toList)])),
      ("not_mined", namesJson r.notMined.toList)]),
    ("visited", Json.mkObj [("forward", (r.fwdSize : Json)), ("backward", (r.bwdSize : Json))]),
    ("edge_cache", Json.mkObj [("modules_read", (r.mineStats.cachedModules : Json)),
      ("modules_refused", (r.mineStats.refusedModules : Json))])]

def scopeOf (stx : Syntax) : Array Name :=
  if stx.getNumArgs > 0 then stx[1].getArgs.map (·.getId.eraseMacroScopes) else #[]

/-- `#mindmap_price_json S` or `#mindmap_price_json S in Mod.Prefix …`: the price of the named
constant as one JSON message. -/
syntax (name := mindmapPriceJson) "#mindmap_price_json " ident (" in " ident+)? : command

@[command_elab mindmapPriceJson] def elabMindmapPriceJson : CommandElab := fun stx => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  liftTermElabM do logJson (← (← priceOf n (scopeOf stx[2])).json)

/-- `#mindmap_price_json_type (T)` (optionally `in Mod.Prefix …`): the price of the proposition `T`,
elaborated as a type; its universe metavariables become parameters. -/
syntax (name := mindmapPriceJsonType) "#mindmap_price_json_type " "(" term ")" (" in " ident+)? :
  command

@[command_elab mindmapPriceJsonType] def elabMindmapPriceJsonType : CommandElab := fun stx => do
  liftTermElabM do
    let e ← Term.elabType stx[2]
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← Term.levelMVarToParam (← instantiateMVars e))
    if e.hasMVar then throwError "the statement has unresolved metavariables: {e}"
    unless ← isProp e do throwError "{e} is not a proposition (its type is {← inferType e})"
    let lps := (CollectLevelParams.main e {}).params.toList
    logJson (← (← priceCompute e lps none (scopeOf stx[4])).json)

/-- `#mindmap_graph_json` (optionally `in Mod.Prefix …`) logs the principle graph (principles,
kernel-checked arrows, cited and derived separations) as one JSON message;
`#mindmap_graph_json "file.json" …` writes it to the file instead (sorted keys, one per line). -/
syntax (name := mindmapGraphJson) "#mindmap_graph_json" (ppSpace str)? (" in " ident+)? : command

@[command_elab mindmapGraphJson] def elabMindmapGraphJson : CommandElab := fun stx => do
  let prefixes := scopeOf stx[2]
  liftTermElabM do
    match stx[1].getOptional? with
    | some p =>
      let path := p.isStrLit?.getD "principles.json"
      writePrincipleGraph path prefixes
      logInfo m!"wrote the principle graph to {path}"
    | none => logJson (← principleGraphJson prefixes)


/-- `#mindmap_cache_mine Mod.Prefix …`, in a cache job file of the user's project: mine every
imported module under the prefixes in full (instantiated, with no size limit) and store the edges
in this file's `.olean`. A price that imports the job reads them instead of mining, when its
imports (cache jobs aside), instantiation types and `mindmap.matchHeartbeats` are the same. -/
syntax (name := mindmapCacheMine) "#mindmap_cache_mine " ident+ : command

@[command_elab mindmapCacheMine] def elabCacheMine : CommandElab := fun stx => do
  let prefixes := stx[1].getArgs.map (·.getId.eraseMacroScopes)
  liftTermElabM <| withPerStepBudgets do
    unless mindmap.instantiate.get (← getOptions) do
      throwError "#mindmap_cache_mine: mindmap.instantiate is off; the cache stores \
        instantiated mining only"
    let es ← mineCacheEntries (fun m => prefixes.any (·.isPrefixOf m)) (← instanceTypes)
    if es.isEmpty then
      throwError "#mindmap_cache_mine: no imported module under {prefixes.toList}"
    let nThm := es.foldl (· + ·.inspected) 0
    let nEdges := es.foldl (· + ·.edges.size) 0
    let nNot := es.foldl (· + ·.notMined.size) 0
    logInfo m!"edge cache: {countWord es.size "module"}, {countWord nThm "theorem"}, \
      {countWord nEdges "edge"} stored\
      {if nNot == 0 then "" else s!"; {countWord nNot "theorem"} exhausted the budget (not mined)"}"

end LeanMindMap
