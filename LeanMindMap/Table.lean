import LeanMindMap.Price

/-!
# `#mindmap_table`: one row per statement, with prices under a hypothesis

`#mindmap_table S₁ S₂ … (in Mod …)?` prints, for each statement:

* its **floor**, **upper bounds** and **exact** principles, as `#mindmap_price` finds them;
* an **exact pair** `S ↔ P ∧ Q`: chains `S → P` and `S → Q`, and either a chain from the
  conjunction `P ∧ Q` to `S` or (for `P` in the given list) a derivation `P → Q → S`, assembled into
  one iff and kernel-checked; neither part may imply `S` on its own;
* an **upper pair** `P ∧ Q → S` with neither part an upper bound alone, printed only when the row
  has no exact price and no exact pair;
* for each `P` in the given list (option `mindmap.tableGiven`), **what is left once `P` is free**:
  - `free`: `P → S` is proved;
  - `exact Q`: `P → (S ↔ Q)` is proved. Candidates are all equivalent under `P`; the ones printed
    first are the weakest over the plain base (no other candidate is strictly weaker by a proved
    arrow), and the rest are listed after them;
  - `between`: the principles `S` implies given `P` (leaving out those `P` proves on its own, which
    every statement would imply), and those that imply `S` given `P`, with no exact residue;
  - `not located`: none of these.

Every answer is a composed proof term sent to the kernel; under `P` the checked type is
`P → (S → Q)`, `P → (Q → S)` or `P → (S ↔ Q)`. An empty cell is a search null, never "free" and
never a separation.

**How "given `P`" works.** Under a local hypothesis `hP : P`, the context is every statement
reached forward from `P` (single-hypothesis edges, then any multi-hypothesis edge whose hypotheses
are all in the context, three rounds at most). A multi-hypothesis edge whose other hypotheses are
all in the context becomes a single-hypothesis edge, its witness given `hP`'s consequences at those
hypotheses; so does a single-hypothesis edge whose hypothesis is a conjunction with one part in
the context. The search then runs over the ordinary edges and these (and, as everywhere, a
conjunction gives each of its parts). One limit: an edge with two or
more hypotheses outside the context is not used. Context hypotheses must be free of universe
parameters.

`mindmap.tableExclude` names theorems (comma-separated) whose edges the table does not use, so that
a row can be checked without its own iff.
-/

open Lean Meta Elab Command

namespace LeanMindMap

register_option mindmap.tableGiven : String := {
  defValue := "LEM,AC!_Bool,AC!"
  descr := "principle labels (comma-separated) that #mindmap_table prices each statement under" }

register_option mindmap.tableExclude : String := {
  defValue := ""
  descr := "theorem names (comma-separated) whose edges #mindmap_table does not use" }

def splitCommaList (s : String) : List String :=
  ((s.splitOn ",").map fun x => String.ofList (x.toList.filter (!·.isWhitespace))).filter (· ≠ "")

/-- An edge's witness applied to one argument per hypothesis, at its own universe parameters. -/
def edgeApplyAll (ed : Edge) (args : Array Expr) : MetaM Expr := do
  let thm := ed.headTerm (ed.lps.map .param)
  match ed.kind with
  | .apply => return mkAppN thm args
  | k =>
    let base := mkAppN thm args.pop
    mkAppM (if k == .iffMp then ``Iff.mp else ``Iff.mpr) #[base, args.back!]

/-- A statement proved from the local hypothesis: its type (closed) and its proof. -/
structure CtxFact where
  ty : Expr
  pf : Expr

/-- Find a context fact matching `e` (over `lps`). -/
def ctxFind (ctx : Array CtxFact) (e : Expr) (lps : List Name) : MetaM (Option CtxFact) := do
  for c in ctx do
    if ← stmtMatch e lps c.ty [] then return some c
  return none

/-- Add the statements reached forward from `start` (a proof `p`) to the context. -/
def ctxExtend (ctx : Array CtxFact) (p : Expr) (single : Array Edge) (idx : SearchIndex)
    (maxDepth maxNodes : Nat) : MetaM (Array CtxFact) := do
  let ty ← instantiateMVars (← inferType p)
  let (nodes, _, es) ← search ty [] single idx true maxDepth maxNodes
  let mut ctx := ctx
  for k in [0:nodes.size] do
    let chain := ((pathBack nodes k).map (es[·]!)).reverse
    try
      let mut q := p
      for ed in chain do q ← applyEdge q ed
      let q' := zeroLevelMVars (← instantiateMVars q)
      let t := zeroLevelMVars (← instantiateMVars (← inferType q'))
      if t.hasMVar || t.hasLevelParam then continue
      if (← ctxFind ctx t []).isNone then ctx := ctx.push { ty := t, pf := q' }
    catch _ => continue
  return ctx

/-- The context of `hP` and the derived single-hypothesis edges. -/
def givenEdges (hP : Expr) (edges single : Array Edge) (idx : SearchIndex) (maxDepth maxNodes : Nat) :
    MetaM (Array CtxFact × Array Edge) := do
  let mut ctx ← ctxExtend #[] hP single idx maxDepth maxNodes
  let multi ← edges.filterM fun ed => do
    return ed.hyps.size ≥ 2 && (← edgeStatus ed).1
  -- close the context under multi-hypothesis edges whose hypotheses are all in it
  for _ in [0:3] do
    let mut added := false
    for ed in multi do
      if ed.concl.hasLevelParam || ed.hyps.any (·.hasLevelParam) then continue
      if (← ctxFind ctx ed.concl []).isSome then continue
      let mut args : Array Expr := #[]
      for h in ed.hyps do
        match ← ctxFind ctx h [] with
        | some c => args := args.push c.pf
        | none => break
      unless args.size == ed.hyps.size do continue
      try
        let p ← edgeApplyAll ed args
        let before := ctx.size
        ctx ← ctxExtend ctx p single idx maxDepth maxNodes
        if ctx.size > before then added := true
      catch _ => continue
    unless added do break
  let mut derived : Array Edge := #[]
  -- each single-hypothesis edge whose hypothesis is a conjunction with one part in the context
  for ed in single do
    let h := ed.hyps[0]!
    unless h.isAppOfArity ``And 2 && !h.hasLevelParam do continue
    unless (← edgeStatus ed).1 do continue
    let A := h.appFn!.appArg!
    let B := h.appArg!
    for (known, other, left) in [(A, B, true), (B, A, false)] do
      let some c ← ctxFind ctx known [] | continue
      try
        let head ← withLocalDeclD `h other fun x => do
          let pair := if left then mkApp4 (mkConst ``And.intro) A B c.pf x
                      else mkApp4 (mkConst ``And.intro) A B x c.pf
          mkLambdaFVars #[x] (← edgeApplyAll ed #[pair])
        derived := derived.push
          { src := ed.src, lps := ed.lps, hyps := #[other], concl := ed.concl, head? := some head }
      catch _ => continue
  -- each multi-hypothesis edge with all hypotheses but one in the context
  for ed in multi do
    for i in [0:ed.hyps.size] do
      let mut ok := true
      let mut pfs : Array (Option Expr) := #[]
      for j in [0:ed.hyps.size] do
        if j == i then pfs := pfs.push none; continue
        if ed.hyps[j]!.hasLevelParam then ok := false; break
        match ← ctxFind ctx ed.hyps[j]! [] with
        | some c => pfs := pfs.push (some c.pf)
        | none => ok := false; break
      unless ok do continue
      try
        let head ← withLocalDeclD `h ed.hyps[i]! fun h => do
          let t ← edgeApplyAll ed (pfs.map (·.getD h))
          mkLambdaFVars #[h] t
        derived := derived.push
          { src := ed.src, lps := ed.lps, hyps := #[ed.hyps[i]!], concl := ed.concl,
            head? := some head, note := "" }
      catch _ => continue
  return (ctx, derived)

/-- Like `answers`, under the local hypothesis `hP : P`: each term is closed over `hP` and checked
as `P → (S → Q)` (forward) or `P → (Q → S)` (backward). -/
def givenAnswers (hP : Expr) (S : Expr) (Sps : List Name) (nodes : Array Node)
    (es : Array Edge) (forward : Bool) : MetaM (Array Answer) := do
  let mut out : Array Answer := #[]
  for (label, pn) in ← allPrinciples do
    let (Q, Qps) ← principleStmt pn
    unless Qps.isEmpty do continue
    let some k ← nodes.size.foldM (init := none) (fun i _ acc => do
        if acc.isSome then return acc
        if ← stmtMatch nodes[i]!.e nodes[i]!.lps Q Qps then return some i else return none)
      | continue
    let back := (pathBack nodes k).map (es[·]!)
    let chain := if forward then back.reverse else back
    try
      let us ← mkFreshLevelMVars Sps.length
      let Si := S.instantiateLevelParams Sps us
      let (src, tgt) := if forward then (Si, Q) else (Q, Si)
      let t ← compose src tgt chain
      for (u, p) in us.zip Sps do
        unless ← isLevelMVarAssigned u.mvarId! do assignLevelMVar u.mvarId! (.param p)
      let t := zeroLevelMVars (← instantiateMVars t)
      let Si := zeroLevelMVars (← instantiateMVars Si)
      let inner := if forward then mkForall `h .default Si Q else mkForall `h .default Q Si
      let ty ← mkForallFVars #[hP] inner
      let tm ← mkLambdaFVars #[hP] t
      let fail ← kernelCheck ty tm
      out := out.push { label, princ := pn, chain, term? := if fail.isNone then some tm else none,
                        failure? := fail, stmtInst := Si }
    catch ex =>
      out := out.push { label, princ := pn, chain, term? := none, failure? := some ex.toMessageData,
                        stmtInst := S }
  return out

/-- The answer for one given principle. -/
inductive GivenCell where
  | free
  | exact (weakest others : Array String)
  | between (floor upper : Array String)
  | notLocated

structure TableRow where
  name : Name
  floor : Array String
  upper : Array String
  exact : Array String
  /-- `(P, weakest Q, other Q)` for each exact pair `S ↔ P ∧ Q`. -/
  pairs : Array (String × Array String × Array String)
  given : Array (String × GivenCell)
  /-- `(P, Q)`: `P ∧ Q → S` is proved, neither part implies `S` on its own, and it is not exact. -/
  upperPairs : Array (String × String) := #[]
  failures : Array String

/-- `weaker a b`: `b → a` is proved over the plain base. -/
def splitWeakest (cands : Array String) (weaker : String → String → Bool) :
    Array String × Array String :=
  let minimal := cands.filter fun q =>
    !cands.any fun r => r != q && weaker r q && !weaker q r
  (minimal, cands.filter (!minimal.contains ·))

def labelsOk (as : Array Answer) : Array String := (as.filter (·.term?.isSome)).map (·.label)

/-- Backward-search nodes that are a conjunction of two principles: `(P, Q, term of P ∧ Q → S)`,
each kernel-checked. -/
def conjUppers (S : Expr) (Sps : List Name) (nodes : Array Node) (es : Array Edge) :
    MetaM (Array (String × String × Expr × Expr)) := do
  let princs ← allPrinciples
  let mut out := #[]
  for k in [0:nodes.size] do
    let e := nodes[k]!.e
    unless e.isAppOfArity ``And 2 do continue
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
    try
      let us ← mkFreshLevelMVars Sps.length
      let Si := S.instantiateLevelParams Sps us
      let conj := mkApp2 (mkConst ``And) PA PB
      let t ← compose conj Si ((pathBack nodes k).map (es[·]!))
      for (u, p) in us.zip Sps do
        unless ← isLevelMVarAssigned u.mvarId! do assignLevelMVar u.mvarId! (.param p)
      let t := zeroLevelMVars (← instantiateMVars t)
      let Si := zeroLevelMVars (← instantiateMVars Si)
      if (← kernelCheck (mkForall `h .default conj Si) t).isNone then
        out := out.push (a, b, t, Si)
    catch _ => continue
  return out

def tableRow (n : Name) (edges single : Array Edge) (idx : SearchIndex) (types : Array Expr)
    (maxDepth maxNodes : Nat) (givenLabels : List String) (weaker : String → String → Bool) :
    MetaM TableRow := do
  let (S, Sps, _) ← statementOf n
  let (fwd, _, fE) ← search S Sps single idx true maxDepth maxNodes types
  let (bwd, _, bE) ← search S Sps single idx false maxDepth maxNodes types
  let floor ← answers S Sps fwd fE true
  let upper ← answers S Sps bwd bE false
  let (exact, _) ← exactOf floor upper
  let mut failures : Array String := #[]
  let mut pairs : Array (String × Array String × Array String) := #[]
  let mut upperPairs : Array (String × String) := #[]
  let upperL0 := labelsOk upper
  -- pairs read off a conjunction hypothesis: `P ∧ Q → S`
  for (a, b, t, Si) in ← conjUppers S Sps bwd bE do
    if upperL0.contains a || upperL0.contains b then continue
    let fa := floor.find? fun x => x.label == a && x.term?.isSome && x.stmtInst == Si
    let fb := floor.find? fun x => x.label == b && x.term?.isSome && x.stmtInst == Si
    let mut isExact := false
    if let (some fa, some fb) := (fa, fb) then
      let (PA, _) ← principleStmt fa.princ
      let (PB, _) ← principleStmt fb.princ
      let conj := mkApp2 (mkConst ``And) PA PB
      let mp ← withLocalDeclD `s Si fun x => do
        mkLambdaFVars #[x] (mkApp4 (mkConst ``And.intro) PA PB (mkApp fa.term?.get! x)
          (mkApp fb.term?.get! x))
      let ty := mkApp2 (mkConst ``Iff) Si conj
      isExact := (← kernelCheck ty (mkApp4 (mkConst ``Iff.intro) Si conj mp t)).isNone
    if isExact then
      unless pairs.any (fun (p, w, _) => (p == a && w.contains b) || (p == b && w.contains a)) do
        pairs := pairs.push (a, #[b], #[])
    else
      unless upperPairs.any (fun (p, q) => (p == a && q == b) || (p == b && q == a)) do
        upperPairs := upperPairs.push (a, b)
  for a in floor ++ upper do
    if a.term?.isNone then failures := failures.push s!"{a.label}: {← (a.failure?.getD "?").toString}"
  let useIndex := mindmap.index.get (← getOptions)
  let upperL := labelsOk upper
  let princs ← allPrinciples
  let mut cells : Array (String × GivenCell) := #[]
  for pl in givenLabels do
    let some (_, pn) := princs.find? (·.1 == pl)
      | failures := failures.push s!"given {pl}: no such principle"; continue
    let (P, Pps) ← principleStmt pn
    unless Pps.isEmpty do failures := failures.push s!"given {pl}: universe-polymorphic"; continue
    let r ← withLocalDeclD `hP P fun hP => do
      let (ctx, derived) ← givenEdges hP edges single idx maxDepth maxNodes
      -- principles `P` proves on its own
      let mut byP : Array String := #[]
      for (l, qn) in princs do
        let (Q, Qps) ← principleStmt qn
        if (← ctxFind ctx Q Qps).isSome then byP := byP.push l
      -- free: `S` is in the context
      if let some c := (← ctxFind ctx S Sps) then
        let ty ← mkForallFVars #[hP] c.ty
        if (← kernelCheck ty (← mkLambdaFVars #[hP] c.pf)).isNone then
          return (GivenCell.free, none, #[])
      let single' := single ++ derived
      let idx' ← buildIndex single' useIndex
      let (gf, _, gfE) ← search S Sps single' idx' true maxDepth maxNodes types
      let (gu, _, guE) ← search S Sps single' idx' false maxDepth maxNodes types
      let gFloor ← givenAnswers hP S Sps gf gfE true
      let gUpper ← givenAnswers hP S Sps gu guE false
      -- exact residues: `P → (S ↔ Q)`
      let mut res : Array String := #[]
      for f in gFloor do
        if byP.contains f.label then continue
        let some u := gUpper.find? (·.label == f.label) | continue
        let (some tf, some tu) := (f.term?, u.term?) | continue
        unless f.stmtInst == u.stmtInst do continue
        let (Q, _) ← principleStmt f.princ
        let iffTy := mkApp2 (mkConst ``Iff) f.stmtInst Q
        let tm := mkApp4 (mkConst ``Iff.intro) f.stmtInst Q (mkApp tf hP) (mkApp tu hP)
        if (← kernelCheck (← mkForallFVars #[hP] iffTy) (← mkLambdaFVars #[hP] tm)).isNone then
          res := res.push f.label
      -- exact pairs `S ↔ P ∧ Q`: `S → P`, `S → Q`, `P → Q → S`
      let pairQs ← do
        let some fP := floor.find? (fun a => a.label == pl && a.term?.isSome) | pure #[]
        -- a pair is news only when neither part implies the statement on its own
        if upperL.contains pl then pure #[] else
        let mut qs : Array String := #[]
        for fQ in floor do
          if fQ.label == pl || fQ.term?.isNone || upperL.contains fQ.label then continue
          let some g := gUpper.find? (fun a => a.label == fQ.label && a.term?.isSome) | continue
          unless fP.stmtInst == fQ.stmtInst && fQ.stmtInst == g.stmtInst do continue
          let Si := fP.stmtInst
          let (Q, _) ← principleStmt fQ.princ
          let conj := mkApp2 (mkConst ``And) P Q
          let mp ← withLocalDeclD `s Si fun s => do
            mkLambdaFVars #[s] (mkApp4 (mkConst ``And.intro) P Q
              (mkApp fP.term?.get! s) (mkApp fQ.term?.get! s))
          let mpr ← withLocalDeclD `pq conj fun pq => do
            mkLambdaFVars #[pq] (mkApp2 g.term?.get! (mkApp3 (mkConst ``And.left) P Q pq)
              (mkApp3 (mkConst ``And.right) P Q pq))
          let ty := mkApp2 (mkConst ``Iff) Si conj
          if (← kernelCheck ty (mkApp4 (mkConst ``Iff.intro) Si conj mp mpr)).isNone then
            qs := qs.push fQ.label
        pure qs
      let pair := if pairQs.isEmpty then none else some (splitWeakest pairQs weaker)
      let gul := labelsOk gUpper
      if !res.isEmpty then
        let (w, o) := splitWeakest res weaker
        return (GivenCell.exact w o, pair, gul)
      let gfl := (labelsOk gFloor).filter (!byP.contains ·)
      if gfl.isEmpty && gul.isEmpty then return (GivenCell.notLocated, pair, gul)
      return (GivenCell.between gfl gul, pair, gul)
    cells := cells.push (pl, r.1)
    -- upper pairs from the given column: `P → Q → S`, neither part an upper bound alone
    unless upperL.contains pl do
      let (w, _) := splitWeakest (r.2.2.filter fun q => q != pl && !upperL.contains q) weaker
      for q in w do
        let isPair := pairs.any fun (p, w', o') =>
          (p == pl && (w' ++ o').contains q) || (p == q && (w' ++ o').contains pl)
        unless isPair || upperPairs.any (fun (p, q') => (p == pl && q' == q) || (p == q && q' == pl)) do
          upperPairs := upperPairs.push (pl, q)
    if let some (w, o) := r.2.1 then
      -- each unordered pair once
      let seen (q : String) := pairs.any fun (p', w', o') =>
        (p' == q && (w' ++ o').contains pl) || (p' == pl && (w' ++ o').contains q)
      let w := w.filter (!seen ·)
      let o := o.filter (!seen ·)
      unless w.isEmpty && o.isEmpty do pairs := pairs.push (pl, w, o)
  -- a pair found exact after an upper pair was recorded is not also an upper pair
  -- upper pairs are printed only for a row with no exact price and no exact pair
  -- and an upper pair is dropped when another one has weaker parts (`a → c` and `b → d`)
  let le (x y : String) := x == y || weaker x y
  let dominated (a b : String) := upperPairs.any fun (c, d) =>
    !((c == a && d == b) || (c == b && d == a)) &&
      ((le c a && le d b) || (le d a && le c b))
  let kept := upperPairs.filter fun (a, b) => !dominated a b
  let upperPairs' := if !exact.isEmpty || !pairs.isEmpty then #[] else
    kept.filter fun (p, q) => !pairs.any fun (p', w, o) =>
    (p' == p && (w ++ o).contains q) || (p' == q && (w ++ o).contains p)
  return { name := n, floor := labelsOk floor, upper := labelsOk upper, exact, pairs,
           given := cells, upperPairs := upperPairs', failures }

def showList (xs : Array String) : String := if xs.isEmpty then "not located" else
  ", ".intercalate xs.toList

def GivenCell.render : GivenCell → String
  | .free => "free"
  | .exact w o => s!"exact {" or ".intercalate w.toList}" ++
      (if o.isEmpty then "" else s!" (equivalent under it: {", ".intercalate o.toList})")
  | .between f u => s!"between: implies {showList f}; implied by {showList u}"
  | .notLocated => "not located"

def TableRow.render (r : TableRow) : String := Id.run do
  let mut ls := #[s!"{r.name}",
    s!"  floor: {showList r.floor}",
    s!"  upper bounds: {showList r.upper}",
    s!"  exact: {showList r.exact}"]
  for (p, w, o) in r.pairs do
    ls := ls.push (s!"  exact pair: {p} ∧ {" or ".intercalate w.toList}" ++
      (if o.isEmpty then "" else s!" (also with: {", ".intercalate o.toList})"))
  for (p, q) in r.upperPairs do
    ls := ls.push s!"  upper pair: {p} ∧ {q}"
  for (p, c) in r.given do
    ls := ls.push s!"  given {p}: {c.render}"
  for f in r.failures do ls := ls.push s!"  FAILED: {f}"
  return "\n".intercalate ls.toList

def GivenCell.json : GivenCell → Json
  | .free => Json.mkObj [("kind", "free")]
  | .exact w o => Json.mkObj [("kind", "exact"), ("weakest", toJson w), ("equivalent", toJson o)]
  | .between f u => Json.mkObj [("kind", "between"), ("implies", toJson f), ("implied_by", toJson u)]
  | .notLocated => Json.mkObj [("kind", "not located")]

def TableRow.json (r : TableRow) : Json :=
  Json.mkObj [("statement", toString r.name), ("floor", toJson r.floor),
    ("upper_bounds", toJson r.upper), ("exact", toJson r.exact),
    ("exact_pairs", Json.arr (r.pairs.map fun (p, w, o) =>
      Json.mkObj [("given", p), ("weakest", toJson w), ("also", toJson o)])),
    ("upper_pairs", Json.arr (r.upperPairs.map fun (p, q) => toJson #[p, q])),
    ("given", Json.mkObj (r.given.toList.map fun (p, c) => (p, c.json))),
    ("failures", toJson r.failures)]

/-- The table, as rows. -/
def tableOf (names : Array Name) (prefixes : Array Name := #[]) : MetaM (Array TableRow) :=
  withPerStepBudgets do
  let opts ← getOptions
  let maxDepth := mindmap.maxDepth.get opts
  let maxNodes := mindmap.maxNodes.get opts
  let useIndex := mindmap.index.get opts
  let excl := splitCommaList (mindmap.tableExclude.get opts)
  let givenLabels := splitCommaList (mindmap.tableGiven.get opts)
  let types ← if mindmap.instantiate.get opts then instanceTypes else pure #[]
  let (edges0, _) ← mineEdgesStats prefixes types
  let edges := edges0.filter fun ed => !excl.contains (toString ed.src)
  let single := edges.filter (·.hyps.size == 1)
  let idx ← buildIndex single useIndex
  -- principle-to-principle arrows over the plain base, for "weakest"
  let arrows ← principleArrows single idx maxDepth maxNodes types
  let weaker (a b : String) : Bool :=
    (arrows.find? (·.1 == b)).any fun (_, as) => as.any (·.label == a)
  names.mapM fun n => tableRow n edges single idx types maxDepth maxNodes givenLabels weaker

/-- `#mindmap_table S₁ S₂ …` or `#mindmap_table S₁ S₂ … in Mod.Prefix …`. -/
syntax (name := mindmapTable) "#mindmap_table " ident+ (" in " ident+)? : command

@[command_elab mindmapTable] def elabMindmapTable : CommandElab := fun stx => do
  let prefixes : Array Name :=
    if stx[2].getNumArgs > 0 then stx[2][1].getArgs.map (·.getId) else #[]
  let names ← stx[1].getArgs.mapM fun id => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let rows ← tableOf names prefixes
    let opts ← getOptions
    let head := s!"mind map table: {rows.size} statements; given {
      showList (splitCommaList (mindmap.tableGiven.get opts)).toArray}; excluded edges: {
      showList (splitCommaList (mindmap.tableExclude.get opts)).toArray}"
    logInfo (MessageData.ofFormat (Std.Format.text
      ("\n\n".intercalate (head :: (rows.map (·.render)).toList))))

/-- `#mindmap_table_json S₁ S₂ …`: the same rows as one JSON object. -/
syntax (name := mindmapTableJson) "#mindmap_table_json " ident+ (" in " ident+)? : command

@[command_elab mindmapTableJson] def elabMindmapTableJson : CommandElab := fun stx => do
  let prefixes : Array Name :=
    if stx[2].getNumArgs > 0 then stx[2][1].getArgs.map (·.getId) else #[]
  let names ← stx[1].getArgs.mapM fun id => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let rows ← tableOf names prefixes
    logInfo (MessageData.ofFormat (Std.Format.text
      (Json.mkObj [("kind", "table"), ("lmm_schema", lmmSchema),
        ("rows", Json.arr (rows.map (·.json)))]).compress))

end LeanMindMap
