import LeanMindMap.Price
import LeanMindMap.Table
import LeanMindMap.Operators

/-!
# Pricing at one carrier

`#mindmap_price_at S` prices a statement `S : ∀ (α : Type) [insts], body` at a FIXED BUT
ARBITRARY carrier `α`, against the **operators** (`LeanMindMap/Operators.lean`, and any registered
with `mindmap_operator`), then lifts the local price to a global one through **witness carriers**.

* **Local.** `α` and the statement's instance arguments become local hypotheses. Mined theorems
  quantified over types are instantiated at `α` too (with instances from the local context), and
  the body is searched both ways for operators applied at `α`. Every answer is composed and
  kernel-checked as `∀ α [insts], body → Op α` (or the converse); "exact" needs both directions.
* **Global floor, through a witness.** A witness is a calibration theorem `w (q : Prop) : Op (C q) →
  Φ q` (or an iff), registered with `mindmap_witness w`. A local chain `body → Op α` gives
  `S → ∀ q, Φ q` by instantiating `S` at `C q`. **The statement's hypotheses must be proved at
  `C q`**: each instance argument is synthesized at `C q`, inside the composed term; when one cannot
  be, the report says `no lift … is not shown to satisfy …` and nothing is lifted. Then `∀ q, Φ q` is
  searched forward for principles, as `#mindmap_price` would.
* **Global upper bounds.** A principle `P` with a chain `P → ∀ α, Op α` and a local chain
  `Op α → body` gives `P → S`.

Each global answer is kernel-checked, and names the witness and the local operator it went through.
A local price with no witness is never lifted; a global "not located" here is a search null, as
everywhere else, and says nothing about the statement's global price. In particular a refused lift
("not shown to satisfy") is a missing witness, not a fact about the statement: another carrier, or
a theorem about the statement over every type, may still give it a global price.

A statement that IS a registered operator (definitionally) is reported locally as "the statement is
this operator", never as an exact local price: matching it against itself is an identity. Its
global price is still lifted through the operator's witnesses, as for any local floor.

Limits (v1): the carrier is the statement's first binder and ranges over `Type`. For a closed
statement `∀ α, …`, the leading instance arguments after the carrier are its hypotheses and any
other binder stays in the body; for a family `(α : Type) → … → Prop`, every binder after the
carrier is a hypothesis, whatever its kind. An operator's carrier is its first explicit binder, and
v1 applies only operators whose other arguments are instances. Point carriers (a tape `w : ℕ → Bool`) are not priced yet.
-/

open Lean Meta Elab Command

namespace LeanMindMap

register_option mindmap.atExclude : String := {
  defValue := ""
  descr := "theorem names (comma-separated) whose edges #mindmap_price_at does not use, locally or \
    globally, to check whether an answer is derived from other theorems rather than read off its own iff" }

/-- User-registered operators: `(label, declaration)`. -/
initialize operatorExt : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- User-registered witness calibrations. -/
initialize witnessExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

def builtinOperators : Array (String × Name) := #[
  ("DecEq", ``DecEqAt), ("WDecEq", ``WDecEqAt), ("StableEq", ``StableEqAt),
  ("LPO_at", ``LPOAt), ("WLPO_at", ``WLPOAt)]

def builtinWitnesses : Array Name := #[
  ``decEqAt_boolQ, ``wdecEqAt_boolQ, ``stableEqAt_boolQ, ``lpoAt_plift, ``wlpoAt_plift]

def allOperators : CoreM (Array (String × Name)) := do
  return builtinOperators ++ operatorExt.getState (← getEnv)

def allWitnesses : CoreM (Array Name) := do
  return builtinWitnesses ++ witnessExt.getState (← getEnv)

/-- The position of an operator's carrier: its first explicit binder. -/
def carrierPos (n : Name) : MetaM (Option Nat) := do
  forallTelescope (← getConstInfo n).type fun xs _ => do
    for i in [0:xs.size] do
      if (← xs[i]!.fvarId!.getBinderInfo) == .default then return some i
    return none

/-- Operator `n` applied at carrier `T`, its instance arguments synthesized; `none` when it takes
another explicit argument, an instance is missing, or `T` does not fit. -/
def opAt? (n : Name) (T : Expr) : MetaM (Option Expr) := do
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty do return none
  let some cp ← carrierPos n | return none
  let mut ty := ci.type
  let mut e := mkConst n
  for i in [0:64] do
    let w ← whnfD ty
    let .forallE _ d b bi := w | break
    if i == cp then
      unless ← isDefEq (← inferType T) d do return none
      e := mkApp e T; ty := b.instantiate1 T
    else if bi == .instImplicit then
      let some inst ← (try synthInstance? d catch _ => pure none) | return none
      e := mkApp e inst; ty := b.instantiate1 inst
    else return none
  if ← isProp e then return some e else return none

/-- One local answer: `body → op` (floor) or `op → body` (upper), with fvars of the carrier
context, and the closed checked form. -/
structure LocalAnswer where
  label : String
  op : Name
  opApp : Expr
  chain : List Edge
  term? : Option Expr
  failure? : Option MessageData
  /-- The statement is the operator itself (definitionally): an identity, not a price. -/
  isSelf : Bool := false

/-- One global answer, lifted. -/
structure LiftAnswer where
  label : String
  via : String
  term? : Option Expr
  failure? : Option MessageData
  chain : String := ""

structure AtResult where
  stmt : Expr
  carrier : String
  hyps : Array String
  localFloor : Array LocalAnswer
  localUpper : Array LocalAnswer
  localExact : Array String
  /-- Operators the statement is, definitionally. -/
  localSelf : Array String
  globalFloor : Array LiftAnswer
  globalUpper : Array LiftAnswer
  globalExact : Array String
  noLift : Array String
  nEdges : Nat
  excluded : List String := []

/-- The statement as a closed `Prop`: a statement constant, a proof's type, or a family
`(α : Type) → … → Prop` closed over its binders. -/
def statementAt (n : Name) : MetaM (Expr × List Name × Option Nat) := do
  let ci ← getConstInfo n
  let lps := ci.levelParams
  let c := mkConst n (lps.map .param)
  if ci.type == .sort .zero then return (c, lps, none)
  if ← isProp ci.type then return (ci.type, lps, none)
  forallTelescope ci.type fun xs r => do
    unless r == .sort .zero do throwError "{n} is not a statement, a proof, or a family of statements"
    return (← mkForallFVars xs (mkAppN c xs), lps, some (xs.size - 1))

/-- Open the carrier and the hypotheses of `S`, then run `k α hyps body`. The hypotheses are the
instance arguments after the carrier, or, for a family (`nHyps = some n`), its `n` binders after
the carrier, whatever their kind. -/
def withCarrier {β : Type} (S : Expr) (nHyps : Option Nat)
    (k : Expr → Array Expr → Expr → MetaM β) : MetaM β := do
  let .forallE an ad ab _ ← whnfD S | throwError "the statement does not start with a binder"
  unless ← isDefEq ad (mkSort (.succ .zero)) do
    throwError "the statement's first binder ranges over {ad}, not Type (v1 prices type carriers only)"
  withLocalDeclD an ad fun α => do
    let rest := ab.instantiate1 α
    -- how many binders after the carrier are hypotheses
    let n ← match nHyps with
      | some n => pure n
      | none => forallTelescopeReducing rest fun xs _ => do
          let mut m := 0
          for x in xs do
            if (← x.fvarId!.getBinderInfo) == .instImplicit then m := m + 1 else break
          return m
    forallBoundedTelescope rest (some n) fun insts body => k α insts body

def closeCtx (ctx : Array Expr) (ty val : Expr) : MetaM (Expr × Expr) := do
  let ty ← instantiateMVars (← mkForallFVars ctx ty)
  let val ← instantiateMVars (← mkLambdaFVars ctx val)
  return (zeroLevelMVars ty, zeroLevelMVars val)

/-- Local answers against the operators, at the carrier `α` of `ctx`. -/
def localAnswers (ctx : Array Expr) (α body : Expr) (Sps : List Name) (nodes : Array Node)
    (edges : Array Edge) (forward : Bool) : MetaM (Array LocalAnswer) := do
  let mut out := #[]
  for (label, n) in ← allOperators do
    let some opApp ← opAt? n α | continue
    let some k ← nodes.size.foldM (init := none) (fun i _ acc => do
        if acc.isSome then return acc
        if ← stmtMatch nodes[i]!.e nodes[i]!.lps opApp [] then return some i else return none)
      | continue
    let back := (pathBack nodes k).map (edges[·]!)
    let chain := if forward then back.reverse else back
    try
      let (src, tgt) := if forward then (body, opApp) else (opApp, body)
      let t ← compose src tgt chain
      let (ty, val) ← closeCtx ctx (← mkArrow src tgt) t
      let fail ← kernelCheck ty val
      let isSelf ← stmtMatch body [] opApp []
      out := out.push { label, op := n, opApp, chain, term? := if fail.isNone then some t else none,
                        failure? := fail, isSelf }
    catch ex =>
      out := out.push { label, op := n, opApp, chain, term? := none, failure? := some ex.toMessageData }
  let _ := Sps
  return out

/-- Apply `S`'s proof `hS` at carrier `T`, synthesizing its instance arguments: the applied proof
and the instances, or the first hypothesis that `T` is not shown to satisfy. -/
def applyAt (S hS T : Expr) (nHyps : Option Nat) : MetaM (Except Expr (Expr × Array Expr)) := do
  let .forallE _ _ ab _ ← whnfD S | throwError "not a binder"
  let mut cur := ab.instantiate1 T
  let mut p := mkApp hS T
  let mut insts := #[]
  for _ in [0:64] do
    let w ← whnfD cur
    let .forallE _ d b bi := w | break
    match nHyps with
    | some n => if insts.size ≥ n then break
    | none => unless bi == .instImplicit do break
    -- a hypothesis is discharged only by instance synthesis (a class, or a `Prop` instance)
    let some i ← (try synthInstance? d catch _ => pure none) | return .error d
    p := mkApp p i; insts := insts.push i; cur := b.instantiate1 i
  return .ok (p, insts)

/-- The calibration `w` read at a fresh `q`: `(q, X, Φ, proof of Φ from a proof of X)`. -/
def readWitness (w : Name) (q : Expr) : MetaM (Option (Expr × Expr × (Expr → Expr))) := do
  let wt ← instantiateForall (← inferType (mkConst w)) #[q]
  match ← whnfR wt with
  | .forallE _ X Φ _ =>
    if Φ.hasLooseBVars then return none
    return some (X, Φ, fun v => mkApp2 (mkConst w) q v)
  | t =>
    let some (X, Φ) := t.iff? | return none
    return some (X, Φ, fun v => mkApp4 (mkConst ``Iff.mp) X Φ (mkApp (mkConst w) q) v)

/-- Single-hypothesis edges derived from multi-hypothesis ones whose other hypotheses are facts at
the carrier: the statement's hypotheses and what they give forward. -/
def localDerived (facts : Array CtxFact) (edges : Array Edge) : MetaM (Array Edge) := do
  let mut derived : Array Edge := #[]
  for ed in edges do
    unless ed.hyps.size ≥ 2 do continue
    unless (← edgeStatus ed).1 do continue
    for i in [0:ed.hyps.size] do
      let mut ok := true
      let mut pfs : Array (Option Expr) := #[]
      for j in [0:ed.hyps.size] do
        if j == i then pfs := pfs.push none; continue
        if ed.hyps[j]!.hasLevelParam then ok := false; break
        match ← ctxFind facts ed.hyps[j]! [] with
        | some c => pfs := pfs.push (some c.pf)
        | none => ok := false; break
      unless ok do continue
      try
        let head ← withLocalDeclD `h ed.hyps[i]! fun h => do
          mkLambdaFVars #[h] (← edgeApplyAll ed (pfs.map (·.getD h)))
        derived := derived.push
          { src := ed.src, lps := ed.lps, hyps := #[ed.hyps[i]!], concl := ed.concl,
            head? := some head, note := "given the carrier's hypotheses" }
      catch _ => continue
  return derived

/-- Price `S` at one carrier. -/
def priceAt (S : Expr) (Sps : List Name) (prefixes : Array Name) (nHyps : Option Nat := none) :
    MetaM AtResult := withPerStepBudgets do
  let opts ← getOptions
  let maxDepth := mindmap.maxDepth.get opts
  let maxNodes := mindmap.maxNodes.get opts
  let useIndex := mindmap.index.get opts
  let prefixes' := prefixes.push `LeanMindMap.Operators
  let types0 ← if mindmap.instantiate.get opts then instanceTypes else pure #[]
  -- global edges, at the usual instantiation types
  let excl := splitCommaList (mindmap.atExclude.get opts)
  let keep (es : Array Edge) : Array Edge := es.filter fun ed => !excl.contains (toString ed.src)
  let gEdges := keep (← mineEdges prefixes' types0)
  let gSingle := gEdges.filter (·.hyps.size == 1)
  let gIdx ← buildIndex gSingle useIndex
  withCarrier S nHyps fun α insts body => do
    let ctx := #[α] ++ insts
    let hyps ← insts.mapM fun x => do return toString (← ppExpr (← inferType x))
    -- local edges: also instantiated at the carrier, with its instances in the context
    let lEdges := keep (← withOptions (fun o => mindmap.useCache.set o false)
      (mineEdges prefixes' (types0.push α)))
    let single0 := lEdges.filter (·.hyps.size == 1)
    let idx0 ← buildIndex single0 useIndex
    -- the carrier's hypotheses, and what they give forward, discharge other edges' hypotheses
    let mut facts : Array CtxFact := #[]
    for x in insts do
      facts := (← ctxExtend facts x single0 idx0 maxDepth maxNodes).1
    let single := single0 ++ (← localDerived facts lEdges)
    let idx ← buildIndex single useIndex
    let (fwd, _, fEdges) ← search body Sps single idx true maxDepth maxNodes (types0.push α)
    let (bwd, _, bEdges) ← search body Sps single idx false maxDepth maxNodes (types0.push α)
    let lf ← localAnswers ctx α body Sps fwd fEdges true
    let lu ← localAnswers ctx α body Sps bwd bEdges false
    -- local exact
    let mut lexact := #[]
    let lself := (lf.filter (·.isSelf)).map (·.label)
    for f in lf do
      if f.isSelf then continue
      let some u := lu.find? (·.label == f.label) | continue
      let (some tf, some tu) := (f.term?, u.term?) | continue
      let iffTm := mkApp4 (mkConst ``Iff.intro) body f.opApp tf tu
      let (ty, val) ← closeCtx ctx (mkApp2 (mkConst ``Iff) body f.opApp) iffTm
      if (← kernelCheck ty val).isNone then lexact := lexact.push f.label
    -- global floor: through each witness of each local floor operator
    let mut gf : Array LiftAnswer := #[]
    let mut noLift : Array String := #[]
    let witnesses := (← allWitnesses).filter fun w => !excl.contains (toString w)
    for f in lf do
      let some t := f.term? | continue
      let L ← instantiateMVars (← mkLambdaFVars ctx t)
      let mut anyW := false
      for w in witnesses do
        let r ← withLocalDeclD `hS S fun hS => withLocalDeclD `q (mkSort .zero) fun q => do
          let some (X, Φ, prove) ← readWitness w q | return none
          unless X.getAppFn.isConstOf f.op do return none
          let some cp ← carrierPos f.op | return none
          let some T := X.getAppArgs[cp]? | return none
          match ← applyAt S hS T nHyps with
          | .error h =>
            return some (Except.error s!"no lift through {w}: {← ppExpr T} is not shown to satisfy {← ppExpr h}")
          | .ok (hST, instsT) =>
            let v := mkApp (mkAppN L (#[T] ++ instsT)) hST
            unless ← isDefEq (← inferType v) X do
              return some (Except.error s!"no lift through {w}: its operator instance does not match")
            let Ψ ← mkForallFVars #[q] Φ
            let lift ← mkLambdaFVars #[hS] (← mkLambdaFVars #[q] (prove v))
            return some (Except.ok (Ψ, lift))
        match r with
        | none => continue
        | some (.error msg) => anyW := true; noLift := noLift.push msg
        | some (.ok (Ψ, lift)) =>
          anyW := true
          let (n2, _, e2) ← search Ψ [] gSingle gIdx true maxDepth maxNodes types0
          for a in ← answers Ψ [] n2 e2 true do
            let via := s!"{f.label} at {w}"
            match a.term? with
            | none => gf := gf.push { label := a.label, via, term? := none, failure? := a.failure? }
            | some tP =>
              let final ← withLocalDeclD `hS S fun hS => do
                mkLambdaFVars #[hS] (mkApp tP (mkApp lift hS))
              let final := zeroLevelMVars (← instantiateMVars final)
              let (P, _) ← principleStmt a.princ
              let fail ← kernelCheck (← mkArrow S P) final
              gf := gf.push { label := a.label, via, term? := if fail.isNone then some final else none,
                              failure? := fail, chain := chainLabel f.chain ++ s!" | {w} | " ++ chainLabel a.chain }
      unless anyW do noLift := noLift.push s!"{f.label}: no witness carrier registered, no lift"
    -- global upper bounds: P → ∀ α, Op α, then the local chain Op α → body
    let mut gu : Array LiftAnswer := #[]
    for u in lu do
      let some t := u.term? | continue
      let G0 ← forallTelescope (← getConstInfo u.op).type fun xs _ => mkForallFVars xs (mkAppN (mkConst u.op) xs)
      let (n2, _, e2) ← search G0 [] gSingle gIdx false maxDepth maxNodes types0
      for a in ← answers G0 [] n2 e2 false do
        let some g := a.term? | continue
        let (P, _) ← principleStmt a.princ
        try
          let final ← withLocalDeclD `hP P fun hP => do
            let opv := mkAppN (mkApp g hP) u.opApp.getAppArgs
            mkLambdaFVars #[hP] (← mkLambdaFVars ctx (mkApp t opv))
          let final := zeroLevelMVars (← instantiateMVars final)
          let fail ← kernelCheck (← mkArrow P S) final
          gu := gu.push { label := a.label, via := u.label, term? := if fail.isNone then some final else none,
                          failure? := fail, chain := chainLabel a.chain ++ " | " ++ chainLabel u.chain }
        catch ex =>
          gu := gu.push { label := a.label, via := u.label, term? := none, failure? := some ex.toMessageData }
    -- global exact
    let mut gexact := #[]
    for f in gf do
      let some tf := f.term? | continue
      let some u := gu.find? (fun u => u.label == f.label && u.term?.isSome) | continue
      if gexact.contains f.label then continue
      let some pn := (← allPrinciples).find? (·.1 == f.label) | continue
      let (P, _) ← principleStmt pn.2
      let iffTm := mkApp4 (mkConst ``Iff.intro) S P tf u.term?.get!
      if (← kernelCheck (mkApp2 (mkConst ``Iff) S P) iffTm).isNone then gexact := gexact.push f.label
    return { stmt := S, carrier := toString (← ppExpr α) ++ " : Type", hyps, localFloor := lf,
             localUpper := lu, localExact := lexact, localSelf := lself, globalFloor := gf, globalUpper := gu,
             globalExact := gexact, noLift, nEdges := lEdges.size, excluded := excl }

def localLine (a : LocalAnswer) : MessageData :=
  match a.failure? with
  | some f => m!"  {a.label}: FAILED to check ({f}); chain: {chainLabel a.chain}"
  | none =>
    if a.isSelf then m!"  {a.label}: the statement is this operator (an identity, not a price)"
    else m!"  {a.label}: kernel-checked; chain: {chainLabel a.chain}"

def liftLine (a : LiftAnswer) : MessageData :=
  match a.failure? with
  | some f => m!"  {a.label} (via {a.via}): FAILED to check ({f})"
  | none => m!"  {a.label} (via {a.via}): kernel-checked; chain: {a.chain}"

def AtResult.render (r : AtResult) : MetaM MessageData := do
  let mut lines : Array MessageData := #[m!"mind map price at one carrier of {r.stmt}",
    m!"carrier: {r.carrier}, fixed but arbitrary; hypotheses: {if r.hyps.isEmpty then "none" else ", ".intercalate r.hyps.toList}"]
  unless r.excluded.isEmpty do lines := lines.push m!"excluded theorems (mindmap.atExclude): {r.excluded}"
  lines := lines.push m!"local floor (operators the statement implies at the carrier):"
  lines := lines ++ r.localFloor.map localLine
  lines := lines.push m!"local upper bounds (operators that imply it at the carrier):"
  lines := lines ++ r.localUpper.map localLine
  let lf := (r.localFloor.filter (fun a => a.term?.isSome && !a.isSelf)).map (·.label)
  let lu := (r.localUpper.filter (fun a => a.term?.isSome && !a.isSelf)).map (·.label)
  unless r.localSelf.isEmpty do
    lines := lines.push m!"the statement is the operator {r.localSelf} (registered operators are matched by unfolding)"
  lines := lines.push m!"local exact: {if r.localExact.isEmpty then "none located" else ", ".intercalate r.localExact.toList}"
  lines := lines.push m!"global floor, lifted through witness carriers:"
  lines := lines ++ r.globalFloor.map liftLine
  lines := lines ++ r.noLift.map fun s => m!"  {s}"
  lines := lines.push m!"global upper bounds (a principle gives the operator at every carrier):"
  lines := lines ++ r.globalUpper.map liftLine
  lines := lines.push m!"global exact: {if r.globalExact.isEmpty then "none located" else ", ".intercalate r.globalExact.toList}"
  let gf := ((r.globalFloor.filter (·.term?.isSome)).map (·.label)).toList.eraseDups
  let gu := ((r.globalUpper.filter (·.term?.isSome)).map (·.label)).toList.eraseDups
  lines := lines.push m!"summary: local floor {lf}; local upper {lu}; local exact {r.localExact}; \
    global floor {gf}; global upper {gu}; global exact {r.globalExact}; is the operator {r.localSelf}; {r.nEdges} edges at the carrier"
  return MessageData.joinSep lines.toList "\n"

/-- `#mindmap_price_at S` or `#mindmap_price_at S in Mod.Prefix …`. -/
syntax (name := mindmapPriceAt) "#mindmap_price_at " ident (" in " ident+)? : command

@[command_elab mindmapPriceAt] def elabMindmapPriceAt : CommandElab := fun stx => do
  let prefixes : Array Name :=
    if stx[2].getNumArgs > 0 then stx[2][1].getArgs.map (·.getId) else #[]
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  liftTermElabM do
    let (S, Sps, nHyps) ← statementAt n
    logInfo (← (← priceAt S Sps prefixes nHyps).render)

/-- `mindmap_operator "label" decl` registers `decl`, a proposition about a carrier (its first
explicit binder), as an operator. -/
syntax (name := mindmapOperator) "mindmap_operator " str ident : command

@[command_elab mindmapOperator] def elabMindmapOperator : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD ""
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let ok ← liftTermElabM do
    let some _ ← carrierPos n | return false
    forallTelescope (← getConstInfo n).type fun _ r => return r == .sort .zero
  unless ok do throwError "{n} is not a family of propositions over an explicit carrier"
  modifyEnv (operatorExt.addEntry · (label, n))

/-- `mindmap_witness w` registers a calibration `w (q : Prop) : Op (C q) → Φ q` (or an iff). -/
syntax (name := mindmapWitness) "mindmap_witness " ident : command

@[command_elab mindmapWitness] def elabMindmapWitness : CommandElab := fun stx => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let ok ← liftTermElabM do
    withLocalDeclD `q (mkSort .zero) fun q => do
      try return (← readWitness n q).isSome catch _ => return false
  unless ok do throwError "{n} is not a calibration ∀ q : Prop, Op (C q) → Φ q (or ↔)"
  modifyEnv (witnessExt.addEntry · n)

end LeanMindMap
