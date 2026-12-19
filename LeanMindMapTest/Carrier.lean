import LeanMindMap
import LeanMindMap.Examples.CReal

/-!
# The carrier call-out

A price report measures the axiom footprint of the statement's TYPE and, when it goes outside
the base, names the constants it comes through. Cases, none of which needs Mathlib:

* a statement over the constructive reals of `LeanMindMap/Examples/CReal.lean` stays within the
  base: no call-out;
* a statement over `Nat` stays within the base: no call-out;
* a statement over core `Rat` is called out: on this toolchain `Rat.add` depends on
  `Classical.choice`, and the report must name `Rat.instAdd` as the carrier;
* a named statement definition over `Rat` is unfolded, so the carrier is `Rat.instAdd`, not the
  definition's own name.

The text report lists the carriers, one per line, and ends with a summary line; the summary
carries the CARRIER call-out exactly when the JSON says `called_out`.
-/

open Lean Meta Elab Command LeanMindMap

namespace LeanMindMapTest.Carrier

/-- A statement definition over core `Rat`. -/
def RatAddComm : Prop := ∀ x y : Rat, x + y = y + x

def carriersOf (c : CarrierReport) : List Name := c.carriers.toList.map (·.1)

def expectCarrier (what : String) (S : Expr) (calledOut : Bool) (carriers : List Name) :
    MetaM Unit := do
  let c ← carrierOf S
  unless (!c.outside.isEmpty) == calledOut do
    throwError "{what}: called out {!c.outside.isEmpty}, expected {calledOut} (outside {c.outside})"
  unless carriersOf c == carriers do
    throwError "{what}: carriers {carriersOf c}, expected {carriers}"
  unless (c.lines.size > 2) == calledOut do throwError "{what}: the detail lines disagree"
  if calledOut then
    unless c.outside.contains ``Classical.choice do throwError "{what}: choice not named"

#eval do
  expectCarrier "CReal EqualOrNot" (mkConst ``LeanMindMap.Examples.CReal.EqualOrNot) false []
  expectCarrier "Nat" (← Elab.Term.TermElabM.run' (Elab.Term.elabType
    (← `(∀ n : Nat, n = 0 ∨ n ≠ 0)))) false []
  expectCarrier "Rat term" (← Elab.Term.TermElabM.run' do
    let e ← Elab.Term.elabType (← `(∀ x y : Rat, x + y = y + x))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e) true [``Rat.instAdd]
  expectCarrier "Rat definition" (mkConst ``RatAddComm) true [``Rat.instAdd]
  logInfo "PASS carrier: CReal and Nat within the base; Rat called out through Rat.instAdd, \
    a statement definition unfolded"

/-- The text report's LAST line is the summary, with the call-out exactly when the JSON reports
`called_out`. -/
def capture (stx : Syntax) : CommandElabM (List Message) := do
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommand stx
  let log := (← get).messages
  modify fun s => { s with messages := saved }
  return log.reported.toList ++ log.unreported.toList

def expectReport (n : Name) (calledOut : Bool) : CommandElabM Unit := do
  let t ← (← capture (← `(command| #mindmap_price $(mkIdent n):ident)))[0]!.data.toString
  let last := (t.splitOn "\n").getLast!
  unless last.startsWith "summary: " do throwError "{n}: the last line is not the summary: {last}"
  let hasLine : Bool := (last.splitOn "; CARRIER: ").length > 1
  unless hasLine == calledOut do throwError "{n}: CARRIER in summary {hasLine}, expected {calledOut}"
  let jt ← (← capture (← `(command| #mindmap_price_json $(mkIdent n):ident)))[0]!.data.toString
  let .ok j := Lean.Json.parse jt | throwError "{n}: not JSON"
  unless (j.getObjValD "carrier").getObjValD "called_out" == Lean.Json.bool calledOut do
    throwError "{n}: JSON called_out disagrees"

#eval do
  expectReport ``RatAddComm true
  expectReport ``LeanMindMap.Examples.CReal.EqualOrNot false
  expectReport ``LeanMindMap.LPO false
  logInfo "PASS carrier: text and JSON agree on the call-out"

end LeanMindMapTest.Carrier
