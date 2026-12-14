import LeanMindMap

/-!
# JSON entry points

Each `…_json` command must log exactly one info message, a single JSON object with
`"lmm_schema": 1`, and its floor, upper bounds and exact answers must agree with the text report
of `#mindmap_price` for the same statement. Errors must be Lean errors, not JSON. A failed
expectation throws, which fails the build.
-/

open Lean Elab Command LeanMindMap

namespace LeanMindMapTest.Json

/-- Elaborate `stx` and return every message it logged; the log is restored afterwards. -/
def capture (stx : Syntax) : CommandElabM (List Message) := do
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommand stx
  let log := (← get).messages
  modify fun s => { s with messages := saved }
  return log.reported.toList ++ log.unreported.toList

/-- The one info message of a JSON command, parsed; throws unless there is exactly one. -/
def oneJson (what : String) (stx : Syntax) : CommandElabM Lean.Json := do
  let msgs ← capture stx
  unless msgs.length == 1 do throwError "{what}: {msgs.length} messages, expected exactly one"
  let m := msgs[0]!
  unless m.severity matches .information do throwError "{what}: the message is not an info"
  let text ← m.data.toString
  let .ok j := Lean.Json.parse text | throwError "{what}: the message is not JSON: {text}"
  unless j.getObjValD "lmm_schema" == (1 : Lean.Json) do throwError "{what}: lmm_schema is not 1"
  return j

def stripSpaces (s : String) : String := String.join ((s.toList.dropWhile (· == ' ')).map toString)

/-- Labels on the lines of the text section titled `title` that contain `marker`. -/
def textLabels (text title marker : String) : List String :=
  let lines := text.splitOn "\n"
  match lines.findIdx? (·.startsWith title) with
  | none => []
  | some i =>
    ((lines.drop (i + 1)).takeWhile (·.startsWith " ")).filter (fun l => (l.splitOn marker).length > 1)
      |>.map fun l => stripSpaces ((l.splitOn ":")[0]!)

/-- Labels of the kernel-checked answers in a JSON array of answers. -/
def jsonLabels (j : Lean.Json) (key : String) : List String :=
  match j.getObjValD key with
  | .arr xs => (xs.filter fun a => a.getObjValD "status" == Lean.Json.str "kernel-checked").toList.map
      fun a => match a.getObjValD "principle" with | .str s => s | _ => "?"
  | _ => []

def strs (j : Lean.Json) (key : String) : List String :=
  match j.getObjValD key with
  | .arr xs => xs.toList.map fun x => match x with | .str s => s | _ => "?"
  | _ => []

/-- The text report of `n`, from `#mindmap_price` itself. -/
def textOf (n : Name) : CommandElabM String := do
  let msgs ← capture (← `(command| #mindmap_price $(mkIdent n):ident))
  unless msgs.length == 1 do throwError "#mindmap_price {n}: {msgs.length} messages"
  msgs[0]!.data.toString

/-- Throw unless the JSON agrees with the text report on floor, upper bounds and exact. -/
def agree (what : String) (j : Lean.Json) (text : String) : CommandElabM Unit := do
  let pairs := [
    ("floor", jsonLabels j "floor", textLabels text "floor (" ": kernel-checked"),
    ("upper_bounds", jsonLabels j "upper_bounds", textLabels text "upper bounds (" ": kernel-checked"),
    ("exact", strs j "exact", textLabels text "exact:" ": both chains and the assembled iff")]
  for (k, a, b) in pairs do
    unless a == b do throwError "{what}: {k} JSON {a}, text {b}"

def expectAgree : CommandElabM Unit := do
  let ns := [``LEM, ``LPO, ``WLPO, ``MP, ``CountableChoice]
  for n in ns do
    let stx ← `(command| #mindmap_price_json $(mkIdent n):ident)
    let j ← oneJson s!"#mindmap_price_json {n}" stx
    agree (toString n) j (← textOf n)
    -- deterministic: the same command twice gives the same text
    let j' ← oneJson s!"#mindmap_price_json {n} (again)" stx
    unless j.compress == j'.compress do throwError "{n}: JSON differs between two runs"
  -- a term, compared with the text report of the principle it unfolds from
  let j ← oneJson "#mindmap_price_json_type" (← `(command|
    #mindmap_price_json_type (∀ p : Prop, p ∨ ¬p)))
  agree "type (∀ p : Prop, p ∨ ¬p)" j (← textOf ``LEM)
  unless strs j "exact" == ["LEM"] do throwError "type: exact {strs j "exact"}, expected [LEM]"
  -- the separations section is present and labelled
  let jl ← oneJson "LPO" (← `(command| #mindmap_price_json LeanMindMap.LPO))
  let seps := jl.getObjValD "separations"
  unless seps.getObjValD "status" == Lean.Json.str "cited, not kernel-checked" do
    throwError "LPO: separations not labelled cited"
  logInfo m!"PASS json: {ns.length} named statements and one term agree with the text report on \
    floor, upper bounds and exact; one message each; deterministic"

#eval expectAgree

def expectGraphAndErrors : CommandElabM Unit := do
  let j ← oneJson "#mindmap_graph_json" (← `(command| #mindmap_graph_json))
  unless j.getObjValD "kind" == Lean.Json.str "graph" do throwError "graph: kind"
  let j2 ← oneJson "#mindmap_graph_json in" (← `(command| #mindmap_graph_json in LeanMindMapTest))
  unless strs j2 "scope" == ["LeanMindMapTest"] do throwError "graph: scope {strs j2 "scope"}"
  -- an error is a Lean error, not JSON
  let msgs ← capture (← `(command| #mindmap_price_json_type (Nat)))
  unless msgs.length == 1 && msgs[0]!.severity matches .error do
    throwError "a non-proposition should give exactly one error, got {msgs.length} messages"
  let t ← msgs[0]!.data.toString
  if t.startsWith "{" then throwError "the error is JSON: {t}"
  logInfo m!"PASS json: graph one message each (with and without scope); error is a Lean error: {t}"

#eval expectGraphAndErrors

-- a sample, for the record
#mindmap_price_json LeanMindMap.WLPO

end LeanMindMapTest.Json
