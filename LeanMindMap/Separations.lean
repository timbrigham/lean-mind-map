import Lean

/-!
# Cited separations: loading

A separation is a cited NON-implication between two principles, one JSON file in `separations/`
(see `separations/schema.json`). It is a citation, not a proof: nothing here is kernel-checked.

The loader reads every `*.json` file of the directory except `schema.json` (by listing, never by a
fixed list of ids), validates each against `schema.json` from the same directory, and FAILS on the
first file that does not parse or does not validate, naming the file. A missing directory is a
distinct answer (`none`), never an empty list.

How the entries are closed under proved arrows and put in a price report is in
`LeanMindMap.Price`.
-/

open Lean

namespace LeanMindMap

register_option mindmap.separationsDir : String := {
  defValue := ""
  descr := "LeanMindMap: directory of cited separations (non-implications), one JSON file each, \
    validated against schema.json in the same directory. Empty (the default): the separations/ \
    directory of the LeanMindMap package, located from the search path entry of its own \
    compiled modules. Otherwise an override; a relative path is read from the working directory" }

/-- One cited non-implication: `src` does not imply `tgt` over `base`. -/
structure Separation where
  /-- The file name without `.json`. -/
  id : String
  path : String
  src : String
  tgt : String
  base : String
  authors : String
  title : String
  year : Int
  venue : Option String
  located : String
  notes : Option String
  /-- The conditions the separation holds under, as the entry states them; empty means the entry
  is unconditional. A conditional entry never feeds an unconditional conclusion. -/
  conditions : Array String := #[]
  deriving Inhabited

def Separation.isConditional (e : Separation) : Bool := !e.conditions.isEmpty

/-- The properties of a JSON object, in key order. -/
def jsonFields (kvs : Std.TreeMap.Raw String Json compare) : Array (String × Json) :=
  kvs.foldl (fun acc k v => acc.push (k, v)) #[]

/-- Validate `j` against the subset of JSON Schema that `separations/schema.json` uses: `type`
(`object`, `string`, `integer`, `array` with `items`), `required`, `properties` and
`additionalProperties: false`. A
schema keyword outside that subset with a `type` this loader does not know is an error, so a
schema change cannot be silently ignored. -/
partial def checkSchema (schema j : Json) (at_ : String) : Except String Unit := do
  match schema.getObjValD "type" with
  | .str "object" =>
    let .obj kvs := j | throw s!"{at_}: an object is expected"
    let props := schema.getObjValD "properties"
    let req : Array Json := match schema.getObjValD "required" with
      | .arr a => a
      | _ => #[]
    for r in req do
      let r ← r.getStr?
      unless (kvs.get? r).isSome do throw s!"{at_}: required property \"{r}\" is missing"
    let closed := schema.getObjValD "additionalProperties" == Json.bool false
    for (k, v) in jsonFields kvs do
      match props.getObjVal? k with
      | .ok sub => checkSchema sub v s!"{at_}.{k}"
      | .error _ => if closed then throw s!"{at_}: property \"{k}\" is not in the schema"
  | .str "string" =>
    unless j matches .str _ do throw s!"{at_}: a string is expected"
  | .str "integer" =>
    match j.getInt? with
    | .ok _ => pure ()
    | .error _ => throw s!"{at_}: an integer is expected"
  | .str "array" =>
    let .arr xs := j | throw s!"{at_}: an array is expected"
    let items := schema.getObjValD "items"
    for h : i in [0:xs.size] do
      checkSchema items xs[i] s!"{at_}[{i}]"
  | .str t => throw s!"{at_}: schema type \"{t}\" is not supported by the loader"
  | _ => pure ()

/-- Read and parse one JSON file; any failure names the file. -/
def readJsonFile (p : System.FilePath) : IO Json := do
  let text ← IO.FS.readFile p
  match Json.parse text with
  | .ok j => return j
  | .error e => throw (IO.userError s!"separations: {p} does not parse as JSON: {e}")

/-- One entry from its validated JSON. -/
def separationOfJson (id path : String) (j : Json) : Except String Separation := do
  let str (k : String) : Except String String := (j.getObjVal? k) >>= Json.getStr?
  let opt (o : Json) (k : String) : Option String := ((o.getObjVal? k) >>= Json.getStr?).toOption
  let c ← j.getObjVal? "citation"
  let conditions ← match j.getObjValD "conditions" with
    | .arr xs => xs.mapM Json.getStr?
    | .null => pure #[]
    | _ => throw "\"conditions\" must be an array of strings"
  return { id, path, src := ← str "from", tgt := ← str "to", base := ← str "base",
           authors := ← (c.getObjVal? "authors" >>= Json.getStr?),
           title := ← (c.getObjVal? "title" >>= Json.getStr?),
           year := ← (c.getObjVal? "year" >>= Json.getInt?),
           venue := opt c "venue", located := ← str "located", notes := opt j "notes",
           conditions }

/-- Every entry in `dir`, sorted by file name; `none` when `dir` is not a directory. Throws, naming
the file, on the first entry that does not parse or does not validate, and when `schema.json` is
absent from an existing directory. -/
def loadSeparations (dir : System.FilePath) : IO (Option (Array Separation)) := do
  unless ← dir.isDir do return none
  let schemaPath := dir / "schema.json"
  unless ← schemaPath.pathExists do
    throw (IO.userError s!"separations: {schemaPath} is missing, so no entry can be validated")
  let schema ← readJsonFile schemaPath
  let files := ((← dir.readDir).filter fun e =>
    e.fileName.endsWith ".json" && e.fileName != "schema.json").qsort (·.fileName < ·.fileName)
  let mut out : Array Separation := #[]
  for e in files do
    let j ← readJsonFile e.path
    let id := (System.FilePath.mk e.fileName).fileStem.getD e.fileName
    match checkSchema schema j id >>= fun _ => separationOfJson id e.path.toString j with
    | .ok s => out := out.push s
    | .error msg =>
      throw (IO.userError s!"separations: {e.path} does not validate against {schemaPath}: {msg}")
  return some out

/-- The `separations/` directory of the LeanMindMap package: the first ancestor of the directory
holding this module's compiled `.olean` (found on the search path, so it works from a downstream
project, where the package sits under `.lake/packages/`) that contains `separations/schema.json`.
`none` when no such ancestor exists. -/
def packageSeparationsDir : IO (Option System.FilePath) := do
  let olean ← try some <$> findOLean `LeanMindMap.Separations catch _ => pure none
  let some olean := olean | return none
  let mut d? := olean.parent
  for _ in [0:12] do
    let some d := d? | return none
    if ← (d / "separations" / "schema.json").pathExists then return some (d / "separations")
    d? := d.parent
  return none

/-- The directory to read: the `mindmap.separationsDir` override, else the package's own. The
`String` names what was tried, for the report. -/
def separationsDirOf (override : String) : IO (String × Option System.FilePath) := do
  unless override.isEmpty do return (override, some override)
  match ← packageSeparationsDir with
  | some d => return (d.toString, some d)
  | none => return ("the LeanMindMap package's separations/ (not located on the search path)", none)

/-- Load from `separationsDirOf override`: the directory as named, and the entries (`none` when the
directory was not found). -/
def loadSeparationsFor (override : String) : IO (String × Option (Array Separation)) := do
  let (name, d?) ← separationsDirOf override
  let some d := d? | return (name, none)
  return (name, ← loadSeparations d)

end LeanMindMap
