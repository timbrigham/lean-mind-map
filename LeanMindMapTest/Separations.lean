import LeanMindMap

/-!
# Separation tests

Cited separations are read from `separations/` (relative to the working directory, where
`lake build` runs). Entries are looked up by their `(from, to)` pair, never by file name, so a
re-hashed file does not break a test. A failed expectation throws, which fails the build.
-/

open Lean Meta LeanMindMap

namespace LeanMindMapTest.Separations

/-- The loaded entries; throws if the directory is absent or empty, so no test here is vacuous. -/
def entries : MetaM (Array Separation) := do
  let dir := mindmap.separationsDir.get (← getOptions)
  let some es ← loadSeparations dir | throwError "separations directory {dir} not found"
  if es.size < 6 then throwError "expected at least 6 cited entries in {dir}, got {es.size}"
  return es

/-- The entry citing `src` does not imply `tgt`. -/
def entryFor (src tgt : String) : MetaM Separation := do
  let some e := (← entries).find? (fun e => e.src == src && e.tgt == tgt)
    | throwError "no cited entry {src} does not imply {tgt}"
  return e

/-- Throw unless the statement `n` is reported not to imply `tgt`, through a cited entry whose pair
is `(src, citedTgt)`; `cited` says whether the fact must be the entry itself (no rule applied).
Returns the conclusion. -/
def expectNotImplies (n : Name) (tgt src citedTgt : String) (cited : Bool) :
    MetaM SepConclusion := do
  let e ← entryFor src citedTgt
  let r ← priceOf n
  let some c := r.seps.notImplies.find? (·.other == tgt)
    | throwError "{n}: not reported as not implying {tgt}; got {r.seps.notImplies.map (·.other)}"
  unless c.fact.entry.id == e.id do
    throwError "{n}: cites {c.fact.entry.id}, expected the ({src}, {citedTgt}) entry {e.id}"
  unless c.fact.isCited == cited do throwError "{n}: cited-or-derived is {c.fact.isCited}"
  let text ← (← r.render).toString
  unless (text.splitOn s!"cited entry {e.id}").length > 1 do
    throwError "{n}: the report does not name entry {e.id}:\n{text}"
  unless (text.splitOn "separations (CITED, not kernel-checked):").length > 1 do
    throwError "{n}: the report has no separations section"
  return c

/-! ## Cited, through the statement itself as an upper bound -/

def expectLpoNotLem : MetaM Unit := do
  let c ← expectNotImplies ``LPO "LEM" "LPO" "LEM" true
  logInfo m!"PASS LPO does not imply LEM: {c.fact.provenance} (entry file {c.fact.entry.id}.json)"

#eval expectLpoNotLem

def expectLlpoNotLpo : MetaM Unit := do
  let c ← expectNotImplies ``LLPO "LPO" "LLPO" "LPO" true
  logInfo m!"PASS LLPO does not imply LPO: {c.fact.provenance}"

#eval expectLlpoNotLpo

/-! ## Derived

* R2: WLPO does not imply MP (cited) and LPO → MP (`mp_of_lpo`) give WLPO does not imply LPO.
* R1: WLPO does not imply MP (cited) and WLPO → LLPO (`llpo_of_wlpo`) give LLPO does not imply MP.
* R1 then R2: LPO does not imply LEM (cited), LPO → MP and nothing but LEM implies LEM give
  MP does not imply LEM. -/

def expectDerived : MetaM Unit := do
  let c ← expectNotImplies ``WLPO "LPO" "WLPO" "MP" false
  unless c.fact.bwd.map edgeLabel == [toString ``mp_of_lpo] do
    throwError "WLPO/LPO: R2 chain {c.fact.bwd.map edgeLabel}, expected [mp_of_lpo]"
  unless c.fact.fwd.isEmpty do throwError "WLPO/LPO: unexpected R1 chain"
  logInfo m!"PASS derived (R2) WLPO does not imply LPO: {c.fact.provenance}"
  let d ← expectNotImplies ``LLPO "MP" "WLPO" "MP" false
  unless d.fact.fwd.map edgeLabel == [toString ``llpo_of_wlpo] do
    throwError "LLPO/MP: R1 chain {d.fact.fwd.map edgeLabel}, expected [llpo_of_wlpo]"
  logInfo m!"PASS derived (R1) LLPO does not imply MP: {d.fact.provenance}"
  let m ← expectNotImplies ``MP "LEM" "LPO" "LEM" false
  logInfo m!"PASS derived (R1) MP does not imply LEM: {m.fact.provenance}"

#eval expectDerived

-- the WLPO report, with its provenance lines
#mindmap_price LeanMindMap.WLPO

/-! ## Control: a statement with a floor and no upper bound

`FloorOnly` implies LPO (so its floor holds LPO, WLPO, LLPO, MP), and nothing is declared to imply
it. LPO's own separation (LPO does not imply LEM) must NOT become "FloorOnly does not imply LEM":
FloorOnly may be stronger than LPO. The R2 conclusions ("X does not imply FloorOnly", from
X does not imply a floor principle) are valid and may appear; they are printed, not asserted
absent. -/

def FloorOnly : Prop := LPO ∧ ∀ n : Nat, n + 0 = n

theorem lpo_of_floorOnly (h : FloorOnly) : LPO := h.1

def expectControl : MetaM Unit := do
  let r ← priceOf ``FloorOnly
  unless r.floorLabels.contains "LPO" do throwError "control: floor {r.floorLabels} lacks LPO"
  unless r.upperLabels.isEmpty do throwError "control: upper bounds {r.upperLabels}, expected none"
  -- the control has teeth only if a floor principle carries a separation
  unless r.seps.facts.any (fun f => f.y == "LPO" && f.w == "LEM") do
    throwError "control is vacuous: LPO does not imply LEM is not among the facts"
  unless r.seps.notImplies.isEmpty do
    throwError "control: a floor gave 'does not imply' conclusions {r.seps.notImplies.map (·.other)}"
  logInfo m!"PASS control: floor {r.floorLabels}, no upper bound, no 'statement does not imply' \
    conclusion; R2 conclusions (X does not imply the statement): \
    {r.seps.notImpliedBy.map fun c => s!"{c.other} via {c.via}"}"

#eval expectControl

/-! ## Loud failure on a malformed entry

A scratch copy of `separations/` in a fresh temporary directory: the clean copy must load all
entries (the positive control), and each malformed variant must make the loader, and a price
report, throw with the file named. A missing directory is reported as not loaded. -/

/-- Run `x` with `mindmap.separationsDir` set to `dir`. -/
def withSepDir {α : Type} (dir : String) (x : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun c =>
    { c with toCold := { c.toCold with
      options := mindmap.separationsDir.set c.toCold.options dir } }) x

/-- Throw unless `x` throws an error whose message contains `needle`. -/
def expectThrows (what needle : String) (x : MetaM Unit) : MetaM Unit := do
  let msg? ← try x; pure none catch ex => pure (some (← ex.toMessageData.toString))
  let some msg := msg? | throwError "{what}: did not fail"
  unless (msg.splitOn needle).length > 1 do throwError "{what}: failed without naming {needle}: {msg}"

def expectMalformedFails : MetaM Unit := do
  let src : System.FilePath := ⟨mindmap.separationsDir.get (← getOptions)⟩
  let tmp ← IO.FS.createTempDir
  try
    for e in ← src.readDir do
      if e.fileName.endsWith ".json" then
        IO.FS.writeFile (tmp / e.fileName) (← IO.FS.readFile e.path)
    let n := (← entries).size
    let some clean ← loadSeparations tmp | throwError "scratch copy not loaded"
    unless clean.size == n do throwError "scratch copy loaded {clean.size} of {n}"
    let cases : List (String × String × String) := [
      ("bad JSON", "{ \"from\": \"LPO\", ", "does not parse"),
      ("missing required field", "{\"from\": \"LPO\", \"to\": \"LEM\", \"base\": \"BISH\", \
        \"citation\": {\"authors\": \"A\", \"title\": \"T\", \"year\": 2020}}", "located"),
      ("misspelled field", "{\"from\": \"LPO\", \"to\": \"LEM\", \"base\": \"BISH\", \
        \"citation\": {\"authors\": \"A\", \"title\": \"T\", \"year\": 2020}, \
        \"located\": \"p. 1\", \"lcoated\": \"p. 1\"}", "lcoated"),
      ("year not an integer", "{\"from\": \"LPO\", \"to\": \"LEM\", \"base\": \"BISH\", \
        \"citation\": {\"authors\": \"A\", \"title\": \"T\", \"year\": \"2020\"}, \
        \"located\": \"p. 1\"}", "integer")]
    for (what, text, needle) in cases do
      IO.FS.writeFile (tmp / "zz_malformed.json") text
      expectThrows s!"loader, {what}" "zz_malformed.json" do
        let _ ← loadSeparations tmp
      expectThrows s!"loader, {what}" needle do
        let _ ← loadSeparations tmp
      expectThrows s!"price report, {what}" "zz_malformed.json" do
        let _ ← withSepDir tmp.toString (priceOf ``LPO)
    -- a well-formed entry naming no principle fails when the report closes the entries
    IO.FS.writeFile (tmp / "zz_malformed.json") "{\"from\": \"LPOX\", \"to\": \"LEM\", \
      \"base\": \"BISH\", \"citation\": {\"authors\": \"A\", \"title\": \"T\", \"year\": 2020}, \
      \"located\": \"p. 1\"}"
    expectThrows "price report, unknown label" "LPOX" do
      let _ ← withSepDir tmp.toString (priceOf ``LPO)
    -- schema.json missing from an existing directory
    IO.FS.removeFile (tmp / "zz_malformed.json")
    IO.FS.removeFile (tmp / "schema.json")
    expectThrows "loader, no schema" "schema.json" do
      let _ ← loadSeparations tmp
  finally
    IO.FS.removeDirAll tmp
  -- a missing directory is "not loaded", never an empty list
  let missing := (src / "no-such-subdirectory").toString
  let r ← withSepDir missing (priceOf ``LPO)
  unless r.seps.entries.isNone do throwError "missing directory read as loaded"
  let text ← (← r.render).toString
  unless (text.splitOn "not loaded:").length > 1 do throwError "missing directory not reported"
  logInfo m!"PASS malformed entries fail loudly (4 malformed variants, unknown label, no schema); \
    missing directory reported as not loaded"

#eval expectMalformedFails

/-! ## The CI graph: deterministic, sorted keys, separations labelled -/

def expectGraph : MetaM Unit := do
  let a := jsonSortedText (← principleGraphJson)
  let b := jsonSortedText (← principleGraphJson)
  unless a == b do throwError "graph JSON differs between two runs"
  for needle in ["\"status\": \"kernel-checked\"", "\"status\": \"cited, not kernel-checked\"",
      "\"status\": \"derived from a cited entry by R1/R2, not kernel-checked\"",
      "\"LeanMindMap.mp_of_lpo\""] do
    unless (a.splitOn needle).length > 1 do throwError "graph JSON lacks {needle}"
  -- keys ascending: "arrows" is printed before "separations"
  unless ((a.splitOn "\"arrows\"")[0]!).length < ((a.splitOn "\"separations\"")[0]!).length do
    throwError "graph JSON keys are not in ascending order"
  logInfo m!"PASS graph: {a.length} characters, identical on two runs, keys ascending"

#eval expectGraph

end LeanMindMapTest.Separations
