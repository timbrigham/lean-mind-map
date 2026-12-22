import LeanMindMap

/-!
# Table tests

`#mindmap_table` rows for the principles themselves, where every answer is known from
`LeanMindMap/Arrows.lean`, plus controls:

* a choice-free statement: every cell is a null or "free", never a price;
* the same rows with the arrows that make a pair excluded: the pair must disappear.

A failed expectation throws, which fails the build.
-/

open Lean Meta LeanMindMap

namespace LeanMindMapTest

def rowOf (n : Name) (givenL : String := "LEM,AC!_Bool,AC!,WLPO,MP") (exclude : String := "") :
    MetaM TableRow :=
  withOptions (fun o => mindmap.tableExclude.set (mindmap.tableGiven.set o givenL) exclude) do
    let some r := (← tableOf #[n])[0]? | throwError "{n}: no row"
    return r

def cellOf (r : TableRow) (p : String) : MetaM GivenCell := do
  let some (_, c) := r.given.find? (·.1 == p) | throwError "{r.name}: no cell for {p}"
  return c

def expectPair (r : TableRow) (a b : String) : MetaM Unit := do
  unless r.pairs.any (fun (p, w, o) => (p == a && (w ++ o).contains b) || (p == b && (w ++ o).contains a)) do
    throwError "{r.name}: no exact pair {a} ∧ {b}; pairs {r.pairs.map (·.1)}"

def expectExactGiven (r : TableRow) (p : String) (weakest : List String) (others : List String := []) :
    MetaM Unit := do
  match ← cellOf r p with
  | .exact w o =>
    unless w.toList == weakest && o.toList == others do
      throwError "{r.name} given {p}: exact {w} (others {o}), expected {weakest} (others {others})"
  | c => throwError "{r.name} given {p}: {c.render}, expected exact {weakest}"

def expectFree (r : TableRow) (p : String) : MetaM Unit := do
  match ← cellOf r p with
  | .free => pure ()
  | c => throwError "{r.name} given {p}: {c.render}, expected free"

/-! ## Rows whose answers are known -/

/-- Conjunctions: the search splits `S → P ∧ Q` into its parts. -/
def conjProbe : Prop := LPO ∧ MPOr

def expectKnownRows : MetaM Unit := do
  -- LPO is exactly WLPO ∧ MP (`lpo_iff_wlpo_and_mp`); given WLPO, the residue is MP
  let r ← rowOf ``LPO
  expectPair r "WLPO" "MP"
  expectFree r "LEM"
  expectExactGiven r "WLPO" ["MP"] ["LPO"]
  expectExactGiven r "MP" ["WLPO"] ["LPO"]
  -- choice on Bool: exactly LEM ∧ AC!_Bool; given LEM, the weakest residue is AC!_Bool
  let c ← rowOf ``ChoiceBool
  expectPair c "LEM" "AC!_Bool"
  expectExactGiven c "LEM" ["AC!_Bool"] ["AC_Bool"]
  expectExactGiven c "AC!_Bool" ["LEM"] ["AC_Bool"]
  -- trivial answers are dropped: under LEM, no LEM consequence appears in a floor
  let m ← rowOf ``MPOr
  expectFree m "LEM"
  expectFree m "WLPO"
  expectExactGiven m "AC!_Bool" ["MP_or"]
  let u ← rowOf ``UniqueChoiceBool
  expectFree u "AC!"
  -- a pair is never "P ∧ S" with S stronger: MP_or's floor has no pair
  unless m.pairs.isEmpty do throwError "MPOr: unexpected pairs {m.pairs.map (·.1)}"
  -- a conjunction's floor holds each part
  let k ← rowOf ``conjProbe
  for l in ["LPO", "MP_or", "WLPO", "MP"] do
    unless k.floor.contains l do throwError "conjProbe: floor {k.floor} lacks {l}"
  logInfo m!"PASS table: known rows"

#eval expectKnownRows

/-! ## Control 1: a choice-free statement -/

theorem tableChoiceFree : ∀ a : Nat → Bool, (∃ n, a n = true) → ¬¬∃ n, a n = true :=
  fun _ h hn => hn h

def expectChoiceFree : MetaM Unit := do
  let r ← rowOf ``tableChoiceFree
  unless r.floor.isEmpty && r.exact.isEmpty && r.pairs.isEmpty do
    throwError "choice-free: floor {r.floor}, exact {r.exact}, pairs {r.pairs.map (·.1)}"
  for (p, c) in r.given do
    match c with
    | .exact .. | .between .. =>
      -- a provable statement is implied by everything; a residue would be wrong
      if !(c matches .between #[] _) then throwError "choice-free given {p}: {c.render}"
    | _ => pure ()
  logInfo m!"PASS table: choice-free control"

#eval expectChoiceFree

/-! ## Control 2: excluding the arrows removes the pair

With `lpo_iff_wlpo_and_mp` and `lpo_of_wlpo_of_mp` excluded, nothing derives LPO from WLPO and MP,
so the pair and the given-WLPO residue must go. -/

def expectExclusion : MetaM Unit := do
  let r ← rowOf ``LPO (exclude := "LeanMindMap.lpo_iff_wlpo_and_mp,LeanMindMap.lpo_of_wlpo_of_mp")
  if r.pairs.any (fun (p, w, o) => (p == "WLPO" && (w ++ o).contains "MP") ||
      (p == "MP" && (w ++ o).contains "WLPO")) then
    throwError "exclusion: the pair WLPO ∧ MP survived"
  match ← cellOf r "WLPO" with
  | .exact w _ => if w.contains "MP" then throwError "exclusion: given WLPO still exact MP"
  | _ => pure ()
  logInfo m!"PASS table: exclusion removes the pair"

#eval expectExclusion

-- the rendered table, for reading
set_option mindmap.tableGiven "LEM,AC!_Bool" in
#mindmap_table LeanMindMap.ChoiceBool LeanMindMap.MPOr

end LeanMindMapTest
