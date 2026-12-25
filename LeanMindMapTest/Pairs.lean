import LeanMindMapTest.Table

/-!
# Two principles together, and lemmas the table refuses

`#mindmap_price` combines two floor principles into an exact pair, and names the single principle
the pair amounts to when that is proved. `#mindmap_table` does the same, and names the lemmas it
refused for their axioms. Except where a test says otherwise, no statement here unfolds to a
principle or to a conjunction, so every answer has to come from the lemmas given.

The controls (`expectNoPair`) are statements with one lemma missing, outside the base, or out of the
pair search's reach: they must have no exact answer. A failed expectation throws, which fails the
build.
-/

open Lean Meta LeanMindMap

namespace LeanMindMapTest.Pairs

/-- A statement equivalent to `p` that does not unfold to `p`. The tag keeps two wrappers of the same
`p` apart. -/
def Wrap (tag : Nat) (p : Prop) : Prop := ∀ n : Nat, n = tag → p

theorem wrap {tag : Nat} {p : Prop} (h : p) : Wrap tag p := fun _ _ => h
theorem unwrap {tag : Nat} {p : Prop} (h : Wrap tag p) : p := h tag rfl

/-! ## A pair that amounts to one principle: `WLPO ∧ MP` is `LPO` -/

def Named : Prop := Wrap 1 LPO
theorem wlpo_of_named (h : Named) : WLPO := wlpo_of_lpo (unwrap h)
theorem mp_of_named (h : Named) : MP := mp_of_lpo (unwrap h)
theorem named_of_lpo (h : LPO) : Named := wrap h

/-! ## A pair with no single principle, from a lemma `P → Q → S` -/

def Curried : Prop := Wrap 2 (WLEM ∧ MP)
theorem wlem_of_curried (h : Curried) : WLEM := (unwrap h).1
theorem mp_of_curried (h : Curried) : MP := (unwrap h).2
theorem curried_of_mp_of_wlem (hm : MP) (hw : WLEM) : Curried := wrap ⟨hw, hm⟩

/-! ## The same, from a lemma `P ∧ Q → S` -/

def Conjoined : Prop := Wrap 3 (WLEM ∧ MP)
theorem wlem_of_conjoined (h : Conjoined) : WLEM := (unwrap h).1
theorem mp_of_conjoined (h : Conjoined) : MP := (unwrap h).2
theorem conjoined_of_and (h : WLEM ∧ MP) : Conjoined := wrap h

/-! ## A definition that is a conjunction, with no lemma about it -/

def Plain : Prop := WLEM ∧ MP

/-- The definition one step away from the statement. -/
def NearPlain : Prop := Wrap 11 (WLEM ∧ MP)
theorem plain_of_nearPlain (h : NearPlain) : Plain := unwrap h
theorem nearPlain_of_plain (h : Plain) : NearPlain := wrap h

/-- Implied by the definition, and with nothing in the floor. -/
def OnlyUpper : Prop := Wrap 41 (WLEM ∧ MP)
theorem onlyUpper_of_plain (h : Plain) : OnlyUpper := wrap h

/-! ## A pair with a spare part: `LPO ∧ WLPO` is `LPO` -/

def Spare : Prop := Wrap 12 LPO
theorem lpo_of_spare (h : Spare) : LPO := unwrap h
theorem spare_of_lpo_of_wlpo (h : LPO) (_ : WLPO) : Spare := wrap h

/-! ## The way back as an iff under a hypothesis -/

def IffBack : Prop := Wrap 26 (WLEM ∧ MP)
theorem wlem_of_iffBack (h : IffBack) : WLEM := (unwrap h).1
theorem mp_of_iffBack (h : IffBack) : MP := (unwrap h).2
theorem iffBack_iff_mp (hw : WLEM) : IffBack ↔ MP := ⟨fun h => (unwrap h).2, fun hm => wrap ⟨hw, hm⟩⟩

/-! ## Universes -/

universe u

/-- The floor is about the statement at universe 0, the way back about every universe. -/
def UnivApart : Prop := ∀ (α : Type u) (_ : α), WLEM ∧ MP
theorem wlem_of_univApart (h : UnivApart.{0}) : WLEM := (h Nat 0).1
theorem mp_of_univApart (h : UnivApart.{0}) : MP := (h Nat 0).2
theorem univApart_of_mp_of_wlem (hm : MP) (hw : WLEM) : UnivApart.{u} := fun _ _ => ⟨hw, hm⟩

/-- Every direction is about the statement at universe 0. -/
def UnivZero : Prop := ∀ (α : Type u) (_ : α) (n : Nat), n = 13 → WLEM ∧ MP
theorem wlem_of_univZero (h : UnivZero.{0}) : WLEM := (h Nat 0 13 rfl).1
theorem mp_of_univZero (h : UnivZero.{0}) : MP := (h Nat 0 13 rfl).2
theorem univZero_of_mp_of_wlem (hm : MP) (hw : WLEM) : UnivZero.{0} := fun _ _ _ _ => ⟨hw, hm⟩

/-! ## The axioms of the way back -/

def ViaPropext : Prop := Wrap 35 (WLEM ∧ MP)
theorem wlem_of_viaPropext (h : ViaPropext) : WLEM := (unwrap h).1
theorem mp_of_viaPropext (h : ViaPropext) : MP := (unwrap h).2
theorem viaPropext_of_wlem_of_mp (hw : WLEM) (hm : MP) : ViaPropext :=
  wrap (propext (Iff.intro And.symm And.symm) ▸ (⟨hm, hw⟩ : MP ∧ WLEM))

/-! ## A way back that is located but does not compose: the universes differ -/

def Low : Prop := ∀ (α : Type u) (_ : α) (n : Nat), n = 36 → WLEM ∧ MP
def High : Prop := ∀ (α : Type u) (_ : α) (n : Nat), n = 37 → WLEM ∧ MP
def Uncomposed : Prop := Wrap 38 (WLEM ∧ MP)
theorem wlem_of_uncomposed (h : Uncomposed) : WLEM := (unwrap h).1
theorem mp_of_uncomposed (h : Uncomposed) : MP := (unwrap h).2
theorem uncomposed_of_low (h : Low.{0}) : Uncomposed := wrap (h Nat 0 36 rfl)
theorem low_of_high (h : High.{u}) : Low.{u} := fun α a _ _ => h α a 37 rfl
theorem high_of_wlem_of_mp (hw : WLEM) (hm : MP) : High.{1} := fun _ _ _ _ => ⟨hw, hm⟩

/-! ## Controls: one direction missing -/

/-- Both principles are in the floor; nothing leads back. -/
def NoWayBack : Prop := Wrap 4 (WLEM ∧ MP)
theorem wlem_of_noWayBack (h : NoWayBack) : WLEM := (unwrap h).1
theorem mp_of_noWayBack (h : NoWayBack) : MP := (unwrap h).2

/-- The way back needs both principles, but only one is in the floor. -/
def OneFloor : Prop := Wrap 5 (WLEM ∧ MP)
theorem wlem_of_oneFloor (h : OneFloor) : WLEM := (unwrap h).1
theorem oneFloor_of_mp_of_wlem (hm : MP) (hw : WLEM) : OneFloor := wrap ⟨hw, hm⟩

/-- The floor holds WLPO and MP, which give LPO, but nothing leads from LPO back. -/
def LpoOneWay : Prop := Wrap 6 LPO
theorem wlpo_of_lpoOneWay (h : LpoOneWay) : WLPO := wlpo_of_lpo (unwrap h)
theorem mp_of_lpoOneWay (h : LpoOneWay) : MP := mp_of_lpo (unwrap h)

/-- LPO leads back, but the floor lacks MP. -/
def LpoHalfFloor : Prop := Wrap 7 LPO
theorem wlpo_of_lpoHalfFloor (h : LpoHalfFloor) : WLPO := wlpo_of_lpo (unwrap h)
theorem lpoHalfFloor_of_lpo (h : LPO) : LpoHalfFloor := wrap h

/-- The way back uses `Classical.choice`: it must be refused, and named. -/
def ClassicalBack : Prop := Wrap 8 (WLEM ∧ MP)
theorem wlem_of_classicalBack (h : ClassicalBack) : WLEM := (unwrap h).1
theorem mp_of_classicalBack (h : ClassicalBack) : MP := (unwrap h).2
theorem classicalBack_of_mp_of_wlem (_ : MP) (_ : WLEM) : ClassicalBack :=
  wrap ⟨fun _ => Classical.em _, fun _ h => Classical.byContradiction h⟩

/-- A known limit of `#mindmap_price`: the way back needs a step from `WLEM` before the two parts
meet. `#mindmap_table` finds the pair when one part is a given principle. -/
def FarBack : Prop := Wrap 14 (WLEM ∧ MP)
def Halfway : Prop := Wrap 15 WLEM
theorem halfway_of_wlem (h : WLEM) : Halfway := wrap h
theorem wlem_of_farBack (h : FarBack) : WLEM := (unwrap h).1
theorem mp_of_farBack (h : FarBack) : MP := (unwrap h).2
theorem farBack_of_halfway_of_mp (h : Halfway) (hm : MP) : FarBack := wrap ⟨unwrap h, hm⟩

/-- The same, with a spare part: only the table finds the pair, and it amounts to `LPO`. -/
def FarSpare : Prop := Wrap 16 LPO
def HalfwayLpo : Prop := Wrap 17 LPO
theorem halfwayLpo_of_lpo (h : LPO) : HalfwayLpo := wrap h
theorem lpo_of_farSpare (h : FarSpare) : LPO := unwrap h
theorem farSpare_of_halfwayLpo_of_wlpo (h : HalfwayLpo) (_ : WLPO) : FarSpare := wrap (unwrap h)

def pairLabels (r : PriceResult) : List String := (r.exactPairs.map (·.label)).toList

def expectPairs (n : Name) (pairs exact : List String) : MetaM PriceResult := do
  let r ← priceOf n #[`LeanMindMapTest.Pairs]
  unless pairLabels r == pairs && r.exact.toList == exact do
    throwError "{n}: pairs {pairLabels r}, exact {r.exact}; expected {pairs} and {exact}"
  return r

/-- Whether `s` holds `part`. -/
def holds (s part : String) : Bool := (s.splitOn part).length > 1

def expectPairPrices : MetaM Unit := do
  let r ← expectPairs ``Named ["WLPO ∧ MP"] ["LPO"]
  unless r.floorLabels.contains "LPO" do throwError "Named: exact LPO, but the floor lacks it"
  -- the chains found first stay as they are, with no detour through the pair
  unless r.floor.any (fun a => a.label == "MP" && chainLabel a.chain == toString ``mp_of_named) do
    throwError "Named: the chain to MP is not the direct one"
  for a in r.floor do
    let some t := a.term? | throwError "Named: {a.label} failed"
    let (P, _) ← principleStmt a.princ
    unless (← kernelCheck (mkForall `h .default a.stmtInst P) t).isNone do
      throwError "Named: the floor term of {a.label} does not check"
    if (← termFootprint t).contains ``Classical.choice then
      throwError "Named: {a.label} uses choice"
  let c ← expectPairs ``Curried ["MP ∧ WLEM"] []
  let text ← (← c.render).toString
  unless holds text "exact [MP ∧ WLEM]" do throwError "Curried: the summary lacks the pair: {text}"
  let j ← c.json
  unless (j.getObjValD "exact_pairs").compress ==
      "[{\"chain_back\":[\"LeanMindMapTest.Pairs.curried_of_mp_of_wlem\"],\
        \"principles\":[\"MP\",\"WLEM\"],\"specialization\":[],\"status\":\"kernel-checked\",\
        \"term_axioms\":[],\"witness_axioms\":[]}]" do
    throwError "Curried: JSON pairs {(j.getObjValD "exact_pairs").compress}"
  discard <| expectPairs ``Conjoined ["WLEM ∧ MP"] []
  let p ← expectPairs ``Plain ["WLEM ∧ MP"] []
  unless holds (← (← p.render).toString) "chain back: (the statement unfolds to the conjunction)" do
    throwError "Plain: the chain back is not described"
  discard <| expectPairs ``NearPlain ["WLEM ∧ MP"] []
  let ib ← expectPairs ``IffBack ["WLEM ∧ MP"] []
  unless holds (← (← ib.render).toString) s!"chain back: {``iffBack_iff_mp}.mpr" do
    throwError "IffBack: the chain back does not name the direction of the iff"
  -- a spare part: the single principle is exact, on both sides, and the pair is not listed
  let s ← expectPairs ``Spare [] ["LPO"]
  -- what implies LPO, and what LPO implies, are listed too
  for l in ["LPO", "LEM", "AC_Bool"] do
    unless s.upperLabels.contains l do throwError "Spare: {l} is not an upper bound"
  for l in ["LPO", "WLPO", "MP"] do
    unless s.floorLabels.contains l do throwError "Spare: {l} is not in the floor"
  for a in s.upper do
    let some t := a.term? | throwError "Spare: {a.label} failed"
    let (P, _) ← principleStmt a.princ
    unless (← kernelCheck (mkForall `h .default P a.stmtInst) t).isNone do
      throwError "Spare: the upper bound {a.label} does not check"
    if (← termFootprint t).contains ``Classical.choice then throwError "Spare: {a.label} uses choice"
  -- directions at different universe instances: no pair, and the report says why
  let ua ← expectPairs ``UnivApart [] []
  unless holds (← (← ua.render).toString)
      "MP ∧ WLEM: the directions specialize the statement's universes differently" do
    throwError "UnivApart: the mismatch is not reported"
  let uz ← expectPairs ``UnivZero ["MP ∧ WLEM"] []
  unless holds (← (← uz.render).toString) "specialized at [u := 0]" do
    throwError "UnivZero: the specialization is not reported"
  -- the axioms of the way back, in the text and in the JSON
  let vp ← expectPairs ``ViaPropext ["WLEM ∧ MP"] []
  unless holds (← (← vp.render).toString) "chain axioms [propext]; composed term axioms [propext]" do
    throwError "ViaPropext: the axioms of the way back are not in the text"
  unless holds ((← vp.json).getObjValD "exact_pairs").compress
      "\"term_axioms\":[\"propext\"],\"witness_axioms\":[\"propext\"]" do
    throwError "ViaPropext: the axioms of the way back are not in the JSON"
  -- a chain back that does not compose is reported as failed, never as a pair
  let un ← expectPairs ``Uncomposed [] []
  unless holds (← (← un.render).toString) "WLEM ∧ MP: FAILED to check" do
    throwError "Uncomposed: the failure is not reported"
  let some row := (← withOptions (mindmap.tableGiven.set · "FAN_D")
      (tableOf #[``Uncomposed] #[`LeanMindMapTest.Pairs]))[0]? | throwError "Uncomposed: no row"
  unless row.pairs.isEmpty && row.failures.any (·.startsWith "WLEM ∧ MP: ") &&
      !holds row.render "FAILED to check" do
    throwError "Uncomposed: the table reads {row.failures}"
  -- a statement with an exact principle is not also given a pair
  discard <| expectPairs ``LPO [] ["LPO"]
  logInfo m!"PASS pairs: named, curried, conjoined, defined, iff, spare part, universes"

#eval expectPairPrices

def expectNoPair : MetaM Unit := do
  for (n, floor) in [(``NoWayBack, ["WLEM", "MP"]), (``OneFloor, ["WLEM"]),
      (``LpoOneWay, ["WLPO", "MP"]), (``LpoHalfFloor, ["WLPO"]),
      (``ClassicalBack, ["WLEM", "MP"]), (``FarBack, ["WLEM", "MP"]),
      (``FarSpare, ["LPO", "WLPO"])] do
    let r ← expectPairs n [] []
    -- the control is only a control if the floor it should have is there
    for l in floor do
      unless r.floorLabels.contains l do throwError "{n}: floor {r.floorLabels} lacks {l}"
    if n == ``LpoOneWay && r.floorLabels.contains "LPO" then
      throwError "LpoOneWay: LPO was added to the floor without an exact price"
    if n == ``ClassicalBack && !r.outsideBase.any (·.1 == toString ``classicalBack_of_mp_of_wlem) then
      throwError "{n}: the refused lemma is not named: {r.outsideBase}"
  -- it is named even when the search stops at the floor principles
  let d ← withOptions (mindmap.maxDepth.set · 1) (expectPairs ``ClassicalBack [] [])
  unless d.outsideBase.any (·.1 == toString ``classicalBack_of_mp_of_wlem) do
    throwError "ClassicalBack at depth 1: the refused lemma is not named: {d.outsideBase}"
  -- the control turns positive once the lemma is allowed, so the rule is what blocks it
  let r ← withOptions (mindmap.allowOutsideBase.set · true) (priceOf ``ClassicalBack #[`LeanMindMapTest.Pairs])
  unless pairLabels r == ["MP ∧ WLEM"] do
    throwError "ClassicalBack with outside-base edges allowed: pairs {pairLabels r}"
  logInfo m!"PASS pairs: no exact price with a direction missing or refused"

#eval expectNoPair

/-! ## The table agrees with the price -/

/-- `FreeOne` follows from `LPO` through two of its consequences together, which only the search from
the given `LPO` finds. `LPO` is then exact. -/
def FreeStep : Prop := Wrap 32 True
def FreeOne : Prop := Wrap 33 LPO
theorem freeStep_of_wlpo_of_mp (_ : WLPO) (_ : MP) : FreeStep := wrap trivial
theorem freeOne_of_freeStep_of_lpo (_ : FreeStep) (h : LPO) : FreeOne := wrap h
theorem lpo_of_freeOne (h : FreeOne) : LPO := unwrap h

/-- Statements that lead to more statements than the node bound allows still get a row, with the
answers that were located before the bound was reached. -/
def expectTableAtBounds : MetaM Unit := do
  for nodes in [1, 2, 3, 4, 6, 9] do
    for depth in [1, 2, 6] do
      let rows ← withOptions (fun o => mindmap.maxDepth.set (mindmap.maxNodes.set o nodes) depth)
        (tableOf #[``Named, ``Spare, ``Curried] #[`LeanMindMapTest.Pairs])
      unless rows.size == 3 do throwError "bounds {nodes}, {depth}: {rows.size} rows"
      for r in rows do
        for (p, w, o) in r.pairs do
          for l in #[p] ++ w ++ o do
            if r.upper.contains l || !r.floor.contains l then
              throwError "{r.name} at {nodes}, {depth}: pair {p} ∧ {w ++ o}, floor {r.floor}, \
                upper {r.upper}"
        for l in r.exact do
          unless r.floor.contains l && r.upper.contains l do throwError "{r.name}: exact {l}"
  logInfo m!"PASS table: every row is returned at small search bounds"

#eval expectTableAtBounds

def expectTablePairs : MetaM Unit := do
  let table (n : Name) (given : String) : MetaM TableRow :=
    withOptions (mindmap.tableGiven.set · given) do
      let some r := (← tableOf #[n] #[`LeanMindMapTest.Pairs])[0]? | throwError "{n}: no row"
      return r
  -- (statement, given, exact, pairs); `MP_or` is given where the pair must not come from the column.
  -- `LPO` is also `WLPO ∧ MP`, which the table lists; `LPO ∧ WLPO` must never appear
  for (n, given, exact, pairs) in [(``Named, "MP_or", ["LPO"], [("WLPO", ["MP"])]),
      (``Curried, "MP_or", [], [("MP", ["WLEM"])]), (``Plain, "MP_or", [], [("WLEM", ["MP"])]),
      (``Spare, "MP_or", ["LPO"], [("WLPO", ["MP"])]), (``Spare, "WLPO", ["LPO"], [("WLPO", ["MP"])]),
      (``FarBack, "MP_or", [], []), (``FarBack, "WLEM", [], [("WLEM", ["MP"])]),
      (``FarSpare, "MP_or", [], []), (``FarSpare, "WLPO", ["LPO"], [("WLPO", ["MP"])]),
      (``FreeOne, "LPO", ["LPO"], [("WLPO", ["MP"])]), (``ClassicalBack, "WLEM", [], []), (``NoWayBack, "WLEM", [], [])] do
    let r ← table n given
    let got := r.pairs.toList.map fun (p, w, o) => (p, (w ++ o).toList)
    unless r.exact.toList == exact && got == pairs && r.failures.isEmpty do
      throwError "{n} given {given}: exact {r.exact}, pairs {got}, failures {r.failures}"
    -- with nothing extra from the given column, the table's lists are the price's
    if given == "MP_or" then
      let p ← priceOf n #[`LeanMindMapTest.Pairs]
      unless p.floorLabels == r.floor && p.upperLabels == r.upper && p.exact == r.exact do
        throwError "{n}: the table's floor, upper bounds or exact differ from the price's"
  -- the given cells use the pair: one part leaves the other, and what proves both proves the statement
  for n in [``Curried, ``Conjoined, ``Plain, ``NearPlain, ``IffBack] do
    for (given, other) in [("WLEM", "MP"), ("MP", "WLEM")] do
      let some (_, GivenCell.exact w o) := (← table n given).given[0]?
        | throwError "{n} given {given}: not exact"
      unless (w ++ o).contains other do throwError "{n} given {given}: exact {w ++ o}"
    let some (_, GivenCell.free) := (← table n "LEM").given[0]? | throwError "{n} given LEM: not free"
  -- also a pair that is only an upper pair, behind a definition that unfolds to the conjunction
  let up ← table ``OnlyUpper "WLEM"
  unless up.pairs.isEmpty && up.upperPairs == #[("WLEM", "MP")] do
    throwError "OnlyUpper: {up.render}"
  let some (_, GivenCell.between _ by_) := up.given[0]? | throwError "OnlyUpper: {up.render}"
  unless by_.contains "MP" do throwError "OnlyUpper given WLEM: implied by {by_}"
  -- the given cells use the single principle that a pair amounts to
  for n in [``Named, ``Spare] do
    let some (_, GivenCell.exact w _) := (← table n "BI_D").given[0]?
      | throwError "{n} given BI_D: not exact"
    unless w.contains "LPO" do throwError "{n} given BI_D: exact {w}"
  logInfo m!"PASS table: pairs and single principles agree with the price"

#eval expectTablePairs

/-! ## The table names what it refused -/

/-- The only lemma towards a principle uses `Classical.choice`. -/
def Refused : Prop := Wrap 9 MP
theorem mp_of_refused (_ : Refused) : MP := fun _ h => Classical.byContradiction h

/-- Given WLEM, the only lemma back is a two-hypothesis one that uses `Classical.choice`. -/
def RefusedGiven : Prop := Wrap 10 MP
theorem refusedGiven_of_wlem_of_mp (_ : WLEM) (_ : MP) : RefusedGiven :=
  wrap fun _ h => Classical.byContradiction h

/-- `RefusedStep` would follow from `BI_D`, but only by a lemma that uses `Classical.choice`. The way
on to `PastRefused` needs a second hypothesis, so the row's own searches never meet that lemma: only
the search from the given principle does. -/
def RefusedStep : Prop := Wrap 18 LEM
def PastRefused : Prop := Wrap 19 MP
theorem refusedStep_of_barInduction (_ : BarInductionD) : RefusedStep := wrap Classical.em
theorem pastRefused_of_refusedStep_of_dc (h : RefusedStep) (_ : DependentChoice) : PastRefused :=
  wrap (mp_of_lem (unwrap h))

/-- `Closed` follows from two consequences of `LEM` together, and only from there does the search from
`LEM` meet the lemma that uses `Classical.choice`. -/
def Closed : Prop := Wrap 27 (WLEM ∧ MP)
def PastClosed : Prop := Wrap 28 LEM
theorem closed_of_wlem_of_mp (hw : WLEM) (hm : MP) : Closed := wrap ⟨hw, hm⟩
theorem pastClosed_of_closed (_ : Closed) : PastClosed := wrap Classical.em

def expectRefusedNamed : MetaM Unit := do
  let table (n : Name) (given : String) : MetaM (TableRow × String) :=
    withOptions (mindmap.tableGiven.set · given) do
      let rows ← tableOf #[n] #[`LeanMindMapTest.Pairs]
      let some r := rows[0]? | throwError "{n}: no row"
      return (r, renderTable rows (← getOptions))
  let none_ := "in the rows' searches none"
  let noneGiven := "while working out what a given principle implies none"
  for (n, given, lemma_) in [(``Refused, "FAN_D", ``mp_of_refused),
      (``RefusedGiven, "WLEM", ``refusedGiven_of_wlem_of_mp)] do
    let (r, text) ← table n given
    unless r.outsideBase == #[(toString lemma_, #[``Classical.choice])] do
      throwError "{n}: refused {r.outsideBase}"
    unless r.floor.isEmpty && r.upper.isEmpty do throwError "{n}: a refused lemma was used"
    unless holds text s!"NOT used (witness outside the base): {lemma_}: uses [Classical.choice]" &&
        holds text "in the rows' searches 1, each named under the rows that met it" do
      throwError "{n}: the text does not name the refused lemma: {text}"
    unless holds text "excluded by mindmap.tableExclude: none" do throwError "{n}: header: {text}"
    unless holds r.json.compress "\"outside_base\":[{\"axioms\":[\"Classical.choice\"]" do
      throwError "{n}: JSON {r.json.compress}"
  -- met only while working out what the given principle implies: named under the header
  let (r, text) ← table ``PastRefused "BI_D"
  let line := s!"given BI_D: NOT used (witness outside the base): {``refusedStep_of_barInduction}: \
    uses [Classical.choice]"
  unless r.outsideBase.isEmpty && holds text none_ && !holds text noneGiven && holds text line do
    throwError "PastRefused: the refused lemma is not named: {text}"
  let some (_, GivenCell.notLocated) := r.given[0]? | throwError "PastRefused: a refused lemma was used"
  -- met from a statement that needs two consequences of the given principle
  let (r, _) ← table ``PastRefused "LEM"
  unless r.givenOutside.any (·.2.1 == toString ``pastClosed_of_closed) do
    throwError "given LEM: {``pastClosed_of_closed} is not named: {r.givenOutside.map (·.2.1)}"
  -- met only because both its hypotheses follow from the given principle: at depth 1 the search from
  -- `LEM` reaches `WLEM` and `MP` and stops there
  let (r, _) ← withOptions (mindmap.maxDepth.set · 1) (table ``PastRefused "LEM")
  unless r.givenOutside.any (·.2.1 == toString ``classicalBack_of_mp_of_wlem) do
    throwError "given LEM at depth 1: the refused lemma is not named: {r.givenOutside.map (·.2.1)}"
  -- two given principles, each with its own refused lemma, in the JSON too
  let rows ← withOptions (mindmap.tableGiven.set · "LEM,BI_D")
    (tableOf #[``PastRefused] #[`LeanMindMapTest.Pairs])
  let got : Array String := match (tableJson rows).getObjValD "given_outside_base" with
    | Json.arr xs => xs.map (·.compress)
    | _ => #[]
  for (p, l) in [("LEM", ``pastClosed_of_closed), ("BI_D", ``refusedStep_of_barInduction)] do
    unless got.contains (Json.mkObj [("given", p), ("witness", toString l),
        ("axioms", toJson #["Classical.choice"])]).compress do
      throwError "JSON given {p}: {l} is not named: {got}"
  -- nothing refused: the header says so, and no line names a lemma
  let (r, text) ← table ``LpoHalfFloor "FAN_D"
  unless r.outsideBase.isEmpty && r.givenOutside.isEmpty && holds text none_ && holds text noneGiven &&
      !holds text "NOT used" do
    throwError "LpoHalfFloor: nothing was refused, but the table reads: {text}"
  logInfo m!"PASS table: refused lemmas are named, and none are claimed when there are none"

#eval expectRefusedNamed

-- the reports, for reading
#mindmap_price Named in LeanMindMapTest.Pairs
set_option mindmap.tableGiven "BI_D" in
#mindmap_table Refused PastRefused Named in LeanMindMapTest.Pairs

/-! ## A single principle reached from both hypotheses of a lemma

`P → Q → R` proves the single principle, with the pair's parts in the lemma's order and in the
other. The principles are registered here so that the tests above do not see them. -/

def PartA : Prop := Wrap 20 WLEM
def PartB : Prop := Wrap 21 MP
def Both : Prop := Wrap 22 (WLEM ∧ MP)
mindmap_principle "PartA" PartA
mindmap_principle "PartB" PartB
mindmap_principle "Both" Both
theorem both_of_partA_of_partB (a : PartA) (b : PartB) : Both := wrap ⟨unwrap a, unwrap b⟩

def InOrder : Prop := Wrap 23 (WLEM ∧ MP)
theorem partA_of_inOrder (h : InOrder) : PartA := wrap (unwrap h).1
theorem partB_of_inOrder (h : InOrder) : PartB := wrap (unwrap h).2
theorem inOrder_of_and (h : PartA ∧ PartB) : InOrder := wrap ⟨unwrap h.1, unwrap h.2⟩
theorem inOrder_of_both (h : Both) : InOrder := wrap (unwrap h)

def Swapped : Prop := Wrap 24 (WLEM ∧ MP)
theorem partA_of_swapped (h : Swapped) : PartA := wrap (unwrap h).1
theorem partB_of_swapped (h : Swapped) : PartB := wrap (unwrap h).2
theorem swapped_of_and (h : PartB ∧ PartA) : Swapped := wrap ⟨unwrap h.2, unwrap h.1⟩
theorem swapped_of_both (h : Both) : Swapped := wrap (unwrap h)

/-- `PartL` is `LPO`, so `WLPO` is the spare part of `WLPO ∧ PartL`. The statement is already exact at
`LPO`, so only the table looks for a pair, given `WLPO`. -/
def PartL : Prop := Wrap 25 LPO
mindmap_principle "PartL" PartL
theorem wlpo_of_partL (h : PartL) : WLPO := wlpo_of_lpo (unwrap h)
def SpareGiven : Prop := Wrap 29 LPO
theorem spareGiven_iff : SpareGiven ↔ LPO := ⟨unwrap, wrap⟩
theorem partL_of_spareGiven (h : SpareGiven) : PartL := wrap (unwrap h)
theorem spareGiven_of_wlpo_of_partL (_ : WLPO) (h : PartL) : SpareGiven := wrap (unwrap h)

/-- The same, with the pair read off a conjunction. -/
def SpareConj : Prop := Wrap 34 LPO
theorem spareConj_iff : SpareConj ↔ LPO := ⟨unwrap, wrap⟩
theorem partL_of_spareConj (h : SpareConj) : PartL := wrap (unwrap h)
theorem spareConj_of_and (h : WLPO ∧ PartL) : SpareConj := wrap (unwrap h.2)

/-- A known limit: `WLPO → MP → LPO` needs `WLPO`, a consequence of `PartW`, so the price finds the
pair `PartW ∧ MP` but not that it is `LPO`. The table finds `LPO` given `MP`, but not given `PartW`. -/
def PartW : Prop := Wrap 30 WLPO
mindmap_principle "PartW" PartW
theorem wlpo_of_partW (h : PartW) : WLPO := unwrap h
theorem partW_of_lpo (h : LPO) : PartW := wrap (wlpo_of_lpo h)
def FarSingle : Prop := Wrap 31 (WLPO ∧ MP)
theorem partW_of_farSingle (h : FarSingle) : PartW := wrap (unwrap h).1
theorem mp_of_farSingle (h : FarSingle) : MP := (unwrap h).2
theorem farSingle_of_partW_of_mp (h : PartW) (hm : MP) : FarSingle := wrap ⟨unwrap h, hm⟩

def expectFromLemma : MetaM Unit := do
  for (n, pair) in [(``InOrder, "PartA ∧ PartB"), (``Swapped, "PartB ∧ PartA")] do
    let r ← expectPairs n [pair] ["Both"]
    unless r.floor.any (fun a => a.label == "Both" &&
        holds (chainLabel a.chain) (toString ``both_of_partA_of_partB)) do
      throwError "{n}: Both was not reached by the two-hypothesis lemma"
  discard <| expectPairs ``FarSingle ["PartW ∧ MP"] []
  let table (n : Name) (given : String) : MetaM TableRow := do
    let some r := (← withOptions (mindmap.tableGiven.set · given)
      (tableOf #[n] #[`LeanMindMapTest.Pairs]))[0]? | throwError "{n}: no row"
    return r
  for (n, given) in [(``SpareGiven, "WLPO"), (``SpareConj, "WLPO"), (``SpareConj, "FAN_D")] do
    let r ← table n given
    unless r.exact.contains "LPO" && r.exact.contains "PartL" do throwError "{n}: exact {r.exact}"
    if r.pairs.any (fun (p, w, o) => p == "PartL" || (w ++ o).contains "PartL") then
      throwError "{n} given {given}: a pair with a spare part is listed: {r.pairs}"
  unless (← table ``FarSingle "MP").exact.contains "LPO" do throwError "FarSingle given MP: not LPO"
  if (← table ``FarSingle "PartW").exact.contains "LPO" then
    throwError "FarSingle given PartW: LPO found; the stated limit is out of date"
  logInfo m!"PASS pairs: a single principle from a two-hypothesis lemma, in both orders"

#eval expectFromLemma

/-! ## Definitions with a long unfolding

`Steps 1000` unfolds a thousand times before it is a principle, more than the recursion depth allows.
A lemma with it as a hypothesis or a conclusion must not stop the report. -/

-- `noncomputable`: compiling it would add an unsafe helper, which the guards do not allow
noncomputable def Steps : Nat → Prop
  | 0 => LPO
  | n + 1 => Steps n
theorem lpo_of_steps : ∀ n, Steps n → LPO
  | 0, h => h
  | n + 1, h => lpo_of_steps n h
theorem steps_of_lpo : ∀ n, LPO → Steps n
  | 0, h => h
  | n + 1, h => steps_of_lpo n h
def Long : Prop := Steps 1000

/-- The backward search reaches `Long`, as a hypothesis. -/
def LongBack : Prop := Wrap 35 LPO
theorem wlpo_of_longBack (h : LongBack) : WLPO := wlpo_of_lpo (unwrap h)
theorem mp_of_longBack (h : LongBack) : MP := mp_of_lpo (unwrap h)
attribute [local irreducible] Steps in
theorem longBack_of_long (h : Long) : LongBack := wrap (lpo_of_steps 1000 h)

/-- The search for a single principle behind `WLEM ∧ MP` starts from `Long`, as a conclusion. -/
def LongSide : Prop := Wrap 36 (WLEM ∧ MP)
theorem wlem_of_longSide (h : LongSide) : WLEM := (unwrap h).1
theorem mp_of_longSide (h : LongSide) : MP := (unwrap h).2
theorem longSide_of_wlem_of_mp (hw : WLEM) (hm : MP) : LongSide := wrap ⟨hw, hm⟩
attribute [local irreducible] Steps in
theorem long_of_wlem_of_mp (hw : WLEM) (hm : MP) : Long :=
  steps_of_lpo 1000 (lpo_of_wlpo_of_mp (wlpo_of_wlem hw) hm)

def expectLong : MetaM Unit := do
  for (n, floor, pairs) in [(``LongBack, ["WLPO", "MP"], []), (``LongSide, ["WLEM", "MP"], ["WLEM ∧ MP"])] do
    let r ← expectPairs n pairs []
    let some row := (← withOptions (mindmap.tableGiven.set · "FAN_D")
        (tableOf #[n] #[`LeanMindMapTest.Pairs]))[0]? | throwError "{n}: no row"
    for l in floor do
      unless r.floorLabels.contains l && row.floor.contains l do throwError "{n}: {l} is not in the floor"
    unless row.pairs.size == pairs.length do throwError "{n}: the table's pairs are {row.pairs}"
  logInfo m!"PASS pairs: a definition with a long unfolding does not stop the report"

#eval expectLong

/-! ## A chain that fails, for a pair that another chain proves

The first way back needs `ViaLow` at one universe and `ViaHigh` gives it at another, so it does not
compose. Given `MP`, the table finds the pair through `PairHalf`. -/

def ViaLow : Prop := ∀ (α : Type u) (_ : α) (n : Nat), n = 37 → WLEM ∧ MP
def ViaHigh : Prop := ∀ (α : Type u) (_ : α) (n : Nat), n = 38 → WLEM ∧ MP
def PairHalf : Prop := Wrap 40 WLEM
def TwoWays : Prop := Wrap 39 (WLEM ∧ MP)
theorem wlem_of_twoWays (h : TwoWays) : WLEM := (unwrap h).1
theorem mp_of_twoWays (h : TwoWays) : MP := (unwrap h).2
theorem twoWays_of_viaLow (h : ViaLow.{0}) : TwoWays := wrap (h Nat 0 37 rfl)
theorem viaLow_of_viaHigh (h : ViaHigh.{u}) : ViaLow.{u} := fun α a _ _ => h α a 38 rfl
theorem viaHigh_of_wlem_of_mp (hw : WLEM) (hm : MP) : ViaHigh.{1} := fun _ _ _ _ => ⟨hw, hm⟩
theorem pairHalf_of_wlem (h : WLEM) : PairHalf := wrap h
theorem twoWays_of_pairHalf_of_mp (h : PairHalf) (hm : MP) : TwoWays := wrap ⟨unwrap h, hm⟩

def expectNotBoth : MetaM Unit := do
  let table (given : String) : MetaM TableRow := do
    let some r := (← withOptions (mindmap.tableGiven.set · given)
      (tableOf #[``TwoWays] #[`LeanMindMapTest.Pairs]))[0]? | throwError "TwoWays: no row"
    return r
  let failed (r : TableRow) := r.failures.any fun f => holds f "WLEM" && holds f "MP: "
  let r ← table "FAN_D"
  unless r.pairs.isEmpty && failed r do throwError "TwoWays given FAN_D: {r.render}"
  let r ← table "MP"
  unless r.pairs.size == 1 && !failed r do throwError "TwoWays given MP: {r.render}"
  logInfo m!"PASS table: a listed pair is not also reported as failed"

#eval expectNotBoth

end LeanMindMapTest.Pairs
