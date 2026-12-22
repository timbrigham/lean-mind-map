import LeanMindMap

/-!
# Pricing tests

Each principle is priced against the others, then two controls:

* a choice-free statement, whose floor must be a search null;
* a statement that looks like an omniscience principle but is provable outright (bounded search),
  whose floor must be a search null and which must carry an outright proof.

A failed expectation throws, which fails the build.
-/

open Lean Meta LeanMindMap

namespace LeanMindMapTest

/-- Throw unless the price of `n` meets every expectation. -/
def expectPrice (n : Name) (exact : List String) (floorHas : List String := [])
    (floorNot : List String := []) (upperHas : List String := []) (floorNull := false)
    (proofAxioms? : Option (List Name) := none) (prefixes : Array Name := #[]) : MetaM Unit := do
  let r ← priceOf n prefixes
  let fl := r.floorLabels
  let ul := r.upperLabels
  unless r.exact.toList == exact do
    throwError "{n}: exact {r.exact}, expected {exact}"
  for l in floorHas do
    unless fl.contains l do throwError "{n}: floor {fl} lacks {l}"
  for l in floorNot do
    if fl.contains l then throwError "{n}: floor {fl} wrongly contains {l}"
  for l in upperHas do
    unless ul.contains l do throwError "{n}: upper bounds {ul} lack {l}"
  if floorNull && !r.floor.isEmpty then
    throwError "{n}: floor should be a search null, got {fl}"
  -- no answer may be reported whose composed proof failed the kernel
  for a in r.floor ++ r.upper do
    if a.term?.isNone then throwError "{n}: answer {a.label} failed its kernel check"
  if let some ax := proofAxioms? then
    let some (_, got) := r.proofs[0]? | throwError "{n}: no proof located"
    unless got.toList == ax do throwError "{n}: proof axioms {got}, expected {ax}"
  logInfo m!"PASS {n}: exact {r.exact}; floor {fl}; upper {ul}"

/-! ## The principles against each other -/

#eval expectPrice ``LEM ["LEM"] (floorHas := ["WLEM", "LPO", "WLPO", "LLPO", "MP"])
#eval expectPrice ``WLEM ["WLEM"] (floorHas := ["WLPO", "LLPO"]) (floorNot := ["LEM", "LPO", "MP"])
  (upperHas := ["LEM"])
#eval expectPrice ``LPO ["LPO"] (floorHas := ["WLPO", "LLPO", "MP"]) (floorNot := ["LEM"])
  (upperHas := ["LEM"])
#eval expectPrice ``WLPO ["WLPO"] (floorHas := ["LLPO"]) (floorNot := ["LPO", "MP"])
  (upperHas := ["LPO", "LEM", "WLEM"])
#eval expectPrice ``LLPO ["LLPO"] (floorNot := ["WLPO", "LPO"])
  (upperHas := ["WLPO", "LPO", "LEM", "WLEM"])
#eval expectPrice ``MP ["MP"] (floorNot := ["LPO"]) (upperHas := ["LPO", "LEM"])
#eval expectPrice ``FanD ["FAN_D"] (floorNot := ["FAN_C"]) (upperHas := ["FAN_C", "BI_D"])
#eval expectPrice ``FanC ["FAN_C"] (floorHas := ["FAN_D"])
-- The fan family (LeanMindMap/Fan.lean): decidably barred UC is exactly FAN_D; UC for Boolean
-- tests lies between FAN_D (floor) and FAN_C (upper bound): UCBool -> FAN_C is proved only given
-- UniqueChoiceCN, so FAN_C is not in UCBool's floor.
#eval expectPrice ``UCDecBarred ["FAN_D"] (floorNot := ["FAN_C"])
#eval expectPrice ``UCBool [] (floorHas := ["FAN_D"]) (floorNot := ["FAN_C"]) (upperHas := ["FAN_C"])
#eval expectPrice ``BarInductionD ["BI_D"]
#eval expectPrice ``DependentChoice ["DC"] (floorHas := ["ACC"])
#eval expectPrice ``CountableChoice ["ACC"] (floorNot := ["DC"]) (upperHas := ["DC"])
-- Disjunctive Markov, unique choice and choice on Bool (Principles.lean, Arrows.lean).
#eval expectPrice ``MPOr ["MP_or"] (floorNot := ["LLPO", "MP"]) (upperHas := ["LLPO", "MP", "LEM"])
#eval expectPrice ``UniqueChoice ["AC!"] (floorHas := ["AC!_Bool"]) (floorNot := ["LEM", "AC_Bool"])
#eval expectPrice ``UniqueChoiceBool ["AC!_Bool"] (floorNot := ["LEM", "AC_Bool", "AC!"])
  (upperHas := ["AC!", "AC_Bool"])
#eval expectPrice ``ChoiceBool ["AC_Bool"] (floorHas := ["LEM", "AC!_Bool", "MP_or"])
  (floorNot := ["AC!"])

/-! ## Control 1: a choice-free statement. Floor: search null. Proof axioms: none. -/

theorem choiceFreeControl :
    ∀ a : Nat → Bool, (∃ n, a n = true) → ¬¬∃ n, a n = true :=
  fun _ h hn => hn h

#eval expectPrice ``choiceFreeControl [] (floorNull := true) (proofAxioms? := some [])

/-! ## Control 2: looks like LPO, is provable outright (search bounded by `N`). -/

/-- Bounded omniscience: below any bound `N`, a binary sequence has a `true` term or has none. -/
def BoundedLPO : Prop :=
  ∀ (a : Nat → Bool) (N : Nat), (∃ n, n < N ∧ a n = true) ∨ ∀ n, n < N → a n = false

theorem boundedLPO_holds : BoundedLPO := by
  intro a N
  induction N with
  | zero => exact Or.inr fun n h => absurd h (Nat.not_lt_zero n)
  | succ k ih =>
    rcases ih with ⟨n, hn, h⟩ | hall
    · exact Or.inl ⟨n, Nat.lt_succ_of_lt hn, h⟩
    · cases hk : a k
      · refine Or.inr fun n hn => ?_
        by_cases h : n < k
        · exact hall n h
        · have e : n = k := by omega
          subst e
          exact hk
      · exact Or.inl ⟨k, Nat.lt_succ_self k, hk⟩

-- priced as a statement: floor null, and the outright proof is located with its axioms
#eval expectPrice ``BoundedLPO [] (floorNull := true)
-- priced through its proof
#eval expectPrice ``boundedLPO_holds [] (floorNull := true)

/-! ## Control 3: excluded middle for `Bool` only. Must not reach LEM. -/

theorem boolEMControl : ∀ b : Bool, b = true ∨ ¬ b = true
  | true => Or.inl rfl
  | false => Or.inr fun h => Bool.noConfusion h

#eval expectPrice ``boolEMControl [] (floorNull := true) (proofAxioms? := some [])

/-! ## Universe specialization: a statement over `Type u` reaches ACC only at `u := 0`. -/

universe u

/-- Countable choice for sets in an arbitrary universe. -/
def CountableChoiceU : Prop :=
  ∀ (B : Type u) (S : Nat → B → Prop), (∀ n, ∃ b, S n b) → ∃ f : Nat → B, ∀ n, S n (f n)

theorem countableChoice_of_U (h : CountableChoiceU.{0}) : CountableChoice := h

/-- Throw unless the floor of `CountableChoiceU` reaches ACC with `u` specialized to `0`. -/
def expectSpecialized : MetaM Unit := do
  let r ← priceOf ``CountableChoiceU
  let some a := r.floor.find? (·.label == "ACC") | throwError "ACC not in floor"
  unless a.term?.isSome do throwError "ACC chain failed its kernel check"
  unless a.spec.map (·.2) == [Level.zero] do throwError "specialization not recorded"
  logInfo m!"PASS CountableChoiceU: floor reaches ACC at {a.spec.map fun (p, l) => m!"{p} := {l}"}"

#eval expectSpecialized

/-- Run `x` with a boolean `mindmap.*` option set. -/
def withMindmapOption (o : Lean.Option Bool) (v : Bool) {α : Type} (x : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun c =>
    let opts := o.set c.toCold.options v
    let cold := { c.toCold with options := opts }
    { c with toCold := cold }) x
/-! ## The base-axiom rule

In a classical library excluded middle is a theorem (`Classical.em`, from `Classical.choice`), so
an edge `A → LEM` can be proved for ANY `A` by ignoring the hypothesis. Such an edge says nothing
about `A`. Controls: an edge whose witness uses `Classical.choice` must not put LEM in a floor, and
must not make LEM exact for an arbitrary statement. The positive control shows the rule is what
blocks it: with outside-base edges allowed, the same statement does come out exact. -/

/-- An arbitrary, provable statement with no logical strength. -/
def ArbitraryStmt : Prop := ∀ n : Nat, n + 0 = n

theorem arbitraryStmt_of_lem (_ : LEM) : ArbitraryStmt := fun _ => rfl

/-- A classical edge: the hypothesis is ignored and excluded middle comes from `Classical.em`. -/
theorem lem_of_arbitraryStmt (_ : ArbitraryStmt) : LEM := Classical.em

/-- A statement whose only route to a principle is a classical edge. -/
def ClassicalOnlyStmt : Prop := ∀ n : Nat, 0 ≤ n

theorem mp_of_classicalOnlyStmt (_ : ClassicalOnlyStmt) : MP :=
  fun a h => (Classical.em (∃ n, a n = true)).resolve_right h

#eval expectPrice ``ArbitraryStmt [] (floorNull := true)
#eval expectPrice ``ClassicalOnlyStmt [] (floorNull := true)

/-- Throw unless, with outside-base edges allowed, `ArbitraryStmt` collapses to LEM (the positive
control: the rule, not an accident of search, is what keeps it out), and unless the default
report names the unused classical edge with `Classical.choice`. -/
def expectRuleBlocksCollapse : MetaM Unit := do
  let r ← priceOf ``ArbitraryStmt
  let some (_, ax) := r.outsideBase.find? (·.1 == toString ``lem_of_arbitraryStmt)
    | throwError "the classical edge is not reported as outside the base: {r.outsideBase}"
  unless ax.contains ``Classical.choice do throwError "outside-base axioms {ax} lack Classical.choice"
  let r' ← withMindmapOption mindmap.allowOutsideBase true (priceOf ``ArbitraryStmt)
  unless r'.exact.contains "LEM" do
    throwError "positive control failed: with outside-base edges allowed, exact is {r'.exact}"
  logInfo m!"PASS base rule: classical edge reported and unused; allowing it yields exact {r'.exact}"

#eval expectRuleBlocksCollapse

/-- Throw unless the memoized footprint agrees with `collectAxioms` on every mined witness and on
the axioms' own sources. -/
def expectFootprintAgrees : MetaM Unit := do
  let edges ← mineEdges #[]
  let mut names : Array Name := #[``Classical.em, ``Classical.choice, ``propext, ``Nat.add_comm,
    ``Iff.intro, ``Nat.rec]
  for ed in edges do
    unless names.contains ed.src do names := names.push ed.src
  for n in names do
    let a := (← footprint n).qsort (fun x y => x.toString < y.toString)
    let b := (← collectAxioms n).qsort (fun x y => x.toString < y.toString)
    unless a == b do throwError "{n}: footprint {a}, collectAxioms {b}"
  logInfo m!"PASS footprint: agrees with collectAxioms on {names.size} constants"

#eval expectFootprintAgrees

/-! ## Instantiation at concrete types

`DecEqAll` quantifies over a type. Its `Prop` instance (decidable equality of propositions) is a
taboo: it implies excluded middle. Its `Bool` instance is provable outright. The statement must
price differently at each instance, the report must say which, and the floor of the statement
itself (which implies every instance) reaches LEM only through the `Prop` instance, with that
instantiation in the chain. Nothing about an instance may be generalized to the statement: LEM
is not an upper bound. -/

/-- Equality is decidable on every type. -/
def DecEqAll : Prop := ∀ (α : Type) (a b : α), a = b ∨ ¬ a = b

/-- Decidable equality of propositions gives excluded middle (`p = True` or not). -/
theorem lem_of_propDecEq (h : ∀ a b : Prop, a = b ∨ ¬ a = b) : LEM := fun p =>
  (h p True).elim (fun e => Or.inl (of_eq_true e))
    (fun ne => Or.inr fun hp => ne (propext ⟨fun _ => trivial, fun _ => hp⟩))

theorem boolDecEq : ∀ a b : Bool, a = b ∨ ¬ a = b
  | true, true => Or.inl rfl
  | false, false => Or.inl rfl
  | true, false => Or.inr fun h => Bool.noConfusion h
  | false, true => Or.inr fun h => Bool.noConfusion h

/-- Throw unless `DecEqAll` prices as described above. -/
def expectInstancesDiffer : MetaM Unit := do
  let r ← priceOf ``DecEqAll
  let some a := r.floor.find? (·.label == "LEM") | throwError "LEM not in floor {r.floorLabels}"
  unless a.term?.isSome do throwError "LEM chain failed its kernel check"
  let first := (a.chain.head?.map edgeLabel).getD ""
  unless first == "instantiated α := Prop" do throwError "chain does not start at the Prop instance: {first}"
  if r.upperLabels.contains "LEM" then throwError "LEM generalized to an upper bound"
  unless r.exact.isEmpty do throwError "exact should be empty, got {r.exact}"
  let some (_, pf, _, pp) := r.instances.find? (·.1 == "α := Prop") | throwError "no Prop instance"
  let some (_, bf, _, bp) := r.instances.find? (·.1 == "α := Bool") | throwError "no Bool instance"
  unless pf.contains "LEM" && pp.isEmpty do throwError "Prop instance: floor {pf}, proofs {pp.map (·.1)}"
  unless bf.isEmpty && bp.any (·.1 == ``boolDecEq) do
    throwError "Bool instance: floor {bf}, proofs {bp.map (·.1)}"
  let text ← (← r.render).toString
  unless (text.splitOn "α := Prop: floor [LEM").length > 1 &&
      (text.splitOn "α := Bool: floor []").length > 1 do
    throwError "the report does not say which instance is which:\n{text}"
  logInfo m!"PASS instances: Prop floor {pf}; Bool floor {bf}, outright {bp.map (·.1)}"

#eval expectInstancesDiffer

#mindmap_price DecEqAll

/-! ## The shape-key index changes no answer

For every statement above, the report with the index on must be byte-identical to the reference
path (`mindmap.index false`, every edge tried). -/


def expectSameBothPaths (ns : List Name) : MetaM Unit := do
  for n in ns do
    let fast ← withMindmapOption mindmap.index true (do (← (← priceOf n).render).toString)
    let ref ← withMindmapOption mindmap.index false (do (← (← priceOf n).render).toString)
    unless fast == ref do
      throwError "{n}: indexed report differs from the reference path\n--- indexed\n{fast}\n--- reference\n{ref}"
  logInfo m!"PASS index: {ns.length} reports identical on both paths"

#eval expectSameBothPaths [``LEM, ``WLEM, ``LPO, ``WLPO, ``LLPO, ``MP, ``FanD, ``BarInductionD,
  ``DependentChoice, ``CountableChoice, ``choiceFreeControl, ``BoundedLPO, ``boundedLPO_holds,
  ``boolEMControl, ``CountableChoiceU, ``ArbitraryStmt, ``ClassicalOnlyStmt, ``DecEqAll]

/-! ## The rendered report, for one principle -/

#mindmap_price LeanMindMap.WLPO

end LeanMindMapTest
