import LeanMindMap.PriceAt

/-!
# Tests: pricing at one carrier

Fixtures (core only): `Tri` is decided equality with the disjuncts swapped; `LPOish` is per-type
omniscience with the disjuncts swapped; `SubsingAt` is an operator registered here with no witness.

* `triAll`: exact `DecEq` locally; lifted through `BoolQ q` to LEM; exact LEM globally.
* `triNE`: the same with a hypothesis `[Nonempty α]`, which `BoolQ q` satisfies: the lift must
  discharge it, and still reach LEM.
* `lpoNE` (negative control, a witness that fails a hypothesis): exact `LPO_at` locally, but the
  witness `PLift q` is not shown to be `Nonempty`, so no lift and no global floor.
* `subsingAll` (negative control, no witness): exact `Subsing` locally, "no witness carrier
  registered, no lift", no global floor.
-/

open Lean Meta LeanMindMap

namespace LeanMindMapTest.PriceAt

def Tri (α : Type) : Prop := ∀ x y : α, ¬ x = y ∨ x = y
theorem tri_iff (α : Type) : Tri α ↔ DecEqAt α :=
  ⟨fun h x y => (h x y).symm, fun h x y => (h x y).symm⟩
def triAll : Prop := ∀ α : Type, Tri α
def triNE : Prop := ∀ (α : Type) [Nonempty α], Tri α

def LPOish (α : Type) : Prop := ∀ P : α → Bool, (∀ x, P x = false) ∨ ∃ x, P x = true
theorem lpoish_iff (α : Type) : LPOish α ↔ LPOAt α :=
  ⟨fun h P => (h P).symm, fun h P => (h P).symm⟩
def lpoNE : Prop := ∀ (α : Type) [Nonempty α], LPOish α

def SubsingAt (α : Type) : Prop := ∀ x y : α, x = y
mindmap_operator "Subsing" SubsingAt
def Subsing' (α : Type) : Prop := ∀ y x : α, x = y
theorem subsing'_iff (α : Type) : Subsing' α ↔ SubsingAt α :=
  ⟨fun h x y => h y x, fun h y x => h x y⟩
def subsingAll : Prop := ∀ α : Type, Subsing' α

/-- The statement is the operator: an identity, never printed as an exact price. -/
def subsingSelf : Prop := ∀ α : Type, SubsingAt α

def resultOf (n : Name) : MetaM AtResult := do
  let (S, Sps, nHyps) ← statementAt n
  priceAt S Sps #[`LeanMindMapTest.PriceAt] nHyps

def okLabels (as : Array LiftAnswer) : List String :=
  ((as.filter (·.term?.isSome)).map (·.label)).toList.eraseDups

def expectCarrier : MetaM Unit := do
  let r ← resultOf ``triAll
  unless r.localExact.contains "DecEq" do throwError "triAll: local exact {r.localExact}"
  unless (okLabels r.globalFloor).contains "LEM" do throwError "triAll: global floor {okLabels r.globalFloor}"
  unless r.globalExact.contains "LEM" do throwError "triAll: global exact {r.globalExact}"
  let r ← resultOf ``triNE
  unless r.hyps.size == 1 do throwError "triNE: hypotheses {r.hyps}"
  unless r.globalExact.contains "LEM" do throwError "triNE: global exact {r.globalExact}; {r.noLift}"
  let r ← resultOf ``lpoNE
  unless r.localExact.contains "LPO_at" do throwError "lpoNE: local exact {r.localExact}"
  unless (okLabels r.globalFloor).isEmpty do throwError "lpoNE: lifted anyway {okLabels r.globalFloor}"
  unless r.noLift.any (fun s => (s.splitOn "is not shown to satisfy").length > 1) do
    throwError "lpoNE: no 'not shown to satisfy' line: {r.noLift}"
  unless (okLabels r.globalUpper).contains "LEM" do throwError "lpoNE: global upper {okLabels r.globalUpper}"
  let r ← resultOf ``subsingAll
  unless r.localExact.contains "Subsing" do throwError "subsingAll: local exact {r.localExact}"
  unless r.noLift.contains "Subsing: no witness carrier registered, no lift" do
    throwError "subsingAll: {r.noLift}"
  unless r.globalExact.isEmpty do throwError "subsingAll: global exact {r.globalExact}"
  let r ← resultOf ``subsingSelf
  unless r.localSelf.contains "Subsing" && !r.localExact.contains "Subsing" do
    throwError "subsingSelf: self {r.localSelf}, exact {r.localExact}"
  let r ← resultOf ``triAll
  if r.localSelf.contains "DecEq" then throwError "triAll: DecEq wrongly read as an identity"
  logInfo m!"PASS carrier: an identity is labelled, not priced; exact locally and lifted; a hypothesis discharged at the witness; \
    a witness that fails a hypothesis gives no lift; no witness, no lift"

#eval expectCarrier

#mindmap_price_at lpoNE in LeanMindMapTest.PriceAt

end LeanMindMapTest.PriceAt
