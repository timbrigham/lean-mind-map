import LeanMindMapTest.Pairs

/-!
# Definitions that are slow to unfold

`Slow` needs about `2 ^ 30` steps to unfold, with little recursion. Each step that tries must stop at
its budget. Many steps try, and each spends the whole budget, so with the default budget a report on
these statements takes many minutes. That is why this is a module of its own, priced under a small
budget.
-/

open Lean Meta LeanMindMap LeanMindMapTest.Pairs

namespace LeanMindMapTest.Slow

noncomputable def slowTrue : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, k => match slowTrue n (2 * k) with
    | true => slowTrue n (2 * k + 1)
    | false => false
def pick (b : Bool) : Prop := match b with
  | true => WLEM ∧ MP
  | false => WLEM ∧ MP
theorem pick_iff : ∀ b, pick b ↔ WLEM ∧ MP
  | true => Iff.rfl
  | false => Iff.rfl
def Slow : Prop := pick (slowTrue 30 1)

/-- `Slow` as a hypothesis, as a conclusion, and as the conclusion of a lemma from both parts. -/
def SlowBack : Prop := Wrap 42 (WLEM ∧ MP)
theorem wlem_of_slowBack (h : SlowBack) : WLEM := (unwrap h).1
theorem mp_of_slowBack (h : SlowBack) : MP := (unwrap h).2
def SlowSide : Prop := Wrap 43 (WLEM ∧ MP)
theorem wlem_of_slowSide (h : SlowSide) : WLEM := (unwrap h).1
theorem mp_of_slowSide (h : SlowSide) : MP := (unwrap h).2
theorem slowSide_of_wlem_of_mp (hw : WLEM) (hm : MP) : SlowSide := wrap ⟨hw, hm⟩
attribute [local irreducible] slowTrue in
theorem slowBack_of_slow (h : Slow) : SlowBack := wrap ((pick_iff _).1 h)
attribute [local irreducible] slowTrue in
theorem slow_of_slowSide (h : SlowSide) : Slow := (pick_iff _).2 (unwrap h)
attribute [local irreducible] slowTrue in
theorem slow_of_wlem_of_mp (hw : WLEM) (hm : MP) : Slow := (pick_iff _).2 ⟨hw, hm⟩

def expectSlow : MetaM Unit := withOptions (mindmap.matchHeartbeats.set · 50) do
  -- `SlowBack` gets its pair through `Slow`
  for n in [``SlowBack, ``SlowSide] do
    let r ← priceOf n #[`LeanMindMapTest.Slow]
    unless pairLabels r == ["WLEM ∧ MP"] && r.exact.isEmpty do
      throwError "{n}: pairs {pairLabels r}, exact {r.exact}"
    let some row := (← withOptions (mindmap.tableGiven.set · "FAN_D")
        (tableOf #[n] #[`LeanMindMapTest.Slow]))[0]? | throwError "{n}: no row"
    unless row.floor.contains "WLEM" && row.floor.contains "MP" && row.pairs.size == 1 do
      throwError "{n}: {row.render}"
  logInfo m!"PASS pairs: under a small budget, a definition that is slow to unfold does not hang the report"

#eval expectSlow

end LeanMindMapTest.Slow
