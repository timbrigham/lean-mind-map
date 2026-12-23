import Mathlib.Logic.Hydra
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Order
namespace P2
universe u1 u2

/-! Hydra: the basic cut-expand steps. -/
section
variable {α : Type u1} {r : α → α → Prop}
theorem h8 {x' x : α} (h : r x' x) : Relation.CutExpand r {x'} {x} :=
  ⟨{x'}, x, fun _ hy => (Multiset.mem_singleton.mp hy) ▸ h, Multiset.add_comm _ _⟩
theorem h9 {a' a : α} (h : r a' a) (s : Multiset α) : Relation.CutExpand r ({a'} + s) ({a} + s) :=
  ⟨{a'}, a, fun _ hy => (Multiset.mem_singleton.mp hy) ▸ h, by
    rw [Multiset.add_assoc, Multiset.add_comm s {a}, ← Multiset.add_assoc, Multiset.add_comm {a'} {a},
      Multiset.add_assoc, Multiset.add_assoc, Multiset.add_comm s {a'}]⟩
theorem h12 {a' a : α} (s : Multiset α) (h : r a' a) : Relation.CutExpand r (s + {a'}) (s + {a}) :=
  ⟨{a'}, a, fun _ hy => (Multiset.mem_singleton.mp hy) ▸ h, by
    rw [Multiset.add_assoc, Multiset.add_assoc, Multiset.add_comm {a'} {a}]⟩
theorem h7 {a' a b : α} (h : r a' a) : Relation.CutExpand r {a', b} {a, b} := by
  have e : ∀ x : α, ({x, b} : Multiset α) = {x} + {b} := fun x => by
    rw [Multiset.insert_eq_cons, Multiset.singleton_add]
  rw [e, e, Multiset.add_comm {a'} {b}, Multiset.add_comm {a} {b}]
  exact h12 _ h
end

/-! Finite families: a bound by induction over `Fin n`. -/
theorem L1 {β : Sort u2} (R : β → β → Prop) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (dir : ∀ a b, ∃ c, R a c ∧ R b c) : ∀ (n : Nat) (g : Fin n → β) (x : β), ∃ c, R x c ∧ ∀ i, R (g i) c
  | 0, _, x => match dir x x with | ⟨c, h, _⟩ => ⟨c, h, fun i => i.elim0⟩
  | n + 1, g, x => match L1 R trans dir n (fun i => g i.succ) x with
    | ⟨c, hx, hc⟩ => match dir c (g 0) with
      | ⟨d, hcd, h0⟩ => ⟨d, trans hx hcd, fun i => Fin.cases h0 (fun j => trans (hc j) hcd) i⟩

theorem L2 {ι : Sort u1} [Finite ι] {β : Sort u2} (R : β → β → Prop)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (dir : ∀ a b, ∃ c, R a c ∧ R b c)
    (g : ι → β) (x : β) : ∃ c, R x c ∧ ∀ i, R (g i) c :=
  match Finite.exists_equiv_fin ι with
  | ⟨n, ⟨e⟩⟩ => match L1 R trans dir n (fun j => g (e.symm j)) x with
    | ⟨c, hx, hc⟩ => ⟨c, hx, fun i => (e.symm_apply_apply i) ▸ hc (e i)⟩

section
variable {α : Type u1} {β : Type u2}
theorem f14 [Finite α] [Nonempty α] [LinearOrder β] (f : α → β) : ∃ x₀, ∀ x, f x ≤ f x₀ :=
  match (inferInstance : Nonempty α) with
  | ⟨a⟩ => match L2 (fun i j => f i ≤ f j) le_trans
      (fun i j => (le_total (f i) (f j)).elim (fun h => ⟨j, h, le_rfl⟩) (fun h => ⟨i, le_rfl, h⟩)) id a with
    | ⟨c, _, hc⟩ => ⟨c, hc⟩
theorem f13 [Finite α] [Nonempty α] [LinearOrder β] (f : α → β) : ∃ x₀, ∀ x, f x₀ ≤ f x :=
  match (inferInstance : Nonempty α) with
  | ⟨a⟩ => match L2 (fun i j => f j ≤ f i) (fun h1 h2 => le_trans h2 h1)
      (fun i j => (le_total (f i) (f j)).elim (fun h => ⟨i, le_rfl, h⟩) (fun h => ⟨j, h, le_rfl⟩)) id a with
    | ⟨c, _, hc⟩ => ⟨c, hc⟩
end

theorem f15 {ι : Sort u1} {α : Type u2} [CompleteLattice α] {a : α} {f : ι → α} [Nonempty ι] [Finite ι]
    (hd : Directed (· ≤ ·) f) : a ≤ ⨆ i, f i ↔ ∃ i, a ≤ f i :=
  ⟨fun h => match (inferInstance : Nonempty ι) with
    | ⟨i0⟩ => match L2 (fun i j => f i ≤ f j) le_trans hd id i0 with
      | ⟨k, _, hk⟩ => ⟨k, le_trans h (iSup_le hk)⟩,
   fun ⟨i, h⟩ => le_trans h (le_iSup f i)⟩

theorem f16 {α : Type u1} {ι : Type u2} [ConditionallyCompleteLinearOrder α] [Finite ι] [Nonempty ι]
    {a : α} {f : ι → α} : ⨆ i, f i < a ↔ ∀ x, f x < a :=
  match (inferInstance : Nonempty ι) with
  | ⟨i0⟩ => match L2 (fun i j => f i ≤ f j) le_trans
      (fun i j => (ConditionallyCompleteLinearOrder.le_total (f i) (f j)).elim (fun h => ⟨j, h, le_rfl⟩) (fun h => ⟨i, le_rfl, h⟩)) id i0 with
    | ⟨k, _, hk⟩ =>
      have hb : BddAbove (Set.range f) := ⟨f k, fun _ ⟨i, e⟩ => e ▸ hk i⟩
      ⟨fun h x => lt_of_le_of_lt (le_ciSup hb x) h,
       fun h => lt_of_le_of_lt (ciSup_le hk) (h k)⟩

theorem f17 {ι : Sort u1} {α : Type u2} [Finite ι] [Nonempty α] [Preorder α] [IsDirectedOrder α]
    (f : ι → α) : BddAbove (Set.range f) :=
  match (inferInstance : Nonempty α) with
  | ⟨x⟩ => match L2 (· ≤ ·) le_trans (fun a b => directed_of (· ≤ ·) a b) f x with
    | ⟨c, _, hc⟩ => ⟨c, fun _ ⟨i, e⟩ => e ▸ hc i⟩

theorem f18 {α : Type u1} {ι : Type u2} [Finite ι] [ConditionallyCompleteLattice α] (f : ι → α) (i : ι) :
    ⨅ j, f j ≤ f i :=
  match L2 (fun a b : α => b ≤ a) (fun h1 h2 => le_trans h2 h1)
      (fun a b => ⟨a ⊓ b, inf_le_left, inf_le_right⟩) f (f i) with
  | ⟨c, _, hc⟩ => ciInf_le ⟨c, fun _ ⟨j, e⟩ => e ▸ hc j⟩ i

end P2
universe u1 u2 u3
example : type_of% @Relation.cutExpand_pair_left.{u1} := @P2.h7.{u1}
example : type_of% @Relation.cutExpand_singleton_singleton.{u1} := @P2.h8.{u1}
example : type_of% @Relation.cutExpand_single_add.{u1} := @P2.h9.{u1}
example : type_of% @Relation.cutExpand_add_single.{u1} := @P2.h12.{u1}
example : type_of% @Finite.exists_min.{u1,u2} := @P2.f13.{u1,u2}
example : type_of% @Finite.exists_max.{u1,u2} := @P2.f14.{u1,u2}
example : type_of% @le_iSup_iff_of_directed.{u1,u2} := @P2.f15.{u1,u2}
example : type_of% @Finite.ciSup_lt_iff.{u1,u2} := @P2.f16.{u1,u2}
example : type_of% @Finite.bddAbove_range.{u1,u2} := @P2.f17.{u1,u2}
example : type_of% @Finite.ciInf_le.{u1,u2} := @P2.f18.{u1,u2}
#print axioms P2.h7
#print axioms P2.h8
#print axioms P2.h9
#print axioms P2.h12
#print axioms P2.f13
#print axioms P2.f14
#print axioms P2.f15
#print axioms P2.f16
#print axioms P2.f17
#print axioms P2.f18
