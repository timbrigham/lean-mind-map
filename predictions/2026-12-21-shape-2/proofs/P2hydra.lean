import Mathlib.Logic.Hydra
namespace P2
universe u
open Multiset Relation
variable {α : Type u} {r : α → α → Prop}

theorem addCancel : ∀ (u : Multiset α) {s t : Multiset α}, u + s = u + t → s = t := by
  intro u
  induction u using Multiset.induction_on with
  | empty => intro s t h; rwa [Multiset.zero_add, Multiset.zero_add] at h
  | cons a u ih => intro s t h; rw [Multiset.cons_add, Multiset.cons_add] at h
                   exact ih ((Multiset.cons_inj_right a).mp h)

theorem addCancelR {u s t : Multiset α} (h : s + u = t + u) : s = t :=
  addCancel u (by rwa [Multiset.add_comm u s, Multiset.add_comm u t])

theorem fib (r : α → α → Prop) :
    Fibration (Prod.GameAdd (CutExpand r) (CutExpand r)) (CutExpand r) fun s => s.1 + s.2 := by
  rintro ⟨s₁, s₂⟩ s ⟨t, a, hr, he⟩
  dsimp only at he ⊢
  have ha : a ∈ s₁ + (s₂ + t) := by
    rw [← Multiset.add_assoc, ← he]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton.mpr rfl))
  rcases Multiset.mem_add.mp ha with h | h
  · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem h
    refine ⟨(u + t, s₂), Prod.GameAdd.fst ⟨t, a, hr, ?_⟩, ?_⟩
    · rw [Multiset.add_comm (u + t), Multiset.singleton_add, ← Multiset.cons_add]
    · apply addCancelR (u := {a})
      show u + t + s₂ + {a} = s + {a}
      rw [he, Multiset.cons_add, Multiset.cons_add, Multiset.add_comm _ {a}, Multiset.singleton_add,
        Multiset.add_assoc u t s₂, Multiset.add_comm t s₂, ← Multiset.add_assoc]
  · obtain ⟨v, hv⟩ := Multiset.exists_cons_of_mem h
    refine ⟨(s₁, v), Prod.GameAdd.snd ⟨t, a, hr, ?_⟩, ?_⟩
    · rw [hv, Multiset.add_comm, Multiset.singleton_add]
    · apply addCancelR (u := {a})
      show s₁ + v + {a} = s + {a}
      rw [he, Multiset.add_assoc s₁ s₂ t, hv, Multiset.add_assoc, Multiset.add_comm v {a},
        Multiset.singleton_add]

theorem noZero (hirr : ∀ a, ¬ r a a) (s : Multiset α) : ¬ CutExpand r s 0 := by
  rintro ⟨t, a, hr, he⟩
  rw [Multiset.zero_add] at he
  exact hirr a (hr a (he ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton.mpr rfl))))

theorem accOfSingleton (hirr : ∀ a, ¬ r a a) {s : Multiset α}
    (hs : ∀ a ∈ s, Acc (CutExpand r) {a}) : Acc (CutExpand r) s := by
  induction s using Multiset.induction_on with
  | empty => exact Acc.intro 0 fun s h => (noZero hirr s h).elim
  | cons a s ihs =>
    rw [← Multiset.singleton_add]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ihs fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    exact (h1.prod_gameAdd h2).of_fibration _ (fib r)

theorem accCutExpand (hirr : ∀ a, ¬ r a a) {a : α} (hacc : Acc r a) : Acc (CutExpand r) {a} := by
  induction hacc with
  | intro a _ ih =>
    refine Acc.intro _ fun s ⟨t, b, hr, he⟩ => ?_
    have hb : b ∈ ({a} : Multiset α) + t := he ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton.mpr rfl))
    rcases Multiset.mem_add.mp hb with h | h
    · rw [Multiset.mem_singleton] at h; subst h
      have : s = t := addCancelR (u := {b}) (by rw [he, Multiset.add_comm])
      subst this
      exact accOfSingleton hirr fun a' ha' => ih a' (hr a' ha')
    · exact absurd (hr b h) (hirr b)

theorem wf [hr : WellFounded r] : WellFounded (CutExpand r) :=
  have hirr : ∀ a, ¬ r a a := fun a h => (WellFounded.irrefl hr).irrefl a h
  ⟨fun _ => accOfSingleton hirr fun a _ => accCutExpand hirr (hr.apply a)⟩
end P2
universe u1
example : type_of% @Relation.cutExpand_fibration.{u1} := @P2.fib.{u1}
example : type_of% @WellFounded.cutExpand.{u1} := @P2.wf.{u1}
#print axioms P2.fib
#print axioms P2.wf
