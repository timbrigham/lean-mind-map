import Mathlib.Data.Set.Function
namespace P2
open Set
variable {α β γ δ : Type*}

theorem s1 {s : Set α} {f : α → α} (h : EqOn f id s) : f '' s = s :=
  Set.ext fun x => ⟨fun ⟨a, ha, e⟩ => e ▸ (h ha).symm ▸ ha, fun hx => ⟨x, hx, h hx⟩⟩

theorem s2 {s : Set α} {t : Set β} {f : α → β} {p₁ : α → γ} {p₂ : β → δ} {g : γ → δ}
    (hf : ∀ a, p₂ (f a) = g (p₁ a)) (h : BijOn f s t) (hg : InjOn g (p₁ '' s)) :
    BijOn g (p₁ '' s) (p₂ '' t) :=
  ⟨fun _ ⟨a, ha, e⟩ => e ▸ ⟨f a, h.1 ha, hf a⟩, hg,
   fun _ ⟨b, hb, e⟩ => match h.2.2 hb with
    | ⟨a, ha, eb⟩ => ⟨p₁ a, ⟨a, ha, rfl⟩, e ▸ eb ▸ (hf a).symm⟩⟩

theorem s4 {s : Set α} {t : Set β} {f₁ f₂ : α → β} (h : BijOn f₁ s t) (e : EqOn f₁ f₂ s) :
    BijOn f₂ s t :=
  ⟨fun _ hx => e hx ▸ h.1 hx,
   fun _ ha _ hb hab => h.2.1 ha hb ((e ha).trans (hab.trans (e hb).symm)),
   fun _ hy => match h.2.2 hy with | ⟨a, ha, ea⟩ => ⟨a, ha, (e ha).symm.trans ea⟩⟩

theorem s5 {s : Set α} {f : α → β} [Subsingleton β] [Nonempty β] :
    SurjOn f s univ ↔ s.Nonempty :=
  ⟨fun h => match (inferInstance : Nonempty β) with
    | ⟨b⟩ => match h (mem_univ b) with | ⟨a, ha, _⟩ => ⟨a, ha⟩,
   fun ⟨a, ha⟩ b _ => ⟨a, ha, Subsingleton.elim _ _⟩⟩

theorem s6 {f : α → β} {B : Set (Set β)} (hB : B ⊆ 𝒫 range f) : InjOn (preimage f) B :=
  fun U hU V hV e => by
    have k : ∀ {U V : Set β}, U ∈ B → f ⁻¹' U = f ⁻¹' V → U ⊆ V := fun {U V} hU e x hx =>
      match hB hU hx with
      | ⟨a, ha⟩ => by
        subst ha
        exact (show a ∈ f ⁻¹' V from e ▸ hx)
    exact Set.Subset.antisymm (k hU e) (k hV e.symm)

end P2
#print axioms P2.s1
#print axioms P2.s2
#print axioms P2.s4
#print axioms P2.s5
#print axioms P2.s6
-- statement match: each proof checks against Mathlib's own type
universe u1 u2 u3 u4
example : type_of% @Set.EqOn.image_eq_self.{u1} := @P2.s1.{u1}
example : type_of% @Set.bijOn_image_image.{u1,u2,u3,u4} := @P2.s2.{u1,u2,u3,u4}
example : type_of% @Set.BijOn.congr.{u1,u2} := @P2.s4.{u1,u2}
example : type_of% @Set.surjOn_univ_of_subsingleton_nonempty.{u1,u2} := @P2.s5.{u1,u2}
example : type_of% @Set.injOn_preimage.{u1,u2} := @P2.s6.{u1,u2}
