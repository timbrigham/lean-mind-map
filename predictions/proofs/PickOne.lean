import LeanMindMap

/-! Prices of the general statements that pick one of several candidates at each point, as used
in `../NEXT.md`. -/

namespace PickOne
open LeanMindMap

/-- Relation form: a total relation has a subrelation with exactly one value at each point. -/
def Rel (A B : Type) : Prop := ∀ R : A → B → Prop, (∀ a, ∃ b, R a b) →
    ∃ S : A → B → Prop, (∀ a b, S a b → R a b) ∧ ∀ a, ∃ b, S a b ∧ ∀ c, S a c → c = b

/-- Function form: a total relation contains a function. -/
def Fn (A B : Type) : Prop := ∀ R : A → B → Prop, (∀ a, ∃ b, R a b) → ∃ f : A → B, ∀ a, R a (f a)

/-- Relational choice over all types in `Type`. -/
def RelZ : Prop := ∀ A B, Rel A B

/-- Take `true` where it is a candidate, and `false` elsewhere. -/
theorem rel_bool_of_lem (em : LEM) (A : Type) : Rel A Bool := by
  intro R h
  refine ⟨fun a b => R a b ∧ (b = true ∨ ¬ R a true), fun _ _ h => h.1, fun a => ?_⟩
  cases em (R a true) with
  | inl ht => exact ⟨true, ⟨ht, Or.inl rfl⟩, fun c hc => hc.2.elim id (fun n => absurd ht n)⟩
  | inr hn =>
    obtain ⟨b, hb⟩ := h a
    cases b with
    | true => exact absurd hb hn
    | false =>
      refine ⟨false, ⟨hb, Or.inr hn⟩, fun c hc => ?_⟩
      cases c with
      | true => exact absurd hc.1 hn
      | false => rfl

/-- Diaconescu's argument, with the inhabited predicates on `Bool` as the domain. -/
theorem lem_of_rel_bool (h : ∀ A, Rel A Bool) : LEM := by
  intro p
  obtain ⟨S, hS, hu⟩ := h {P : Bool → Prop // ∃ b, P b} (fun P b => P.1 b) (fun P => P.2)
  let U : {P : Bool → Prop // ∃ b, P b} := ⟨fun b => b = true ∨ p, true, Or.inl rfl⟩
  let V : {P : Bool → Prop // ∃ b, P b} := ⟨fun b => b = false ∨ p, false, Or.inl rfl⟩
  obtain ⟨x, hx, hx'⟩ := hu U
  obtain ⟨y, hy, _⟩ := hu V
  cases hS U x hx with
  | inr hp => exact Or.inl hp
  | inl ex => cases hS V y hy with
    | inr hp => exact Or.inl hp
    | inl ey =>
      refine Or.inr fun hp => ?_
      have e : V = U := Subtype.ext (funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩)
      have := hx' y (e ▸ hy)
      rw [ex, ey] at this
      exact Bool.noConfusion this

theorem rel_bool_iff : (∀ A, Rel A Bool) ↔ LEM := ⟨lem_of_rel_bool, rel_bool_of_lem⟩

theorem rel_of_fn {A B : Type} (h : Fn A B) : Rel A B := fun R hR =>
  (h R hR).elim fun f hf => ⟨fun a b => b = f a, fun a _ e => e ▸ hf a, fun a => ⟨f a, rfl, fun _ e => e⟩⟩

theorem fn_bool_iff : (∀ A, Fn A Bool) ↔ ChoiceBool := by
  constructor
  · intro h
    exact choiceBool_of_lem_of_uniqueChoiceBool (lem_of_rel_bool fun A => rel_of_fn (h A))
      fun A R hR => h A R fun a => (hR a).elim fun b hb => ⟨b, hb.1⟩
  · rintro ⟨ch, hc⟩ A R hR
    exact ⟨fun a => ch (R a), fun a => hc _ (hR a)⟩

theorem fn_iff : (∀ A B, Fn A B) ↔ RelZ ∧ UniqueChoice := by
  constructor
  · intro h
    exact ⟨fun A B => rel_of_fn (h A B),
      fun A B R hR => h A B R fun a => (hR a).elim fun b hb => ⟨b, hb.1⟩⟩
  · rintro ⟨h, u⟩ A B R hR
    obtain ⟨S, hS, hu⟩ := h A B R hR
    obtain ⟨f, hf⟩ := u A B S hu
    exact ⟨f, fun a => hS _ _ (hf a)⟩

/-- Every equivalence relation has a set with exactly one member of each class. -/
def Reps : Prop := ∀ (A : Type) (r : A → A → Prop), Equivalence r →
    ∃ t : A → Prop, ∀ a, ∃ b, (t b ∧ r a b) ∧ ∀ c, t c ∧ r a c → c = b

theorem reps_iff : Reps ↔ RelZ := by
  constructor
  · intro h A B R hR
    obtain ⟨t, ht⟩ := h {p : A × B // R p.1 p.2} (fun p q => p.1.1 = q.1.1)
      ⟨fun _ => rfl, fun e => e.symm, fun e e' => e.trans e'⟩
    refine ⟨fun a b => ∃ hab : R a b, t ⟨(a, b), hab⟩, fun _ _ e => e.1, fun a => ?_⟩
    obtain ⟨b₀, hb₀⟩ := hR a
    obtain ⟨⟨⟨a', b⟩, hab⟩, ⟨htb, e⟩, hu⟩ := ht ⟨(a, b₀), hb₀⟩
    cases (show a = a' from e)
    refine ⟨b, ⟨hab, htb⟩, fun c hc => ?_⟩
    obtain ⟨hac, htc⟩ := hc
    exact congrArg (fun q => q.1.2) (hu ⟨(a, c), hac⟩ ⟨htc, rfl⟩)
  · intro h A r hr
    obtain ⟨S, hS, hu⟩ := h {P : A → Prop // ∃ b, P b} A (fun P b => P.1 b) (fun P => P.2)
    let cl : A → {P : A → Prop // ∃ b, P b} := fun a => ⟨r a, a, hr.refl a⟩
    have hcl : ∀ {a b}, r a b → cl a = cl b := fun {a b} hab => Subtype.ext (funext fun c =>
      propext ⟨fun hc => hr.trans (hr.symm hab) hc, fun hc => hr.trans hab hc⟩)
    refine ⟨fun b => S (cl b) b, fun a => ?_⟩
    obtain ⟨b, hb, hb'⟩ := hu (cl a)
    have hab : r a b := hS _ _ hb
    have e : ∀ {c}, r a c → S (cl a) c = S (cl c) c := fun {c} hc => congrArg (S · c) (hcl hc)
    exact ⟨b, ⟨(e hab).mp hb, hab⟩, fun c hc => hb' c ((e hc.2).mpr hc.1)⟩

/-- Over the naturals, countable choice gives both forms. -/
theorem nat_of_acc (h : CountableChoice) (B : Type) : Fn Nat B ∧ Rel Nat B := ⟨h B, rel_of_fn (h B)⟩

end PickOne

#print axioms PickOne.rel_bool_iff
#print axioms PickOne.fn_bool_iff
#print axioms PickOne.fn_iff
#print axioms PickOne.reps_iff
#print axioms PickOne.nat_of_acc
