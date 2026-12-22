import LeanMindMap.Principles

/-!
# Operators at one carrier

An **operator** is a proposition about one type, its carrier: decided equality on `α`, or the
limited principle of omniscience for predicates on `α`. `#mindmap_price_at` (`LeanMindMap/PriceAt.lean`)
prices a statement at a fixed but arbitrary carrier against the operators, then lifts the local price
to a global one through **witness carriers**: types built from a proposition `q`, with a proved
**calibration** `Op (C q) → Φ q` (or an iff). This file holds the core operators, two witness
carriers and their calibrations, and the arrows the lifts use. It needs no Mathlib.

Per-type omniscience follows agda/cubical (`Cubical/Axiom/Omniscience.agda` at `374ed762`, read
2026-12-21): `LPO A = ∀ (P : A → 𝟚) → (∀ x → ¬ ⟨ P x ⟩) ⊎ ∥ Σ[ x ∈ A ] ⟨ P x ⟩ ∥₁` and
`WLPO A = ∀ (P : A → 𝟚) → Dec (∀ x → ¬ ⟨ P x ⟩)`, stated here as propositions, with the disjuncts
in the order of `LPO` and `WLPO` in `LeanMindMap/Principles.lean`; at `A = ℕ` they are those
principles. The decided-equality operators are the per-point notions of equality; the witness
carrier `BoolQ q`, a quotient of `Bool` built from `q`, is the shape of `AP P` in
johnny-shaman/Sign (`formal/lean/SignMath/Sorting.lean` at `3abcd345`, `decidesPoint_AP_iff`, read
2026-12-21), where it turns decided equality with a base point into `P ∨ ¬ P`.
-/

namespace LeanMindMap

/-- **Decided equality** at `α`. -/
def DecEqAt (α : Type) : Prop := ∀ x y : α, x = y ∨ ¬ x = y

/-- **Weakly decided equality** at `α`: inequality is decided. Over every type it is WLEM. -/
def WDecEqAt (α : Type) : Prop := ∀ x y : α, ¬ x = y ∨ ¬¬ x = y

/-- **`¬¬`-stable equality** at `α`. -/
def StableEqAt (α : Type) : Prop := ∀ x y : α, ¬¬ x = y → x = y

/-- **Omniscience of `α`** (per-type LPO): a `Bool`-valued predicate on `α` holds somewhere or fails
everywhere. At `Nat` this is `LPO`. -/
def LPOAt (α : Type) : Prop := ∀ P : α → Bool, (∃ x, P x = true) ∨ ∀ x, P x = false

/-- **Weak omniscience of `α`** (per-type WLPO). At `Nat` this is `WLPO`. -/
def WLPOAt (α : Type) : Prop := ∀ P : α → Bool, (∀ x, P x = false) ∨ ¬ ∀ x, P x = false

/-! ## Arrows at every carrier -/

theorem wdecEqAt_of_decEqAt (α : Type) (h : DecEqAt α) : WDecEqAt α := fun x y =>
  (h x y).elim (fun e => Or.inr fun ne => ne e) Or.inl

theorem stableEqAt_of_decEqAt (α : Type) (h : DecEqAt α) : StableEqAt α := fun x y nn =>
  (h x y).elim id fun ne => absurd ne nn

theorem wlpoAt_of_lpoAt (α : Type) (h : LPOAt α) : WLPOAt α := fun P =>
  (h P).elim (fun ⟨x, hx⟩ => Or.inr fun hall => Bool.noConfusion (hx.symm.trans (hall x)))
    Or.inl

/-! ## Principles give the operators at every carrier -/

theorem decEqAt_of_lem (h : LEM) : ∀ α : Type, DecEqAt α := fun _ x y => h (x = y)

theorem wdecEqAt_of_wlem (h : WLEM) : ∀ α : Type, WDecEqAt α := fun _ x y => h (x = y)

theorem stableEqAt_of_lem (h : LEM) : ∀ α : Type, StableEqAt α := fun _ x y nn =>
  (h (x = y)).elim id fun ne => absurd ne nn

theorem lpoAt_of_lem (h : LEM) : ∀ α : Type, LPOAt α := fun _ P =>
  (h (∃ x, P x = true)).elim Or.inl fun ne => Or.inr fun x => by
    cases hx : P x with
    | false => rfl
    | true => exact absurd ⟨x, hx⟩ ne

theorem wlpoAt_of_lem (h : LEM) : ∀ α : Type, WLPOAt α := fun α => wlpoAt_of_lpoAt α (lpoAt_of_lem h α)

/-- Double-negation elimination for every proposition gives LEM. -/
theorem lem_of_dne (h : ∀ p : Prop, ¬¬p → p) : LEM := fun p =>
  h (p ∨ ¬p) fun hn => hn (Or.inr fun hp => hn (Or.inl hp))

/-! ## Witness carriers and their calibrations -/

/-- `Bool` with `true` and `false` identified exactly when `q` holds. -/
def boolQSetoid (q : Prop) : Setoid Bool where
  r a b := a = b ∨ q
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
    fun h1 h2 => h1.elim (fun e => by subst e; exact h2) Or.inr⟩

/-- The witness carrier built from `q`: two points, equal exactly when `q` holds. -/
def BoolQ (q : Prop) : Type := Quotient (boolQSetoid q)

/-- `BoolQ q` has a point, whatever `q`. -/
instance (q : Prop) : Nonempty (BoolQ q) := ⟨Quotient.mk _ true⟩

theorem boolQ_eq_iff (q : Prop) :
    (Quotient.mk (boolQSetoid q) true = Quotient.mk (boolQSetoid q) false) ↔ q :=
  ⟨fun e => (Quotient.exact e).resolve_left (by decide), fun hq => Quotient.sound (Or.inr hq)⟩

/-- Calibration: decided equality at `BoolQ q` decides `q`. -/
theorem decEqAt_boolQ (q : Prop) (h : DecEqAt (BoolQ q)) : q ∨ ¬q :=
  (h (Quotient.mk _ true) (Quotient.mk _ false)).elim (fun e => Or.inl ((boolQ_eq_iff q).mp e))
    fun ne => Or.inr fun hq => ne ((boolQ_eq_iff q).mpr hq)

/-- Calibration: weakly decided equality at `BoolQ q` gives `¬q ∨ ¬¬q`. -/
theorem wdecEqAt_boolQ (q : Prop) (h : WDecEqAt (BoolQ q)) : ¬q ∨ ¬¬q :=
  (h (Quotient.mk _ true) (Quotient.mk _ false)).elim
    (fun ne => Or.inl fun hq => ne ((boolQ_eq_iff q).mpr hq))
    fun nn => Or.inr fun nq => nn fun e => nq ((boolQ_eq_iff q).mp e)

/-- Calibration: `¬¬`-stable equality at `BoolQ q` gives `¬¬q → q`. -/
theorem stableEqAt_boolQ (q : Prop) (h : StableEqAt (BoolQ q)) : ¬¬q → q := fun nnq =>
  (boolQ_eq_iff q).mp (h _ _ fun ne => nnq fun hq => ne ((boolQ_eq_iff q).mpr hq))

/-- Calibration: omniscience of `PLift q` decides `q`. -/
theorem lpoAt_plift (q : Prop) (h : LPOAt (PLift q)) : q ∨ ¬q :=
  (h fun _ => true).elim (fun ⟨x, _⟩ => Or.inl x.down)
    fun hf => Or.inr fun hq => Bool.noConfusion (hf ⟨hq⟩)

/-- Calibration: weak omniscience of `PLift q` gives `¬q ∨ ¬¬q`. -/
theorem wlpoAt_plift (q : Prop) (h : WLPOAt (PLift q)) : ¬q ∨ ¬¬q :=
  (h fun _ => true).elim (fun hf => Or.inl fun hq => Bool.noConfusion (hf ⟨hq⟩))
    fun hn => Or.inr fun nq => hn fun x => absurd x.down nq

end LeanMindMap
