# Shape-prediction test: the predictions (written 2026-12-21, before any proof was attempted)

Selected by `RULE.md` (committed first): the 6 theorems with the smallest SHA-256 of their names, in
each of `Mathlib.Logic.Function.Basic` (248 theorems) and `Mathlib.Data.Set.Basic` (297 theorems),
at Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Statements as `#check` prints them.

"Free" means provable without `Classical.choice` (over `propext` and `Quot.sound`). Each prediction
names the shape feature it rests on.

| # | theorem | statement (abridged) | prediction | shape reason |
|---|---|---|---|---|
| 1 | `Function.instReflSwapProp` | `[Std.Refl r] → Std.Refl (swap r)` | free | no disjunction, no existence beyond a given witness |
| 2 | `Function.LeftInverse.surjective` | `LeftInverse f g → Surjective f` | free | the witness `g b` is given |
| 3 | `Function.Injective.isStrictTotalOrder_onFun` | `Injective f → [IsStrictTotalOrder β r] → IsStrictTotalOrder α (r on f)` | free | the trichotomy disjunction is transported from `β`, not decided |
| 4 | `Function.invFun_eq` | `[Nonempty α] → (∃ a, f a = b) → f (invFun f b) = b` | not free; no logical principle pays for it | the statement names `invFun`, whose definition uses `Classical.choice`, so the choice is in the statement itself |
| 5 | `Function.Surjective.exists` | `Surjective f → ((∃ y, p y) ↔ ∃ x, p (f x))` | free | witnesses move along `f` |
| 6 | `Function.invFun_eq_of_injective_of_rightInverse` | `[Nonempty α] → Injective f → RightInverse g f → invFun f = g` | not free; no logical principle pays for it | as 4 |
| 7 | `Set.left_eq_inter` | `s = s ∩ t ↔ s ⊆ t` | free | set equality by `funext` and `propext` |
| 8 | `Set.exists_mem_of_nonempty` | `[Nonempty α] → ∃ x, x ∈ univ` | free | the witness comes from `Nonempty`, inside a `Prop` |
| 9 | `SetCoe.ext_iff` | `(↑a = ↑b) ↔ a = b` on a subtype | free | subtype extensionality |
| 10 | `Set.empty_ssubset` | `∅ ⊂ s ↔ s.Nonempty` | **LEM, exact** | `∅ ⊂ s` is `¬ (s ⊆ ∅)`, so the right-to-left direction is free but left-to-right turns "not empty" into a point: double-negation elimination for an arbitrary predicate on an arbitrary type |
| 11 | `Set.sep_subset_ofPred` | `{x | x ∈ s ∧ p x} ⊆ {x | p x}` | free | projection of a conjunction |
| 12 | `SetCoe.exists` | `(∃ x : s, p x) ↔ ∃ x, ∃ h : x ∈ s, p ⟨x, h⟩` | free | repackaging of witnesses |

Summary: 9 free, 1 LEM exact (10), 2 not payable by a logical principle because the statement's own
carrier is classical (4, 6).

Caution, written now: 8 of the 12 are predicted free, so this sample tests the "free" side of the
pattern far more than the priced side. Only #10 tests a nonzero price.
