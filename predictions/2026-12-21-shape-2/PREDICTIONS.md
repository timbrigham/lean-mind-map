# Shape-prediction test 2: predictions (written 2026-12-21, before any proof was attempted)

Selection is by `RULE.md` and its two amendments, from Mathlib 56a00585:

- 6 from `Mathlib.Data.Set.Function`;
- 6 from `Mathlib.Logic.Hydra`, the fallback for `Mathlib.Logic.Relator`;
- 2 from `Mathlib.Data.Fintype.Lattice` and 4 from `Mathlib.Data.Fintype.Order`, the fallbacks for
  `Mathlib.Data.Fintype.Basic`.

The walk that chose them is in `C:\lmm_scratch\sel2_walk.txt` (scratch).

Every item's Mathlib proof uses `Classical.choice`, and its type does not.

- **Shape rules:** R1 to R4 from `RULE.md`. "none" means no rule applies, which predicts accidental.
- **Baseline:** LEM for every item.

| # | theorem | statement (abridged) | shape rule | shape prediction | baseline |
|---|---|---|---|---|---|
| 1 | `Set.EqOn.image_eq_self` | `EqOn f id s → f '' s = s` | none | accidental | LEM |
| 2 | `Set.bijOn_image_image` | `(∀ a, p₂ (f a) = g (p₁ a)) → BijOn f s t → InjOn g (p₁ '' s) → BijOn g (p₁ '' s) (p₂ '' t)` | none | accidental | LEM |
| 3 | `Set.exists_subset_bijOn` | `∃ s' ⊆ s, BijOn f s' (f '' s)` | R4: a set picking one point per fibre of `f` on `s`, functional on `f '' s`, which is not a finite list | AC! | LEM |
| 4 | `Set.BijOn.congr` | `BijOn f₁ s t → EqOn f₁ f₂ s → BijOn f₂ s t` | none | accidental | LEM |
| 5 | `Set.surjOn_univ_of_subsingleton_nonempty` | `[Subsingleton β] [Nonempty β] → (SurjOn f s univ ↔ s.Nonempty)` | none | accidental | LEM |
| 6 | `Set.injOn_preimage` | `B ⊆ 𝒫 range f → InjOn (preimage f) B` | none | accidental | LEM |
| 7 | `Relation.cutExpand_pair_left` | `r a' a → CutExpand r {a', b} {a, b}` | none | accidental | LEM |
| 8 | `Relation.cutExpand_singleton_singleton` | `r x' x → CutExpand r {x'} {x}` | none | accidental | LEM |
| 9 | `Relation.cutExpand_single_add` | `r a' a → ∀ s, CutExpand r ({a'} + s) ({a} + s)` | none | accidental | LEM |
| 10 | `WellFounded.cutExpand` | `[WellFounded r] → WellFounded (CutExpand r)` | none | accidental | LEM |
| 11 | `Relation.cutExpand_fibration` | `Fibration (GameAdd (CutExpand r) (CutExpand r)) (CutExpand r) (fun s => s.1 + s.2)` | none | accidental | LEM |
| 12 | `Relation.cutExpand_add_single` | `r a' a → CutExpand r (s + {a'}) (s + {a})` | none | accidental | LEM |
| 13 | `Finite.exists_min` | `[Finite α] [Nonempty α] [LinearOrder β] (f : α → β) → ∃ x₀, ∀ x, f x₀ ≤ f x` | none: a search over a finite type, with `≤` decided | accidental | LEM |
| 14 | `Finite.exists_max` | as 13, with a maximum | none | accidental | LEM |
| 15 | `le_iSup_iff_of_directed` | `[CompleteLattice α] [Nonempty ι] [Finite ι] → Directed (≤) f → (a ≤ ⨆ i, f i ↔ ∃ i, a ≤ f i)` | none | accidental | LEM |
| 16 | `Finite.ciSup_lt_iff` | `[ConditionallyCompleteLinearOrder α] [Finite ι] [Nonempty ι] → (⨆ i, f i < a ↔ ∀ x, f x < a)` | none | accidental | LEM |
| 17 | `Finite.bddAbove_range` | `[Finite ι] [Nonempty α] [Preorder α] [IsDirectedOrder α] (f : ι → α) → BddAbove (range f)` | none | accidental | LEM |
| 18 | `Finite.ciInf_le` | `[Finite ι] [ConditionallyCompleteLattice α] (f : ι → α) (i : ι) → ⨅ j, f j ≤ f i` | none | accidental | LEM |

Shape rules: 17 accidental, 1 AC! (#3). Baseline: 18 LEM.

Notes, written now, before any proving:

- The rules fire on only one item. In this sample the test is mostly whether "no rule applies" really
  means a choice-free proof exists.
- #3 may well end unsettled. Its price is a form of relational choice. I expect "AC!" to be at best
  a partial description: with AC!, the statement should give choice on a two-element index, and so
  LEM by Diaconescu's argument. That is a guess, and it is not scored.
- #10, the Dershowitz–Manna well-foundedness, is predicted accidental because no rule applies. A
  choice-free proof may be long, so it may end unsettled.
