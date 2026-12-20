import LeanMindMap
import FromAxioms.Core.Principles
import FromAxioms.Constructive.Omniscience

/-!
# Bridge: FromAxioms → LeanMindMap

Each theorem is an iff between FromAxioms' statement of a principle (guyfischman/FromAxioms at
commit 862964ad64a66be4a3f3ca1a91dcd21eeae6c4bd) and the one in `LeanMindMap/Principles.lean`.
The miner reads them as ordinary edges, in both directions.

The project pins Lean v4.24.0, on which LeanMindMap's tool modules do not build. This file was
built on v4.35.0 against the import closure of `FromAxioms.Core.Principles` and
`FromAxioms.Constructive.Omniscience` (21 modules), after proof-only edits to four files in a copy of the
project so that the closure compiles there (`CoreShim.perm_cons_erase'`, `NatSearch.listMax_mem`,
`Integer.int_eq_or_ne`, and two `simp only` lines in `Located.lean`); no statement was changed.
The same file with `import LeanMindMap.Principles` in place of `import LeanMindMap` was also
built on v4.24.0 against the unmodified project, with the same `#print axioms` output.

`Constructive.FANΔ` (a `Prop`-valued decidable bar) is left out: no iff with `FanD` was
proved in either direction.
-/

namespace LeanMindMapBridge.FromAxioms

theorem em_iff : Constructive.EM ↔ LeanMindMap.LEM := Iff.rfl

theorem wem_iff : Constructive.WEM ↔ LeanMindMap.WLEM := Iff.rfl

theorem lpo_iff : Constructive.LPO ↔ LeanMindMap.LPO := Iff.rfl

theorem wlpo_iff : Constructive.WLPO ↔ LeanMindMap.WLPO := Iff.rfl

/-- The project states Markov's principle with the premise `¬ ∀ n, α n = false`; its own
`mp_iff_sigma01_stable` turns that into the `¬¬∃` form used here. -/
theorem mp_iff : Constructive.MP ↔ LeanMindMap.MP := Constructive.mp_iff_sigma01_stable

/-! ### LLPO: two sequences against one

The project's LLPO takes two sequences that cannot both fire; ours takes one sequence with at
most one `true` term and splits it into even and odd indices. One direction feeds the even and
odd subsequences to the project's form; the other interleaves the first `true` term of each of
the two sequences. -/

/-- `noneBefore α n` is `true` when `α` takes `false` below `n`. -/
def noneBefore (α : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => noneBefore α n && !α n

/-- `firstTrue α n` is `true` exactly at the first `true` term of `α`. -/
def firstTrue (α : Nat → Bool) (n : Nat) : Bool := α n && noneBefore α n

theorem noneBefore_lt {α : Nat → Bool} :
    ∀ {n}, noneBefore α n = true → ∀ k, k < n → α k = false
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' : noneBefore α n = true ∧ (!α n) = true := by
      simpa only [noneBefore, Bool.and_eq_true] using h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact noneBefore_lt h'.1 k hlt
    · subst heq
      cases hα : α k with
      | false => rfl
      | true => rw [hα] at h'; exact absurd h'.2 (by decide)

theorem firstTrue_unique {α : Nat → Bool} {m n : Nat}
    (hm : firstTrue α m = true) (hn : firstTrue α n = true) : m = n := by
  simp only [firstTrue, Bool.and_eq_true] at hm hn
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · rw [noneBefore_lt hn.2 m hlt] at hm; exact absurd hm.1 (by decide)
  · exact heq
  · rw [noneBefore_lt hm.2 n hgt] at hn; exact absurd hn.1 (by decide)

theorem exists_firstTrue_of_noneBefore_false {α : Nat → Bool} :
    ∀ {n}, noneBefore α n = false → ∃ k, firstTrue α k = true
  | 0, h => by simp [noneBefore] at h
  | n + 1, h => by
    cases hb : noneBefore α n with
    | false => exact exists_firstTrue_of_noneBefore_false hb
    | true =>
      refine ⟨n, ?_⟩
      cases hα : α n with
      | false => rw [noneBefore, hb, hα] at h; exact absurd h (by decide)
      | true => simp only [firstTrue, hα, hb, Bool.and_self]

theorem exists_firstTrue {α : Nat → Bool} {n : Nat} (h : α n = true) :
    ∃ k, firstTrue α k = true := by
  cases hb : noneBefore α n with
  | false => exact exists_firstTrue_of_noneBefore_false hb
  | true => exact ⟨n, by simp only [firstTrue, h, hb, Bool.and_self]⟩

theorem firstTrue_true {α : Nat → Bool} {n : Nat} (h : firstTrue α n = true) : α n = true := by
  simp only [firstTrue, Bool.and_eq_true] at h
  exact h.1

theorem all_false_of_firstTrue {α : Nat → Bool} (h : ∀ n, firstTrue α n = false) :
    ∀ n, α n = false := by
  intro n
  cases hα : α n with
  | false => rfl
  | true =>
    obtain ⟨k, hk⟩ := exists_firstTrue hα
    rw [h k] at hk
    exact absurd hk (by decide)

/-- The first `true` term of `α` at even indices, of `β` at odd ones. -/
def interleaveFirst (α β : Nat → Bool) (k : Nat) : Bool :=
  if k % 2 = 0 then firstTrue α (k / 2) else firstTrue β (k / 2)

theorem interleaveFirst_even (α β : Nat → Bool) (n : Nat) :
    interleaveFirst α β (2 * n) = firstTrue α n := by
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  simp only [interleaveFirst, h1, h2, ite_true]

theorem interleaveFirst_odd (α β : Nat → Bool) (n : Nat) :
    interleaveFirst α β (2 * n + 1) = firstTrue β n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp only [interleaveFirst, h1, h2, Nat.one_ne_zero, ite_false]

theorem llpo_iff : Constructive.LLPO ↔ LeanMindMap.LLPO := by
  constructor
  · intro h a hone
    exact h (fun n => a (2 * n)) (fun n => a (2 * n + 1))
      (fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ => by have := hone _ _ hm hn; omega)
  · intro h α β hdisj
    have hone : ∀ m n, interleaveFirst α β m = true → interleaveFirst α β n = true → m = n := by
      intro m n hm hn
      unfold interleaveFirst at hm hn
      by_cases pm : m % 2 = 0 <;> by_cases pn : n % 2 = 0 <;>
        simp only [pm, pn, ite_true, ite_false] at hm hn
      · have := firstTrue_unique hm hn; omega
      · exact absurd ⟨⟨_, firstTrue_true hm⟩, ⟨_, firstTrue_true hn⟩⟩ hdisj
      · exact absurd ⟨⟨_, firstTrue_true hn⟩, ⟨_, firstTrue_true hm⟩⟩ hdisj
      · have := firstTrue_unique hm hn; omega
    rcases h (interleaveFirst α β) hone with he | ho
    · exact Or.inl (all_false_of_firstTrue (fun n => by rw [← interleaveFirst_even α β n]; exact he n))
    · exact Or.inr (all_false_of_firstTrue (fun n => by rw [← interleaveFirst_odd α β n]; exact ho n))

/-! ### The fan theorem: `take` against `initSeg` -/

/-- The two prefix functions agree: the project's builds the list by appending, ours maps over
`List.range`. -/
theorem take_eq_initSeg (α : Nat → Bool) :
    ∀ n, Constructive.take α n = LeanMindMap.initSeg α n
  | 0 => rfl
  | n + 1 => by
    rw [Constructive.take, take_eq_initSeg α n]
    simp [LeanMindMap.initSeg, List.range_succ]

theorem fanBool_iff : Constructive.FANBool ↔ LeanMindMap.FanD := by
  simp only [Constructive.FANBool, Constructive.IsBar, Constructive.IsUniformBar,
    LeanMindMap.FanD, take_eq_initSeg]

end LeanMindMapBridge.FromAxioms

#print axioms LeanMindMapBridge.FromAxioms.em_iff
#print axioms LeanMindMapBridge.FromAxioms.wem_iff
#print axioms LeanMindMapBridge.FromAxioms.lpo_iff
#print axioms LeanMindMapBridge.FromAxioms.wlpo_iff
#print axioms LeanMindMapBridge.FromAxioms.mp_iff
#print axioms LeanMindMapBridge.FromAxioms.noneBefore_lt
#print axioms LeanMindMapBridge.FromAxioms.firstTrue_unique
#print axioms LeanMindMapBridge.FromAxioms.exists_firstTrue
#print axioms LeanMindMapBridge.FromAxioms.all_false_of_firstTrue
#print axioms LeanMindMapBridge.FromAxioms.interleaveFirst_even
#print axioms LeanMindMapBridge.FromAxioms.interleaveFirst_odd
#print axioms LeanMindMapBridge.FromAxioms.llpo_iff
#print axioms LeanMindMapBridge.FromAxioms.take_eq_initSeg
#print axioms LeanMindMapBridge.FromAxioms.fanBool_iff
