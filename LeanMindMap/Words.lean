import LeanMindMap.Principles

/-!
# Words: list facts proved without core's list indexing

Lemmas about finite words used by `LeanMindMap.Arrows` and `LeanMindMap.Fan`, proved without
core's indexing (`l[i]?`, `List.getD`) or `take` lemmas: most by recursion on the list or on the
index, `initSeg_zero` by `rfl`, and `initSeg_succ` by `simp` with `List.range_succ`, which stays
within `[propext]` on v4.37.

The reason is Lean v4.37.0, where `WellFounded.fixF` is defined through `Classical.choice`
(measured 2026-12-20). Everything core builds on `WellFounded.fix` then carries
`Classical.choice` (recursion through `WellFounded.Nat.fix`, as in `Nat.gcd`, does not). That
includes `Nat.bitwise`, and through it the `GetElem?` instance for lists
and so `List.getD`, and also `List.take_range` and `List.take_append_of_le_length`. An arrow whose
proof used them was dropped by the miner as outside the base axioms. On earlier toolchains those
core facts were choice-free; there the change can only remove axioms from a footprint
(`barInductionD_of_lem_of_dc` loses `Quot.sound` on v4.32 to v4.36).
-/

namespace LeanMindMap

/-- The entry of `l` at `i`, or `d` past the end, by structural recursion. On v4.37 `List.getD`
reaches `Classical.choice` through `Nat.bitwise`. -/
def nthD {β : Type} : List β → Nat → β → β
  | [], _, d => d
  | b :: _, 0, _ => b
  | _ :: l, i + 1, d => nthD l i d

theorem nthD_append_left {β : Type} :
    ∀ (l w : List β) (i : Nat) (d : β), i < l.length → nthD (l ++ w) i d = nthD l i d
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: l, w, i + 1, d, h => nthD_append_left l w i d (Nat.lt_of_succ_lt_succ h)

theorem nthD_append_length {β : Type} :
    ∀ (l : List β) (k d : β), nthD (l ++ [k]) l.length d = k
  | [], _, _ => rfl
  | _ :: l, k, d => nthD_append_length l k d

/-- `take` of an append, inside the left part. -/
theorem take_append_left {β : Type} :
    ∀ (l w : List β) (m : Nat), m ≤ l.length → (l ++ w).take m = l.take m
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | b :: l, w, m + 1, h =>
    congrArg (b :: ·) (take_append_left l w m (Nat.le_of_succ_le_succ h))

/-- `take` of the whole list. -/
theorem take_length_self {β : Type} : ∀ (l : List β), l.take l.length = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (take_length_self l)

theorem initSeg_zero {β : Type} (a : Nat → β) : initSeg a 0 = [] := rfl

theorem initSeg_succ {β : Type} (a : Nat → β) (n : Nat) :
    initSeg a (n + 1) = initSeg a n ++ [a n] := by
  simp [initSeg, List.range_succ]

theorem initSeg_length {β : Type} (a : Nat → β) : ∀ n, (initSeg a n).length = n
  | 0 => rfl
  | n + 1 => by rw [initSeg_succ, List.length_append, initSeg_length a n]; rfl

theorem nthD_initSeg {β : Type} (a : Nat → β) (d : β) :
    ∀ (m i : Nat), i < m → nthD (initSeg a m) i d = a i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by
    rw [initSeg_succ]
    rcases Nat.lt_or_ge i m with hi | hi
    · rw [nthD_append_left _ _ _ _ (by rw [initSeg_length]; exact hi)]
      exact nthD_initSeg a d m i hi
    · have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hi
      subst e
      have := nthD_append_length (initSeg a i) (a i) d
      rw [initSeg_length] at this
      exact this

theorem initSeg_take {β : Type} (a : Nat → β) : ∀ {m n : Nat}, m ≤ n →
    (initSeg a n).take m = initSeg a m
  | m, 0, h => by rw [Nat.le_zero.mp h]; rfl
  | m, n + 1, h => by
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · rw [initSeg_succ, take_append_left _ _ _ (by rw [initSeg_length]; exact Nat.le_of_lt_succ hm)]
      exact initSeg_take a (Nat.le_of_lt_succ hm)
    · have e : m = n + 1 := Nat.le_antisymm h hm
      subst e
      have := take_length_self (initSeg a (n + 1))
      rw [initSeg_length] at this
      exact this

end LeanMindMap
