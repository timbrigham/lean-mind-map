import LeanMindMap.Principles

/-!
# The fan family: uniform continuity on Cantor space, and FAN_c

Statements about Boolean tests `f : (Nat → Bool) → Bool` on Cantor space, and their relations to
the fan theorems `FanD` and `FanC`. No theorem here uses `Classical.choice`;
`LeanMindMapTest/Arrows.lean` locks the footprints of the fourteen results below. The miner reads
this module like `LeanMindMap.Arrows`.

Proved here:
- `fanD_of_fanC`: FAN_c implies FAN_Δ (Diener, arXiv:1804.05495v3, page 51: "mostly trivial";
  J. Berger, "Brouwer's fan theorem", arXiv:2001.00064v2, proof of Proposition 8, "c-FAN ⇒ FAN",
  page 15).
- `fanD_iff_ucDecBarred`: FAN_Δ is equivalent to uniform continuity of every Boolean test that
  is constant past a decidable bar. This is a Boolean-valued form of Berger's equivalence of
  FAN_Δ with MUC ("a function with a pointwise continuous modulus is uniformly continuous"):
  J. Berger, "The fan theorem and uniform continuity", CiE 2005, LNCS 3526, pp. 18–22, as stated
  in Diener, Proposition 3.3.7 (page 63) and in Berger, arXiv:2001.00064v2, Proposition 7 (page
  12). The converse direction reads the bit at the first stage where the sequence meets the bar,
  and flips that bit. The code of this section (`pastBar`, `barPast`, `decBarredBy_pastBar`,
  `fanD_of_ucDecBarred`, `ucDecBarred_of_fanD`, `ucDecBarred_of_ucBool`) is adapted from
  ZeroParadox (Apache-2.0), `ZeroParadox/Category/ChoiceCantorTopology.lean`
  (`barredBy_pastBar`, `ftd_of_ucDecBarred` and their neighbours), with `Nat.find` replaced by
  `firstHit` and ZeroParadox's `seqPrefix` by `initSeg`. The same first-hit bit
  flip appears earlier in sigilante/lean-ski@8f8a64d4 `Ski/FanReverse.lean` (MIT; `FB`,
  `localO'_fanDelta`), over that project's oracle combinator calculus. An ℕ-valued
  formalization of the MUC equivalence is C. Xu's Agda, cj-xu/cj-xu.github.io@5acd5389
  `teaching/agda17/FanTheorem/Fan.lagda` (`Prop[MUC→Fanᴰ]`, through the postulated
  `Prop[uc→CH-uc]`, and `Prop[Fanᴰ→MUC]`). `priorart/` holds these as pinned entries.
- `fanD_of_ucBool`: uniform continuity of every pointwise continuous Boolean test (`UCBool`)
  implies FAN_Δ, through `ucDecBarred_of_ucBool`.
- `ucBool_of_fanC`: FAN_c implies `UCBool` (one direction of Diener, Proposition 3.4.1, item 7,
  page 65, which lists the two as equivalent; the equivalence of the ℕ-valued item 6 with FAN_c is
  Berger's, CiE 2006, not read here). The proof was contributed by an AI-assisted adversarial
  review of this module.
- `ucBool_iff_ucNat`: `UCBool` is equivalent to its ℕ-valued form `UCNat` (Diener, Proposition
  3.4.1, items 6 and 7, page 65). `ucNat_of_ucBool` specialises to ℕ the even/odd coding of
  Diener's proof that item 7 implies item 5 (page 66); `ucBool_of_ucNat` reads a Boolean test as
  `0`/`1`.
- `lastFail_existsUnique`: on a c-bar, every sequence has exactly one stage after its last word
  outside the decidable set (`LastFail`).
- `fanC_of_ucBool_of_uniqueChoice`, `fanC_iff_ucBool_of_uniqueChoice`: `UCBool` implies FAN_c
  given unique choice from Cantor space to ℕ (`UniqueChoiceCN`), so under that hypothesis the two
  are equivalent. The route is Diener's (Proposition 3.4.2, page 66), through `UCNat`.
- `uniqueChoiceCN_of_uniqueChoice`: `UniqueChoiceCN` is the instance of unique choice (`UniqueChoice`,
  in `LeanMindMap/Principles.lean`) from Cantor space to ℕ.
Everything in the last two sections of this file except `ucBool_of_ucNat`, `ucBool_iff_ucNat` and
`uniqueChoiceCN_of_uniqueChoice`
(the definitions, the helper lemmas, `ucNat_of_ucBool`, the `LastFail` lemmas,
`exists_bound_of_length`, `fanC_bound_of_ucNat_of_lastFail` and the two unique-choice theorems) is
adapted from
`ProbeFanC.lean` (2026-12-20), an unpublished scratch probe in the author's ZeroParadox project,
written with an AI assistant (Claude), and restated here on `initSeg` and `padWord`; the probe is
not in a public repository. `ucBool_of_ucNat`, `ucBool_iff_ucNat` and `uniqueChoiceCN_of_uniqueChoice`
are new here.

Proved given unique choice from Cantor space to ℕ; open without it: `UCBool → FanC`. Diener's
proof that boundedness of pointwise continuous `f : 2^ℕ → ℕ` implies FAN_c (Proposition 3.4.2,
page 66) defines `f(α) = max {n | ᾱn ∉ C}`. The same stage shifted by one (`LastFail`, which is
`0` when there is no such `n`) exists and is unique on a c-bar (`lastFail_existsUnique`, with no
choice), and every other step of the route is proved here with
no choice. What is missing is the function itself: each stage `ᾱn ∉ C` is decidable, but where
the stages stop is known only from a point of the c-bar, whose membership is not decidable
(Diener's footnote 8 on the same page makes the corresponding point for `min`). Diener's proof
takes `f` to be well defined because the bar is a c-bar and its defining set is decidable (page
66; his `B` and `C`); in Lean without `Classical.choice`,
a proof that the value exists and is unique does not by itself give a function, and no
choice-free definition of such a function from a `Bool`-valued c-bar was found here.
`UniqueChoiceCN` supplies it as a hypothesis. Whether `UCBool → FanC` is provable over the tool's
base (`propext`, `Quot.sound`) without that hypothesis is not settled here. With `fanD_of_ucBool`
and `ucBool_of_fanC`, the tool gives `UCBool` the floor `FAN_D` and the upper bound `FAN_C`, and
claims no exact principle: `fanC_of_ucBool_of_uniqueChoice` and `fanC_iff_ucBool_of_uniqueChoice`
take `UniqueChoiceCN` as a hypothesis, so they are reported only among the conditional answers,
never as edges of the search. The `.mp` direction of the iff is listed there too, although
`ucBool_of_fanC` proves it with no hypothesis. If `UCBool → FanC` were proved outright, the separation of
FAN_Δ from FAN_c (Lubarsky and Diener, over IZF, conditional on unique choice; `separations/`)
would also give that FAN_D does not imply `UCBool`; as it stands, the tool derives no separation
for `UCBool` from that entry.

The form of continuity is the pointwise one, on `Nat → Bool` with the product topology: a test is
pointwise continuous if each sequence has a prefix length fixing the test's value near it, and
uniformly continuous if one prefix length serves every sequence.
-/

namespace LeanMindMap

/-- A Boolean test on Cantor space is **pointwise continuous**: every sequence `a` has a prefix
length `n` such that every `b` agreeing with `a` below `n` has the same value. -/
def CantorPointwiseContinuous (f : (Nat → Bool) → Bool) : Prop :=
  ∀ a : Nat → Bool, ∃ n, ∀ b : Nat → Bool, (∀ i, i < n → b i = a i) → f b = f a

/-- A Boolean test on Cantor space is **uniformly continuous**: one prefix length `N` fixes its
value, for every pair of sequences agreeing below `N`. -/
def CantorUniformlyContinuous (f : (Nat → Bool) → Bool) : Prop :=
  ∃ N, ∀ a b : Nat → Bool, (∀ i, i < N → a i = b i) → f a = f b

/-- **UC for Boolean tests**: every pointwise continuous Boolean test on Cantor space is
uniformly continuous. Listed as equivalent to FAN_c by Diener (Proposition 3.4.1, item 7, page
65). Proved here: `FanC → UCBool` (`ucBool_of_fanC`), `UCBool → FanD` (`fanD_of_ucBool`), and
`UCBool → FanC` given unique choice (`fanC_of_ucBool_of_uniqueChoice`). -/
def UCBool : Prop :=
  ∀ f : (Nat → Bool) → Bool, CantorPointwiseContinuous f → CantorUniformlyContinuous f

/-- `f` is **decidably barred by** `B`: `B` is a decidable bar, and `f` is constant on every
cylinder whose word is in `B`. -/
def DecBarredBy (f : (Nat → Bool) → Bool) (B : List Bool → Bool) : Prop :=
  (∀ a : Nat → Bool, ∃ n, B (initSeg a n) = true) ∧
    ∀ (a b : Nat → Bool) (n : Nat), B (initSeg a n) = true → initSeg b n = initSeg a n → f b = f a

/-- **UC for decidably barred Boolean tests**: every Boolean test that is decidably barred by
some bar is uniformly continuous. Equivalent to FAN_Δ (`fanD_iff_ucDecBarred`). -/
def UCDecBarred : Prop :=
  ∀ (f : (Nat → Bool) → Bool) (B : List Bool → Bool), DecBarredBy f B → CantorUniformlyContinuous f

/-! ## Initial segments -/

theorem initSeg_length {β : Type} (a : Nat → β) (n : Nat) : (initSeg a n).length = n := by
  simp [initSeg]

theorem initSeg_succ {β : Type} (a : Nat → β) (n : Nat) :
    initSeg a (n + 1) = initSeg a n ++ [a n] := by
  simp [initSeg, List.range_succ]

theorem initSeg_congr {β : Type} {a b : Nat → β} {n : Nat} (h : ∀ i, i < n → b i = a i) :
    initSeg b n = initSeg a n :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem initSeg_agree {β : Type} {a b : Nat → β} {n : Nat} (h : initSeg b n = initSeg a n) :
    ∀ i, i < n → b i = a i := by
  intro i hi
  have := congrArg (·[i]?) h
  simpa [initSeg, List.getElem?_map, List.getElem?_range, hi] using this

theorem initSeg_take {β : Type} (a : Nat → β) {m n : Nat} (h : m ≤ n) :
    (initSeg a n).take m = initSeg a m := by
  simp [initSeg, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-! ## The first stage at which a Boolean sequence is `true`

Core Lean has no `Nat.find`, so the search is written out: by recursion on accessibility of the
"one step further while still `false`" relation, which holds at `0` when some stage is `true`. -/

/-- One search step: from `k` to `k + 1`, allowed while `p k` is `false`. -/
def HitStep (p : Nat → Bool) (k' k : Nat) : Prop := k' = k + 1 ∧ p k = false

theorem hitStep_acc (p : Nat → Bool) {n : Nat} (hn : p n = true) :
    ∀ d k, k + d = n → Acc (HitStep p) k := by
  intro d
  induction d with
  | zero =>
    intro k hk
    exact Acc.intro k fun _ ⟨_, hpk⟩ => by
      rw [Nat.add_zero] at hk; subst hk; rw [hn] at hpk; cases hpk
  | succ d ih =>
    intro k hk
    exact Acc.intro k fun k' ⟨hk', _⟩ => ih k' (by omega)

/-- The search from `k`, given that it stops. -/
def hitFrom (p : Nat → Bool) (k : Nat) (h : Acc (HitStep p) k) : Nat :=
  Acc.rec (motive := fun _ _ => Nat)
    (fun k _ ih => if hk : p k = true then k else ih (k + 1) ⟨rfl, by simpa using hk⟩) h

theorem hitFrom_spec (p : Nat → Bool) (k : Nat) (h : Acc (HitStep p) k) :
    k ≤ hitFrom p k h ∧ p (hitFrom p k h) = true ∧
      ∀ j, k ≤ j → j < hitFrom p k h → p j = false := by
  induction h with
  | intro k hacc ih =>
    by_cases hk : p k = true
    · have e : hitFrom p k (Acc.intro k hacc) = k := by simp [hitFrom, hk]
      rw [e]
      exact ⟨Nat.le_refl k, hk, fun j hj hjk => absurd hjk (by omega)⟩
    · have hk' : p k = false := by simpa using hk
      have e : hitFrom p k (Acc.intro k hacc) = hitFrom p (k + 1) (hacc (k + 1) ⟨rfl, hk'⟩) := by
        simp [hitFrom, hk]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) ⟨rfl, hk'⟩
      refine ⟨by omega, h2, fun j hj hjr => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact hk'
      · exact h3 j hlt hjr

/-- The first `n` with `p n = true`. -/
def firstHit (p : Nat → Bool) (h : ∃ n, p n = true) : Nat :=
  hitFrom p 0 (let ⟨n, hn⟩ := h; hitStep_acc p hn n 0 (Nat.zero_add n))

theorem firstHit_spec (p : Nat → Bool) (h : ∃ n, p n = true) : p (firstHit p h) = true :=
  (hitFrom_spec p 0 _).2.1

theorem firstHit_min (p : Nat → Bool) (h : ∃ n, p n = true) {j : Nat} (hj : j < firstHit p h) :
    p j = false :=
  (hitFrom_spec p 0 _).2.2 j (Nat.zero_le j) hj

theorem firstHit_le (p : Nat → Bool) (h : ∃ n, p n = true) {n : Nat} (hn : p n = true) :
    firstHit p h ≤ n :=
  Nat.le_of_not_lt fun hlt => by rw [firstHit_min p h hlt] at hn; cases hn

/-- `firstHit` is the unique first stage. -/
theorem firstHit_eq (p : Nat → Bool) (h : ∃ n, p n = true) {m : Nat} (hm : p m = true)
    (hlt : ∀ j, j < m → p j = false) : firstHit p h = m := by
  have h1 := firstHit_le p h hm
  rcases Nat.eq_or_lt_of_le h1 with e | e
  · exact e
  · have := hlt _ e; rw [firstHit_spec p h] at this; cases this

/-! ## FAN_c and FAN_Δ -/

/-- **FAN_c implies FAN_Δ.** A decidable bar `B` gives the c-bar of words all of whose extensions
have a prefix in `B`; a uniform bound for that c-bar bounds `B`. Diener, arXiv:1804.05495v3,
page 51; Berger, arXiv:2001.00064v2, page 15 ("c-FAN ⇒ FAN"). -/
theorem fanD_of_fanC (h : FanC) : FanD := by
  intro B hB
  let C : List Bool → Bool := fun x => (List.range (x.length + 1)).any fun m => B (x.take m)
  have hbar : ∀ a : Nat → Bool, ∃ n, ∀ w : List Bool, C (initSeg a n ++ w) = true := by
    intro a
    obtain ⟨n, hn⟩ := hB a
    refine ⟨n, fun w => List.any_eq_true.2 ⟨n, List.mem_range.2 ?_, ?_⟩⟩
    · simp [initSeg_length]; omega
    · rw [List.take_append_of_le_length (by rw [initSeg_length]; exact Nat.le_refl n),
        initSeg_take a (Nat.le_refl n)]
      exact hn
  obtain ⟨N, hN⟩ := h C hbar
  refine ⟨N, fun a => ?_⟩
  obtain ⟨n, hn, hw⟩ := hN a
  have hc := hw []
  rw [List.append_nil] at hc
  obtain ⟨m, hm, hBm⟩ := List.any_eq_true.1 hc
  have hmn : m ≤ n := by rw [List.mem_range, initSeg_length] at hm; omega
  rw [initSeg_take a hmn] at hBm
  exact ⟨m, Nat.le_trans hmn hn, hBm⟩

/-! ## FAN_Δ is uniform continuity for decidably barred tests -/

theorem ucDecBarred_of_fanD (hF : FanD) : UCDecBarred := by
  rintro f B ⟨hbar, hc⟩
  obtain ⟨N, hN⟩ := hF B hbar
  refine ⟨N, fun a b h => ?_⟩
  obtain ⟨n, hn, hB⟩ := hN a
  exact (hc a b n hB (initSeg_congr fun i hi => (h i (Nat.lt_of_lt_of_le hi hn)).symm)).symm

/-- The stages at which `a` meets `B`. -/
def barStages (B : List Bool → Bool) (a : Nat → Bool) : Nat → Bool := fun n => B (initSeg a n)

/-- The test reading `a`'s bit at the first stage where `a` meets the bar `B`. -/
def pastBar (B : List Bool → Bool) (hB : ∀ a : Nat → Bool, ∃ n, B (initSeg a n) = true)
    (a : Nat → Bool) : Bool :=
  a (firstHit (barStages B a) (hB a))

/-- The bar moved one entry later: a nonempty word whose initial part is in `B`. -/
def barPast (B : List Bool → Bool) (u : List Bool) : Bool :=
  decide (0 < u.length) && B u.dropLast

theorem barPast_succ (B : List Bool → Bool) (a : Nat → Bool) (k : Nat) :
    barPast B (initSeg a (k + 1)) = B (initSeg a k) := by
  simp [barPast, initSeg_succ, initSeg_length]

/-- Sequences agreeing below the first stage of `a` have the same first stage. -/
theorem firstHit_barStages_congr (B : List Bool → Bool)
    (hB : ∀ a : Nat → Bool, ∃ n, B (initSeg a n) = true) (a b : Nat → Bool)
    (hb : ∀ i, i < firstHit (barStages B a) (hB a) → b i = a i) :
    firstHit (barStages B b) (hB b) = firstHit (barStages B a) (hB a) := by
  have hk : ∀ k, k ≤ firstHit (barStages B a) (hB a) → initSeg b k = initSeg a k :=
    fun k hk => initSeg_congr fun i hi => hb i (Nat.lt_of_lt_of_le hi hk)
  apply firstHit_eq
  · show B (initSeg b _) = true
    rw [hk _ (Nat.le_refl _)]; exact firstHit_spec (barStages B a) (hB a)
  · intro j hj
    show B (initSeg b j) = false
    rw [hk j (Nat.le_of_lt hj)]; exact firstHit_min (barStages B a) (hB a) hj

theorem decBarredBy_pastBar (B : List Bool → Bool)
    (hB : ∀ a : Nat → Bool, ∃ n, B (initSeg a n) = true) :
    DecBarredBy (pastBar B hB) (barPast B) := by
  refine ⟨fun a => ⟨firstHit (barStages B a) (hB a) + 1, ?_⟩, ?_⟩
  · rw [barPast_succ]; exact firstHit_spec (barStages B a) (hB a)
  · intro a b n hBn hab
    cases n with
    | zero => simp [barPast, initSeg] at hBn
    | succ k =>
      rw [barPast_succ] at hBn
      have hle : firstHit (barStages B a) (hB a) ≤ k := firstHit_le (barStages B a) (hB a) hBn
      have hagree := initSeg_agree hab
      have hm := firstHit_barStages_congr B hB a b fun i hi =>
        hagree i (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hi) hle))
      show b (firstHit (barStages B b) (hB b)) = a (firstHit (barStages B a) (hB a))
      rw [hm]; exact hagree _ (Nat.lt_succ_of_le hle)

/-- **Uniform continuity for decidably barred tests implies FAN_Δ.** A uniform bound `N` for
`pastBar B hB` bounds the first stage meeting `B` on every sequence: past `N`, flipping the bit
at the first stage changes the test's value but not the first `N` bits. -/
theorem fanD_of_ucDecBarred (hU : UCDecBarred) : FanD := by
  intro B hB
  obtain ⟨N, hN⟩ := hU _ _ (decBarredBy_pastBar B hB)
  refine ⟨N, fun a => ⟨firstHit (barStages B a) (hB a), ?_, firstHit_spec (barStages B a) (hB a)⟩⟩
  refine Nat.le_of_not_lt fun hlt => ?_
  let m := firstHit (barStages B a) (hB a)
  let b : Nat → Bool := fun i => if i = m then !a m else a i
  have hba : ∀ i, i < m → b i = a i := fun i hi => by
    simp [b, Nat.ne_of_lt hi]
  have hm : firstHit (barStages B b) (hB b) = m := firstHit_barStages_congr B hB a b hba
  have e : pastBar B hB b = pastBar B hB a :=
    hN b a fun i hi => hba i (Nat.lt_of_lt_of_le hi (Nat.le_of_lt hlt))
  have e2 : b (firstHit (barStages B b) (hB b)) = a m := e
  rw [hm] at e2
  have e3 : b m = !a m := by simp [b]
  rw [e3] at e2
  cases hx : a m <;> rw [hx] at e2 <;> cases e2

/-- **FAN_Δ is uniform continuity for decidably barred Boolean tests.** -/
theorem fanD_iff_ucDecBarred : FanD ↔ UCDecBarred := ⟨ucDecBarred_of_fanD, fanD_of_ucDecBarred⟩

/-! ## UC for Boolean tests -/

theorem ucDecBarred_of_ucBool (hU : UCBool) : UCDecBarred := by
  rintro f B ⟨hbar, hc⟩
  refine hU f fun a => ?_
  obtain ⟨n, hn⟩ := hbar a
  exact ⟨n, fun b hb => hc a b n hn (initSeg_congr hb)⟩

/-- **UC for Boolean tests implies FAN_Δ.** The converse is not claimed (see the module note). -/
theorem fanD_of_ucBool (hU : UCBool) : FanD := fanD_of_ucDecBarred (ucDecBarred_of_ucBool hU)

/-! ## FAN_c gives UC for Boolean tests

The c-bar of a pointwise continuous test `f` is induced by the decidable set of words `x` on which
`f` does not change when the last letter of `x` is dropped, a word being read as the sequence that
continues it with `false`. A uniform bound for that c-bar is a modulus for `f`. -/

/-- A word read as a sequence: the word, then `false` forever. -/
def padWord (x : List Bool) : Nat → Bool := fun i => x.getD i false

theorem padWord_initSeg (β : Nat → Bool) {m i : Nat} (h : i < m) :
    padWord (initSeg β m) i = β i := by
  simp [padWord, initSeg, List.getD_eq_getElem?_getD, h]

theorem padWord_append_initSeg (β : Nat → Bool) (m : Nat) (w : List Bool) {i : Nat} (h : i < m) :
    padWord (initSeg β m ++ w) i = β i := by
  have hl : i < (initSeg β m).length := by rw [initSeg_length]; exact h
  simp only [padWord, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  have := padWord_initSeg β h
  simpa [padWord, List.getD_eq_getElem?_getD] using this

/-- The decidable set inducing the c-bar of `f`: words on which `f` is unchanged by dropping the
last letter. -/
def stableWords (f : (Nat → Bool) → Bool) (x : List Bool) : Bool :=
  decide (f (padWord x) = f (padWord x.dropLast))

theorem dropLast_initSeg_succ (β : Nat → Bool) (j : Nat) :
    (initSeg β (j + 1)).dropLast = initSeg β j := by
  rw [initSeg_succ]; exact List.dropLast_concat

theorem initSeg_split (β : Nat → Bool) (m k : Nat) :
    ∃ w, initSeg β (m + k) = initSeg β m ++ w :=
  ⟨(initSeg β (m + k)).drop m, by
    conv => lhs; rw [← List.take_append_drop m (initSeg β (m + k))]
    rw [initSeg_take β (Nat.le_add_right m k)]⟩

/-- A member of the c-bar fixes `f` along every sequence through it. -/
theorem eq_of_mem_stableWords_cbar (f : (Nat → Bool) → Bool) (hf : CantorPointwiseContinuous f)
    (β : Nat → Bool) (m : Nat) (hm : ∀ w, stableWords f (initSeg β m ++ w) = true) :
    f β = f (padWord (initSeg β m).dropLast) := by
  have step : ∀ k, f (padWord (initSeg β (m + k))) = f (padWord (initSeg β m).dropLast) := by
    intro k
    induction k with
    | zero => have := hm []; simp [stableWords] at this; simpa using this
    | succ k ih =>
      obtain ⟨w, hw⟩ := initSeg_split β m (k + 1)
      have h1 := hm w
      rw [← hw] at h1
      simp only [stableWords, decide_eq_true_eq] at h1
      rw [show m + (k + 1) = (m + k) + 1 by omega] at h1 ⊢
      rw [h1, dropLast_initSeg_succ]; exact ih
  obtain ⟨n, hn⟩ := hf β
  have := hn (padWord (initSeg β (m + n))) fun i hi => padWord_initSeg β (by omega)
  rw [← this]; exact step n

/-- **FAN_c implies UC for Boolean tests.** Proof contributed by an AI-assisted adversarial review
of this module (Claude), disclosed. The literature lists the two as equivalent (Diener,
Proposition 3.4.1, item 7, page 65); the converse is not proved here (see the module note). -/
theorem ucBool_of_fanC (h : FanC) : UCBool := by
  intro f hf
  have hbar : ∀ a : Nat → Bool, ∃ n, ∀ w : List Bool, stableWords f (initSeg a n ++ w) = true := by
    intro a
    obtain ⟨n, hn⟩ := hf a
    refine ⟨n + 1, fun w => ?_⟩
    simp only [stableWords, decide_eq_true_eq]
    have e1 := hn (padWord (initSeg a (n + 1) ++ w)) fun i hi =>
      padWord_append_initSeg a (n + 1) w (by omega)
    have hdl : (initSeg a (n + 1) ++ w).dropLast = initSeg a n ++ (a n :: w).dropLast := by
      rw [initSeg_succ, List.append_assoc]
      cases w with
      | nil => simp
      | cons x w => simp [List.dropLast_append_of_ne_nil]
    have e2 := hn (padWord (initSeg a (n + 1) ++ w).dropLast) fun i hi => by
      rw [hdl]; exact padWord_append_initSeg a n _ hi
    rw [e1, e2]
  obtain ⟨N, hN⟩ := h (stableWords f) hbar
  refine ⟨N, fun a b hab => ?_⟩
  obtain ⟨n, hnN, hw⟩ := hN a
  have hs : initSeg b n = initSeg a n :=
    initSeg_congr fun i hi => (hab i (Nat.lt_of_lt_of_le hi hnN)).symm
  have ha := eq_of_mem_stableWords_cbar f hf a n hw
  have hb := eq_of_mem_stableWords_cbar f hf b n (by rw [hs]; exact hw)
  rw [ha, hb, hs]

/-! ## UC for ℕ-valued tests

This section and the next are adapted from the ZeroParadox probe named in the module note,
except `ucBool_of_ucNat` and `ucBool_iff_ucNat`, which are new here. -/

/-- An ℕ-valued test on Cantor space is **pointwise continuous**. -/
def CantorPointwiseContinuousNat (f : (Nat → Bool) → Nat) : Prop :=
  ∀ a : Nat → Bool, ∃ n, ∀ b : Nat → Bool, (∀ i, i < n → b i = a i) → f b = f a

/-- An ℕ-valued test on Cantor space is **uniformly continuous**. -/
def CantorUniformlyContinuousNat (f : (Nat → Bool) → Nat) : Prop :=
  ∃ N, ∀ a b : Nat → Bool, (∀ i, i < N → a i = b i) → f a = f b

/-- **UC for ℕ-valued tests**: every pointwise continuous `f : 2^ℕ → ℕ` is uniformly continuous.
Diener, arXiv:1804.05495v3, Proposition 3.4.1, item 6, page 65. Equivalent to `UCBool`
(`ucBool_iff_ucNat`). -/
def UCNat : Prop :=
  ∀ f : (Nat → Bool) → Nat, CantorPointwiseContinuousNat f → CantorUniformlyContinuousNat f

/-- The even-indexed entries of a sequence. -/
def cantorEvens (a : Nat → Bool) : Nat → Bool := fun i => a (2 * i)

/-- The odd-indexed entries of a sequence. -/
def cantorOdds (a : Nat → Bool) : Nat → Bool := fun i => a (2 * i + 1)

/-- Two sequences interleaved: `a` at even indices, `b` at odd ones. -/
def cantorInterleave (a b : Nat → Bool) : Nat → Bool := fun k => if k % 2 = 0 then a (k / 2) else b (k / 2)

theorem cantorEvens_interleave (a b : Nat → Bool) : cantorEvens (cantorInterleave a b) = a := by
  funext i
  simp only [cantorEvens, cantorInterleave]
  split
  · congr 1; omega
  · omega

theorem cantorOdds_interleave (a b : Nat → Bool) : cantorOdds (cantorInterleave a b) = b := by
  funext i
  simp only [cantorOdds, cantorInterleave]
  split
  · omega
  · congr 1; omega

/-- **UC for Boolean tests gives UC for ℕ-valued tests**, by the even/odd coding of Diener's
proof that Proposition 3.4.1, item 7, implies item 5 (page 66), specialised from `2^ℕ → ℕ^ℕ` to
`2^ℕ → ℕ`: `f` is uniformly continuous if the Boolean test "`f` agrees on the even and the odd
entries" is. -/
theorem ucNat_of_ucBool (hU : UCBool) : UCNat := by
  intro f hf
  let g : (Nat → Bool) → Bool := fun a => decide (f (cantorEvens a) = f (cantorOdds a))
  have hg : CantorPointwiseContinuous g := by
    intro a
    obtain ⟨n1, h1⟩ := hf (cantorEvens a)
    obtain ⟨n2, h2⟩ := hf (cantorOdds a)
    refine ⟨2 * (n1 + n2) + 2, fun v hv => ?_⟩
    have e1 : f (cantorEvens v) = f (cantorEvens a) := h1 _ fun i hi => hv _ (by omega)
    have e2 : f (cantorOdds v) = f (cantorOdds a) := h2 _ fun i hi => hv _ (by omega)
    simp only [g, e1, e2]
  obtain ⟨N, hN⟩ := hU g hg
  refine ⟨N, fun a b hab => ?_⟩
  have hagree : ∀ i, i < N → cantorInterleave a b i = cantorInterleave a a i := by
    intro i hi
    simp only [cantorInterleave]
    split
    · rfl
    · exact (hab (i / 2) (by omega)).symm
  have e := hN _ _ hagree
  have hta : g (cantorInterleave a a) = true := by
    simp only [g, cantorEvens_interleave, cantorOdds_interleave, decide_eq_true_eq]
  rw [← e] at hta
  simpa only [g, cantorEvens_interleave, cantorOdds_interleave, decide_eq_true_eq] using hta

/-- **UC for ℕ-valued tests gives UC for Boolean tests**: read a Boolean test as `0`/`1`. -/
theorem ucBool_of_ucNat (hU : UCNat) : UCBool := by
  intro f hf
  have hg : CantorPointwiseContinuousNat fun a => (f a).toNat := by
    intro a
    obtain ⟨n, hn⟩ := hf a
    exact ⟨n, fun b hb => by show (f b).toNat = (f a).toNat; rw [hn b hb]⟩
  obtain ⟨N, hN⟩ := hU _ hg
  refine ⟨N, fun a b hab => ?_⟩
  have e : (f a).toNat = (f b).toNat := hN a b hab
  cases ha : f a <;> cases hb : f b <;> rw [ha, hb] at e <;> first | rfl | cases e

/-- **UC for Boolean tests is UC for ℕ-valued tests** (Diener, Proposition 3.4.1, items 6 and 7). -/
theorem ucBool_iff_ucNat : UCBool ↔ UCNat := ⟨ucNat_of_ucBool, ucBool_of_ucNat⟩

/-! ## UC for Boolean tests and unique choice give FAN_c

Diener's route from boundedness of pointwise continuous `f : 2^ℕ → ℕ` to FAN_c (Proposition 3.4.2,
page 66) reads, along each sequence, the stage of the last word outside the decidable set `C`.
`LastFail` takes the stage after it (`0` when there is none), which exists and is unique on a
c-bar (`lastFail_existsUnique`), with no choice; making it a function needs unique choice from Cantor space to ℕ (`UniqueChoiceCN`), taken here as a
hypothesis. -/

/-- **Unique choice from Cantor space to ℕ.** A relation with exactly one value at every sequence
is the graph of a function. Not a principle of the tool: it appears only as a hypothesis. -/
def UniqueChoiceCN : Prop :=
  ∀ R : (Nat → Bool) → Nat → Prop, (∀ a, ∃ n, R a n ∧ ∀ n', R a n' → n' = n) →
    ∃ m : (Nat → Bool) → Nat, ∀ a, R a (m a)

/-- Unique choice gives `UniqueChoiceCN`, its instance from Cantor space to `Nat`. -/
theorem uniqueChoiceCN_of_uniqueChoice (h : UniqueChoice) : UniqueChoiceCN :=
  fun R hR => h _ _ R hR

theorem initSeg_split_le (a : Nat → Bool) {n k : Nat} (h : n ≤ k) :
    initSeg a k = initSeg a n ++ (initSeg a k).drop n := by
  conv => lhs; rw [← List.take_append_drop n (initSeg a k)]
  rw [initSeg_take a h]

theorem initSeg_padWord_self (u : List Bool) : initSeg (padWord u) u.length = u := by
  apply List.ext_getElem (by rw [initSeg_length])
  intro i h1 h2
  simp [initSeg, padWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Every function on the words of one length `N` is bounded. -/
theorem exists_bound_of_length (N : Nat) :
    ∀ h : List Bool → Nat, ∃ K, ∀ u : List Bool, u.length = N → h u ≤ K := by
  induction N with
  | zero => intro h; exact ⟨h [], fun u hu => by rw [List.length_eq_zero_iff.1 hu]; exact Nat.le_refl _⟩
  | succ N ih =>
    intro h
    obtain ⟨K, hK⟩ := ih fun u => max (h (false :: u)) (h (true :: u))
    refine ⟨K, fun u hu => ?_⟩
    cases u with
    | nil => cases hu
    | cons b u =>
      have := hK u (by simpa using hu)
      cases b
      · exact Nat.le_trans (Nat.le_max_left _ _) this
      · exact Nat.le_trans (Nat.le_max_right _ _) this

/-- `m` is the stage after the last word of `a` outside `C` (`0` if there is none): `C` holds at
every stage from `m` on, and fails at stage `m - 1` when `m > 0`. -/
def LastFail (C : List Bool → Bool) (a : Nat → Bool) (m : Nat) : Prop :=
  (∀ k, m ≤ k → C (initSeg a k) = true) ∧ ∀ k, k + 1 = m → C (initSeg a k) = false

theorem lastFail_unique {C : List Bool → Bool} {a : Nat → Bool} {m m' : Nat}
    (h : LastFail C a m) (h' : LastFail C a m') : m' = m := by
  rcases Nat.lt_trichotomy m' m with hl | he | hg
  · have := h'.1 (m - 1) (by omega)
    rw [h.2 (m - 1) (by omega)] at this; cases this
  · exact he
  · have := h.1 (m' - 1) (by omega)
    rw [h'.2 (m' - 1) (by omega)] at this; cases this

/-- If `C` holds along `a` at every stage from `n` on, `a` has a last failure. -/
theorem lastFail_exists (C : List Bool → Bool) (a : Nat → Bool) :
    ∀ n, (∀ k, n ≤ k → C (initSeg a k) = true) → ∃ m, LastFail C a m := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, h, fun k hk => absurd hk (by omega)⟩
  | succ n ih =>
    intro h
    cases hc : C (initSeg a n) with
    | true =>
      exact ih fun k hk => by
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact hc
        · exact h k hlt
    | false => exact ⟨n + 1, h, fun k hk => by rw [show k = n by omega]; exact hc⟩

/-- On a c-bar, every sequence has exactly one last failure. -/
theorem lastFail_existsUnique (C : List Bool → Bool)
    (hbar : ∀ a : Nat → Bool, ∃ n, ∀ w : List Bool, C (initSeg a n ++ w) = true) (a : Nat → Bool) :
    ∃ m, LastFail C a m ∧ ∀ m', LastFail C a m' → m' = m := by
  obtain ⟨n, hn⟩ := hbar a
  obtain ⟨m, hm⟩ := lastFail_exists C a n fun k hk => by
    rw [initSeg_split_le a hk]; exact hn _
  exact ⟨m, hm, fun _ h' => lastFail_unique hm h'⟩

/-- `UCNat` and a last-failure function make a c-bar uniform. -/
theorem fanC_bound_of_ucNat_of_lastFail (hU : UCNat) (C : List Bool → Bool)
    (hbar : ∀ a : Nat → Bool, ∃ n, ∀ w : List Bool, C (initSeg a n ++ w) = true)
    (m : (Nat → Bool) → Nat) (hm : ∀ a, LastFail C a (m a)) :
    ∃ N, ∀ a : Nat → Bool, ∃ n, n ≤ N ∧ ∀ w : List Bool, C (initSeg a n ++ w) = true := by
  have hcont : CantorPointwiseContinuousNat m := by
    intro a
    obtain ⟨n0, hn0⟩ := hbar a
    refine ⟨max n0 (m a), fun v hv => ?_⟩
    have hpre : ∀ k, k ≤ max n0 (m a) → initSeg v k = initSeg a k := fun k hk =>
      initSeg_congr fun i hi => hv i (by omega)
    have hL : LastFail C v (m a) := by
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rcases Nat.lt_or_ge k (max n0 (m a)) with hlt | hge
        · rw [hpre k (Nat.le_of_lt hlt)]; exact (hm a).1 k hk
        · rw [initSeg_split_le v (show n0 ≤ k by omega), hpre n0 (Nat.le_max_left _ _)]
          exact hn0 _
      · rw [hpre k (by omega)]; exact (hm a).2 k hk
    exact lastFail_unique hL (hm v)
  obtain ⟨M, hM⟩ := hU m hcont
  obtain ⟨K, hK⟩ := exists_bound_of_length M fun u => m (padWord u)
  have hmK : ∀ a, m a ≤ K := fun a => by
    rw [hM a (padWord (initSeg a M)) fun i hi => (padWord_initSeg a hi).symm]
    exact hK _ (initSeg_length a M)
  refine ⟨K, fun a => ⟨K, Nat.le_refl K, fun w => ?_⟩⟩
  have hlen : K ≤ (initSeg a K ++ w).length := by
    rw [List.length_append, initSeg_length]; omega
  have := (hm (padWord (initSeg a K ++ w))).1 _ (Nat.le_trans (hmK _) hlen)
  rw [initSeg_padWord_self] at this
  exact this

/-- **UC for Boolean tests and unique choice from Cantor space to ℕ give FAN_c.** Without the
unique-choice hypothesis, `UCBool → FanC` is not proved here (see the module note). -/
theorem fanC_of_ucBool_of_uniqueChoice (hU : UCBool) (hAC : UniqueChoiceCN) : FanC := by
  intro C hbar
  obtain ⟨m, hm⟩ := hAC (LastFail C) (lastFail_existsUnique C hbar)
  exact fanC_bound_of_ucNat_of_lastFail (ucNat_of_ucBool hU) C hbar m hm

/-- **Under unique choice from Cantor space to ℕ, FAN_c is UC for Boolean tests.** -/
theorem fanC_iff_ucBool_of_uniqueChoice (hAC : UniqueChoiceCN) : FanC ↔ UCBool :=
  ⟨ucBool_of_fanC, fun hU => fanC_of_ucBool_of_uniqueChoice hU hAC⟩

end LeanMindMap
