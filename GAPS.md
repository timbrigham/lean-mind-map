# Gaps: entries not yet in this repository

As of 2026-12-22. A contribution can be as small as one citation with its exact location, or a
short Lean proof. See [CONTRIBUTING.md](CONTRIBUTING.md).

"No entry yet" means only that this repository records neither a proved implication nor a cited
non-implication for the pair. It does not mean the question is open in the literature: some of
these may well be standard results that nobody has entered yet, and pointing to a source for
one is the easiest first contribution.

## The principles

The counts below cover ten of the principles stated in `LeanMindMap/Principles.lean`: LEM, WLEM,
LPO, WLPO, LLPO, MP (Markov's principle), FAN_D (the decidable fan theorem, Diener's FAN_Δ, with a
Bool-valued bar), BI_D (decidable bar induction), ACC (countable choice) and DC (dependent choice).
LEM and WLEM quantify over propositions; LPO, WLPO, LLPO, MP and FAN_D over `Nat → Bool`; BI_D over
`Nat → Nat` (Baire space); ACC and DC over types in `Type`.

Of the 90 ordered pairs, 34 have an entry: 13 proved implications (some composed from shorter
ones), 19 non-implications that are cited or follow from cited ones, and 2 non-implications that
hold only under a stated condition. 56 have no entry yet.

A non-implication follows from a cited one by two rules over the proved implications. R1: if
X → Y is proved and X does not imply Z, then Y does not imply Z. R2: if X does not imply Z and
W → Z is proved, then X does not imply W. So one citation often settles several pairs.

## LEM, WLEM and the omniscience principles

Every ordered pair among these six has a proved implication or an unconditional entry. The last
four gaps (LPO, WLPO and LLPO against WLEM, and LLPO against WLPO) were closed from Hendtlass and
Lubarsky, *Separating fragments of WLEM, LPO, and MP*, J. Symbolic Logic 81 (2016): "LPO does not
imply WLEM" (Theorem 4.1), which by R1 also settles WLPO and LLPO against WLEM, and "LLPO does not
imply WLPO" (Theorem 6.1).

"WLEM does not imply MP" is cited from the same paper (Theorem 5.1 and its Model 6) and is
unconditional, so by R1 "WLPO does not imply MP" and "LLPO does not imply MP" are too. An older
entry for "WLPO does not imply MP" rests on one inference in its source that has not been checked
independently. It stays conditional, and nothing depends on it.

## The fan theorem and bar induction

BI_D → FAN_D is proved (`fanD_of_barInductionD` in `LeanMindMap/Arrows.lean`). Otherwise FAN_D
and BI_D have no entry with any other of the ten principles counted above, except two conditional
ones: "MP does not imply FAN_D", which needs unique choice to carry over to the Bool-valued bar
used here (`separations/cf69c683fdb8a6ef.json`), and "MP does not imply BI_D", which follows from
it by R2 and carries the same condition. That leaves 31 pairs.

FAN_C is not one of those ten. It has two entries with FAN_D: FAN_C → FAN_D is proved
(`fanD_of_fanC` in `LeanMindMap/Fan.lean`), and "FAN_D does not imply FAN_C" is cited, on a unique
choice condition (`separations/a245245f9c962609.json`).

The relations between FAN_C and `UCBool` (in `LeanMindMap/Fan.lean`, not in the counts
above) have one gap with a known shape: `UCBool → FAN_C`. It is proved given unique choice from
Cantor space to ℕ (`UniqueChoiceCN`, in `fanC_of_ucBool_of_uniqueChoice`), which is a different
condition from the unique choice for Bool-valued sets of words that the separations above carry. A proof over the
tool's base (`propext`, `Quot.sound`) without that hypothesis, or a result showing that over
Lean's type theory it cannot be dropped, would settle whether `UCBool` has the exact principle
FAN_C.

## Choice

DC → ACC is proved. No entry yet for ACC and DC (does countable choice give dependent choice?),
nor for any pair between ACC or DC and the six principles above: 25 pairs in all. A
non-implication whose conclusion is ACC ("X does not imply ACC") has to come from a base theory
without countable choice: over a base that includes it, ACC holds and every principle implies it.

## Principles not yet stated

The notes of `separations/388db93fe31f7299.json` use two forms of Markov's principle: WMP (weak
Markov's principle) and MP∨. MP∨ is now stated (`MPOr`, with LLPO → MP∨ and MP → MP∨ proved);
WMP is not, and stating it, with arrows to and from MP, is open work.

## Unique choice and choice on `Bool`

Not in the counts above: unique choice (AC!), unique choice into `Bool` (AC!_Bool), choice
on `Bool` (AC_Bool) and MP∨. Proved: AC! → AC!_Bool, AC_Bool → LEM (Diaconescu's argument),
AC_Bool → AC!_Bool, and LEM together with AC!_Bool → AC_Bool, so AC_Bool is exactly LEM and
AC!_Bool together. The same shape for Boolean comprehension was proved earlier, in
dbccpage/omega_codex (`priorart/2b37de4fd3693843.json`). AC! also gives `UniqueChoiceCN` (`LeanMindMap/Fan.lean`), so
`fanC_of_ucBool_of_uniqueChoice` reads as "UCBool → FAN_C given AC!".

No entry yet between AC! or AC!_Bool and any logical principle, in either direction. In
particular, whether LEM gives AC!_Bool over the tool's base (`propext`, `Quot.sound`) is not
settled here: a proof would make AC_Bool equivalent to LEM, and a model of Lean's type theory
with LEM and without unique choice into `Bool` would show the two are separate.

## Library statements

The arrows in `arrows/` cover statements from Mathlib, most of them from its order theory and a
few from its basic logic and sets. Mathlib proves its theorems classically, so a statement that
implies excluded middle by a short argument gets a null floor until that argument is a
declaration in scope, usually an arrow in `arrows/`. A Mathlib statement that you know implies a
principle without choice is a candidate. For the shape of such results outside Mathlib, see
`LeanMindMap/Examples/CReal.lean`: trichotomy of the reals is equivalent to LPO, decidable
equality to WLPO, the sign split to LLPO, and "nonzero implies apart" to MP.

## The tool itself

The README's "Limits" section lists what the search cannot do yet, for example use theorems
whose hypotheses depend on earlier binders, or match two equivalent statements that are not
definitionally equal without a proved bridge.

## Keeping this list current

This list is written by hand. To recompute the pairs, run `#mindmap_graph_json` after
`import LeanMindMap` in a scratch file in this repository, and compare its `arrows` with its
`separations`. A pull request that adds an entry may update this file too, but it does not have
to.
