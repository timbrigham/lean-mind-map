# scans/

A public record of which repositories have been scanned for statements of the principles in
`LeanMindMap/Principles.lean`, at which commit, and what came of it. The table is
[`INDEX.md`](INDEX.md).

One file per scan: `scans/<hash>.json`, named by the first 16 hex digits of the SHA-256 of its
bytes, validated against `schema.json` by `ci/check_content.py`. Because every scan is its own
file, scans of different repositories can run on separate branches and merge in any order without
conflicts. A rescan at a new commit is a new file; an old record is never edited to a new commit.

## What a record holds

- **The pin:** `repository`, the full `commit`, whether it was `public` when scanned, the
  `toolchain` (for Lean) and the `license`.
- **The scope:** the whole repository, or the paths or modules that were read.
- **What was found:** each candidate statement looked at, its path, the principle it was compared
  with, and the result: `bridged` (a proved iff in `bridges/`), `one-direction-only`,
  `no-counterpart`, `not-proved`, `different-statement` or `catalogued` (a `priorart/` entry).
- **Candidate principles:** statements of principles that `Principles.lean` lacks. A scan only
  proposes them; they are added later, with their sources read, in one integration branch, so
  that parallel scans never edit `Principles.lean`.
- **The scorecard:** new principle nodes, new arrows, and how many ZeroParadox statements changed
  floor when the scan's bridges were added (`null` when not measured).
- **The outcome:** `bridged`, `catalogued`, `nothing-found`, `not-mineable` (not Lean) or
  `blocked` (could not be scanned; the notes say why). The schema holds a record to its outcome:
  `bridged` needs a `found` item that is `bridged`, `bridged` and `catalogued` need at least one
  `found` item, `not-mineable` cannot be a Lean record, and `blocked` needs notes. `scanned_on`
  is the UTC date.

## How a scan is done

For one Lean repository, steps 2 to 5 are `AGENTS.md`'s; step 1 is the pin this record carries:

1. Pin a commit; record its license and toolchain.
2. Find candidate statements by shape, not by name.
3. Prove each bridge as an iff, choice-free (`#print axioms` within `propext`, `Quot.sound`);
   leave out what cannot be proved, and record it under `found`.
4. Run a control that must not bridge.
5. Price through the bridge module, and once without it.

Credit and sources go to `priorart/` as for any other port.

## Refreshing the index

`INDEX.md` is generated; do not edit it by hand:

```
python ci/scan_index.py > scans/INDEX.md
```

Scan branches leave `INDEX.md` alone, so that they do not conflict with one another; it is
regenerated when scans are merged. `python ci/scan_index.py --check` says whether it is current.
