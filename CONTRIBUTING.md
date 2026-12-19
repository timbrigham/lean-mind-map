# Contributing

Lean Mind Map takes a Lean statement and reports which constructive principles it provably
implies and which imply it (LEM, LPO, WLPO, LLPO, Markov's principle and others), with chains
that Lean's kernel has checked. `lake build` builds it and runs its tests; it needs no Mathlib.
For a worked result, see `LeanMindMap/Examples/CReal.lean`: four statements about the reals
come out exactly equivalent to LPO, WLPO, LLPO and MP.

Its answers are only as good as the rules it has: the principles, the implications proved
between statements and principles, and the cited non-implications. Most are not written yet
([GAPS.md](GAPS.md)). Filling them in takes people who know the field.

## The smallest useful contribution

Open an issue. Either of these takes a few minutes, and the second needs no Lean:

- **"This result is wrong or missing."** Something the tool reported, or failed to report.
- **"This pair is known, here is where."** A pair listed in GAPS.md that the literature already
  settles, with the source and its location.

Both go through the issue forms, which ask only for what is needed.

## Larger contributions, by pull request

1. **A cited non-implication** ("P does not imply Q"), in `separations/`
   ([separations/README.md](separations/README.md)). Name the base theory the source works over.
   The report combines a cited non-implication with implications proved in Lean, and a result
   derived that way holds over the entry's base theory only if those implications are valid
   there. The README's section "What a report says" explains this.
2. **An implication from a library statement to a principle**, proved in Lean. Arrows between the
   principles themselves go in `LeanMindMap/Arrows.lean`. Arrows from a Mathlib statement to a
   principle go in `arrows/`, as a `<hash>.lean` file and a `<hash>.json` file
   ([arrows/README.md](arrows/README.md)).
3. **A bridge for your project**, if it states any of the principles in its own words
   ([bridges/README.md](bridges/README.md); [AGENTS.md](AGENTS.md) if an AI agent writes it).
4. **A new principle**, after an issue that agrees its exact Lean statement.
5. **A wrong or missing result**, as a file in `misses/` ([misses/README.md](misses/README.md)),
   if you prefer a pull request to an issue. A wrong cited separation is corrected in
   `separations/` instead.

## How contributions are checked

- **Lean checks the proofs that CI builds.** CI compiles the core and its tests, and compiles
  every arrow in `arrows/` against a pinned Mathlib, failing any arrow whose axioms go beyond
  `propext` and `Quot.sound`. The README's "CI gates" section lists exactly what each job checks.
- **Bridges are not built by CI**, because they need the target project. A bridge's pull request
  should include its `#print axioms` output.
- **No specialist has checked the citations yet.** Each cited entry names the exact page or
  theorem it relies on. The seven entries so far were drafted, and checked against that
  location, by AI instances (Claude); where an entry's notes mention an "independent reviewer"
  or an "independent review", that was a separate AI instance, not a person. The maintainer is
  not a specialist in the field. A check of any entry by someone who is would be among the most
  useful contributions. An entry whose source was not read is not accepted.
- **The maintainer merges**, as the only person with write access.

## AI assistance

This repository was written with an AI coding assistant (Claude), under the maintainer's
direction: every non-merge commit on the main branch so far carries a `Co-Authored-By` trailer
for it, and each cited separation says in its `submitted_by` field that it was drafted with AI.
The Lean results are checked by the kernel whoever wrote them; the citations are not, which is
why they name the exact page or theorem, so that anyone can check them. AI-assisted
contributions are welcome on the same terms: say so in the pull request or issue, and in the
`author` or `submitted_by` field of a JSON entry, naming the tool.

## Practicalities

- Pull requests run CI.
- To run the tool on your own project, add it as a Lake dependency on toolchain
  `leanprover/lean4:v4.35.0`:

  ```toml
  [[require]]
  name = "LeanMindMap"
  git = "https://github.com/timbrigham/lean-mind-map"
  rev = "main"
  ```

  then `import LeanMindMap` and call `#mindmap_price` in a scratch file.
- The tool sends no telemetry. Results reach this repository only through issues and pull
  requests.
- The licence is Apache-2.0 (see [LICENSE](LICENSE), section 5, on contributions).
