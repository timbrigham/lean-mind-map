# arrows/

Contributed implications that need a library the core does not depend on (Mathlib here). One
arrow per file: `<hash>.lean` holds the theorem and its `#print axioms`, and `<hash>.json` holds
its metadata, validated against `arrows/schema.json`: `theorem`, `from_statement`, `from_module`,
`to` (the principle), `axioms`, `source` (usually the miss it resolves), `author` (including
whether an AI drafted it), `tool_version`, `toolchain` and `requires` (the Mathlib commit). The
hash is the first 16 hex digits of the SHA-256 of the `.lean` file, over the bytes as committed
(LF line endings, per `.gitattributes`).

The core arrows between the principles themselves live in `LeanMindMap/Arrows.lean`, which
needs nothing but Lean.

Arrows are not part of `lake build`. `LeanMindMapTest/golden/run-slice.ps1` compiles them
against the Mathlib build it is given (as modules `LeanMindMapArrows.A<hash>`) and imports them
into the slice run, so the golden baseline reflects them.

What CI checks:

- `ci/check_content.py`: each `<hash>.lean` is named by its own hash and has a `<hash>.json`
  whose `hash` field matches, and the reverse; each `.json` validates against the schema.
- All arrows pin the same Mathlib revision in `requires`, or the Mathlib job fails.
- `ci/check_axioms.py` compiles each arrow against that Mathlib and fails it if its
  `#print axioms` reports anything outside `propext` and `Quot.sound` (for example
  `Classical.choice` or `sorryAx`), or reports nothing.

An arrow outside the base axioms would in any case be listed by the price report under "matched
edges NOT used" and skipped, unless `mindmap.allowOutsideBase` is on. Review checks what CI
cannot: that `source`, `author` and the statement match the file.
