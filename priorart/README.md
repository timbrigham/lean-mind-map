# priorart/

Earlier proofs of relations the tool knows about, in formal libraries and in papers: who proved
what, where, and under which license. One JSON file per source, validated against `schema.json`
and named by the first 16 hex digits of the SHA-256 of its bytes.

The folder serves two purposes:

- **Credit.** An arrow or statement in lean-mind-map that was ported from, or follows the
  argument of, an earlier proof names that proof here. The folder starts with the fan family
  (`LeanMindMap/Fan.lean`); the arrows that predate it (`LeanMindMap/Arrows.lean`) have no
  entries yet. `lean_mind_map.relationship` says which:
  `ported` (code copied under the source's license), `argument-followed` (lean-mind-map's own
  proof follows the source's argument), or `cited-only` (nothing taken; the entry records that
  the result exists).
- **Finding prior work before building.** Before proving that some statement implies a
  principle, search this folder for the principle's label (`relation.principles`) to see who
  already proves a relation involving it, and where.

Rules for an entry:

- A formal source is pinned to a full commit id, with the file, the declarations and the
  license. If the commit was not on a public branch when the entry was written, `public` is
  `false`, and the pin must be rechecked before the entry is relied on.
- A paper carries a citation. `read` says whether it was read at source or only as reported in
  another source; a result only reported elsewhere says so.
- `located` gives the declaration and line, or the theorem and page. An entry whose location was
  never read is not accepted.
- `lean_mind_map.status` says whether lean-mind-map proves the relation itself, or only cites it.
- Disclose AI assistance in `submitted_by`.

`schema.json` enforces these rules where a schema can: a formal source must have a repository,
a full commit, the `public` flag, a path, at least one declaration and a license; a paper must
have a citation; `located`, `read` and `submitted_by` must be non-empty, and `read` must start
with "at source" or "as reported in"; principle labels must be built-in ones; an entry marked
`proved` must name a declaration, and a `ported` one a license. Whether the text of an entry is
true is for review.

The price report does not read this folder; `ci/check_content.py` validates it.
