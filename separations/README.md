# separations/

Cited **non-implications** between principles: "P does not imply Q over base theory B".

Most separations are proved with models (realizability, topological or sheaf models) and cannot be
proved inside Lean's own theory, so the tool does not derive them. They are recorded here as
citations, one JSON file per separation, validated against `schema.json`.

Rules for an entry:

- Cite the source with its exact location (theorem, section or page). An entry whose source was not
  read is not accepted.
- Name the base theory the source works over. A separation over one base theory does not carry to
  another.
- Disclose AI assistance in `submitted_by`.
- Entries are added by pull request. To suggest one without writing it, open an issue.

The price report reads this folder. `LeanMindMap/Separations.lean` loads every `*.json` file here
except `schema.json` and validates it against the schema; a file that does not parse or validate
stops the command and is named. The report then closes the entries under two sound rules over the
kernel-checked arrows (R1: `X → Y` proved and `X ↛ Z` cited give `Y ↛ Z`; R2: `X ↛ Z` cited and
`W → Z` proved give `X ↛ W`) and prints them as CITED, never as checked. A derived fact that
contradicts a proved arrow stops the command with `CONFLICT`.

- An entry whose separation needs an extra assumption to apply to the principle as stated here
  lists it in `conditions`. Such an entry, and everything derived from it, is reported separately
  and never used unconditionally.
- `notes` records caveats a reader needs, for example a step the source leaves implicit and how
  it was checked.
- The folder is found next to the LeanMindMap package; `set_option mindmap.separationsDir
  "<dir>"` overrides it (a relative path is read from the working directory).
- Each file is named by the first 16 hex digits of the SHA-256 of its bytes.
