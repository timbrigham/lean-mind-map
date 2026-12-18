# misses/

A **miss** is a case where a kernel-checked section of the price report is wrong or incomplete: a
search null where a chain exists, a chain that should not exist, or a bridge that fails to match.
A wrong cited separation, conditional or not, is corrected in `separations/` by pull request
instead; this folder covers the kernel-checked sections.

Report one in an issue (the "A result is wrong or missing" form), or add it by pull request
as one JSON file per miss following `schema.json`. Required: the
statement (fully qualified name) and its module, the environment (toolchain; library commit,
slice and non-default options if any), the report you got, the answer you expected, the evidence
(a Lean proof, preferred, or a located citation) and `submitted_by`, which discloses AI
assistance. When an arrow in `arrows/` fixes the miss, `resolved_by` names it. Each file is named
by the first 16 hex digits of the SHA-256 of its bytes, so two misses on one statement do not
collide; the statement is a field, not the file name.

The tool sends no telemetry. Misses reach this folder only by pull request (the local server's
`contribute` tool only writes the file into your fork; you open the pull request).
