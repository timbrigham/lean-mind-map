import LeanMindMap

/-! Graph driver for CI. Not part of the library build (nothing imports it): `run-graph.ps1` runs
it with `lake env lean` from the repository root, so `separations/` resolves, and with
`LEANMINDMAP_GRAPH_OUT` naming the output file. It imports only `LeanMindMap`: no Mathlib.

The file it writes holds the principles, every kernel-checked arrow between them (the witnesses
of its chain and their axioms), the cited separations, and the non-implications derived from them
by R1 and R2, each with its provenance and labelled cited. Keys are sorted and nothing depends on
the clock or the machine, so CI can diff it. -/

open Lean Meta

#eval show MetaM Unit from do
  let some out ← IO.getEnv "LEANMINDMAP_GRAPH_OUT"
    | throwError "LEANMINDMAP_GRAPH_OUT is not set: run LeanMindMapTest/graph/run-graph.ps1"
  LeanMindMap.writePrincipleGraph out
  logInfo m!"wrote the principle graph to {out}"
