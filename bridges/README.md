# bridges/

A **bridge** translates one project's statements of the standard principles into the ones in
`LeanMindMap/Principles.lean`. Projects state excluded middle, LPO, the fan theorem and so on in
their own words; the bridge proves that the two statements are equivalent.

One file per target project: `bridges/<Project>.lean`. It holds iff theorems, one per principle:

```lean
import LeanMindMap
import TheirLib.Logic

namespace LeanMindMapBridge.TheirLib

theorem excludedMiddle_iff : TheirLib.ExcludedMiddle ↔ LeanMindMap.LEM := Iff.rfl

theorem fan_iff : TheirLib.FanTheorem ↔ LeanMindMap.FanD := by
  simp only [TheirLib.FanTheorem, LeanMindMap.FanD, TheirLib.prefix_eq_initSeg]

end LeanMindMapBridge.TheirLib
```

The miner reads each iff as an ordinary edge in both directions, so a chain can pass from the
project's statement to ours and on to the rest of the principle graph. Every chain is still
composed and kernel-checked, so a bridge cannot introduce an unproved step.

A bridge file imports both LeanMindMap and the target project, so it is built inside the target
project, never here. The copy in this folder is the reference. CI does not build it, because it
needs the target project; its pull request should include the `#print axioms` output instead.
How to write one: `AGENTS.md` at the repository root.

`bridges/ZeroParadox.lean` is one worked example of a project bridge, nothing more. Most of its
iffs are `Iff.rfl`; two (`ftd_iff`, `bid_iff`) need a prefix-function agreement lemma. It prints
`#print axioms` for every theorem, and it is built in that project, not by this repository's CI.

When an iff is `Iff.rfl`, the two statements already agree up to unfolding, and the matcher would
have found the match without the bridge. The bridge is still worth writing: it records the
correspondence, and it costs nothing to check.
