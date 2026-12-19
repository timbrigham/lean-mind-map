import LeanMindMap
import LeanMindMapTest.Regressions

/-!
# A cache job, as a user's project would have one

It mines `LeanMindMapTest.Regressions` in full and stores the edges in this module's `.olean`.
`LeanMindMapTest.CacheUse` (same imports) must read them; `LeanMindMapTest.CacheOther` (one more
import) must refuse them.
-/

#mindmap_cache_mine LeanMindMapTest.Regressions
