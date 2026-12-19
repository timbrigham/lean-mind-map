import LeanMindMap
import LeanMindMapTest.Regressions

/-!
# A second cache job for the same module, under a tiny per-step budget

Mining under `mindmap.matchHeartbeats 1` exhausts the budget on some theorems. A price under the
same budget must read this entry (not `LeanMindMapTest.CacheJob`'s, whose key differs) and count
the exhaustions as live mining would. `LeanMindMapTest.CacheUse` checks both.
-/

set_option mindmap.matchHeartbeats 1 in
#mindmap_cache_mine LeanMindMapTest.Regressions
