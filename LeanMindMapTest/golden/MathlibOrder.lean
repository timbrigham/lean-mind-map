import Mathlib
import LeanMindMap
-- ARROWS (run-slice.ps1 inserts one import per file in arrows/ here)

/-! Golden-master driver for the `Mathlib.Order` slice. Not part of the library build (nothing
imports it): `run-slice.ps1` compiles the contributed arrows, then this driver, against a Mathlib
build, and diffs the report it writes against `MathlibOrder.golden`. -/

-- the golden slice is always instantiated in full, whatever its size (mindmap.instantiateMinedMax)
set_option mindmap.instantiateMinedMax 0 in
set_option mindmap.maxNodes 2000 in
#mindmap_slice Mathlib.Order LeanMindMapArrows to "slice-MathlibOrder.out"
