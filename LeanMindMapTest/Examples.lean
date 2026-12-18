import LeanMindMap
import LeanMindMap.Examples.CReal
import LeanMindMapTest.Price

/-!
# The constructive-reals example

`LeanMindMap/Examples/CReal.lean` states four properties of the reals. Mined from that module
(`in LeanMindMap.Examples`), each must price exactly at its principle, through the example's own
iff: the statements are not definitionally equal to the principles. Without the module in scope
(the default scope leaves out every `LeanMindMap` module but the principles and their arrows), each
must be a search null, which shows that the iff is what the answer rests on. A control that is
provable outright must be a search null either way.
-/

open Lean LeanMindMap.Examples.CReal

namespace LeanMindMapTest

/-- info: 'LeanMindMap.Examples.CReal.lpo_iff_trichotomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lpo_iff_trichotomy
/-- info: 'LeanMindMap.Examples.CReal.wlpo_iff_equal_or_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wlpo_iff_equal_or_not
/-- info: 'LeanMindMap.Examples.CReal.llpo_iff_le_or_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms llpo_iff_le_or_ge
/-- info: 'LeanMindMap.Examples.CReal.mp_iff_apart_of_not_equal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mp_iff_apart_of_not_equal

def examples : Array Name := #[`LeanMindMap.Examples]

#eval expectPrice ``Trichotomy ["LPO"] (prefixes := examples)
#eval expectPrice ``EqualOrNot ["WLPO"] (prefixes := examples)
#eval expectPrice ``LeOrGe ["LLPO"] (prefixes := examples)
#eval expectPrice ``ApartOfNotEqual ["MP"] (prefixes := examples)
#eval expectPrice ``EqualRefl [] (floorNull := true) (prefixes := examples)

-- without the example module in scope: search nulls
#eval expectPrice ``Trichotomy [] (floorNull := true)
#eval expectPrice ``EqualOrNot [] (floorNull := true)
#eval expectPrice ``LeOrGe [] (floorNull := true)
#eval expectPrice ``ApartOfNotEqual [] (floorNull := true)
#eval expectPrice ``EqualRefl [] (floorNull := true)

end LeanMindMapTest
