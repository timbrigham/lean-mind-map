import LeanMindMap

/-! Every proved arrow between principles, with its axiom footprint locked by `#guard_msgs`.
None uses `Classical.choice`. -/

open LeanMindMap

/-- info: 'LeanMindMap.wlem_of_lem' does not depend on any axioms -/
#guard_msgs in #print axioms wlem_of_lem
/-- info: 'LeanMindMap.lpo_of_lem' does not depend on any axioms -/
#guard_msgs in #print axioms lpo_of_lem
/-- info: 'LeanMindMap.wlpo_of_lpo' does not depend on any axioms -/
#guard_msgs in #print axioms wlpo_of_lpo
/-- info: 'LeanMindMap.wlpo_of_wlem' does not depend on any axioms -/
#guard_msgs in #print axioms wlpo_of_wlem
/-- info: 'LeanMindMap.llpo_of_wlpo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms llpo_of_wlpo
/-- info: 'LeanMindMap.llpo_of_lpo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms llpo_of_lpo
/-- info: 'LeanMindMap.mp_of_lpo' does not depend on any axioms -/
#guard_msgs in #print axioms mp_of_lpo
/-- info: 'LeanMindMap.mp_of_lem' does not depend on any axioms -/
#guard_msgs in #print axioms mp_of_lem
/-- info: 'LeanMindMap.lpo_of_wlpo_of_mp' does not depend on any axioms -/
#guard_msgs in #print axioms lpo_of_wlpo_of_mp
/-- info: 'LeanMindMap.lpo_iff_wlpo_and_mp' does not depend on any axioms -/
#guard_msgs in #print axioms lpo_iff_wlpo_and_mp
/-- info: 'LeanMindMap.countableChoice_of_dependentChoice' does not depend on any axioms -/
#guard_msgs in #print axioms countableChoice_of_dependentChoice

/-- info: 'LeanMindMap.fanD_of_barInductionD' depends on axioms: [propext] -/
#guard_msgs in #print axioms fanD_of_barInductionD
/-- info: 'LeanMindMap.barInductionD_of_lem_of_dc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms barInductionD_of_lem_of_dc
/-- info: 'LeanMindMap.fanD_of_lem_of_dc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fanD_of_lem_of_dc

-- The fan family (LeanMindMap/Fan.lean).
/-- info: 'LeanMindMap.fanD_of_fanC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fanD_of_fanC
/-- info: 'LeanMindMap.ucDecBarred_of_fanD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ucDecBarred_of_fanD
/-- info: 'LeanMindMap.fanD_of_ucDecBarred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fanD_of_ucDecBarred
/-- info: 'LeanMindMap.fanD_iff_ucDecBarred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fanD_iff_ucDecBarred
/-- info: 'LeanMindMap.ucDecBarred_of_ucBool' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ucDecBarred_of_ucBool
/-- info: 'LeanMindMap.fanD_of_ucBool' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fanD_of_ucBool
/-- info: 'LeanMindMap.ucBool_of_fanC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ucBool_of_fanC
/-- info: 'LeanMindMap.ucNat_of_ucBool' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ucNat_of_ucBool
/-- info: 'LeanMindMap.ucBool_of_ucNat' does not depend on any axioms -/
#guard_msgs in #print axioms ucBool_of_ucNat
/-- info: 'LeanMindMap.ucBool_iff_ucNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ucBool_iff_ucNat
/-- info: 'LeanMindMap.lastFail_existsUnique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lastFail_existsUnique
/-- info: 'LeanMindMap.fanC_of_ucBool_of_uniqueChoice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fanC_of_ucBool_of_uniqueChoice
/-- info: 'LeanMindMap.fanC_iff_ucBool_of_uniqueChoice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fanC_iff_ucBool_of_uniqueChoice
/-- info: 'LeanMindMap.mpOr_of_llpo' does not depend on any axioms -/
#guard_msgs in #print axioms mpOr_of_llpo
/-- info: 'LeanMindMap.mpOr_of_mp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mpOr_of_mp
/-- info: 'LeanMindMap.uniqueChoiceBool_of_uniqueChoice' does not depend on any axioms -/
#guard_msgs in #print axioms uniqueChoiceBool_of_uniqueChoice
/-- info: 'LeanMindMap.uniqueChoiceBool_iff_nonempty' does not depend on any axioms -/
#guard_msgs in #print axioms uniqueChoiceBool_iff_nonempty
/-- info: 'LeanMindMap.lem_of_choiceBool' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lem_of_choiceBool
/-- info: 'LeanMindMap.uniqueChoiceBool_of_choiceBool' does not depend on any axioms -/
#guard_msgs in #print axioms uniqueChoiceBool_of_choiceBool
/-- info: 'LeanMindMap.choiceBool_of_lem_of_uniqueChoiceBool' does not depend on any axioms -/
#guard_msgs in #print axioms choiceBool_of_lem_of_uniqueChoiceBool
/-- info: 'LeanMindMap.choiceBool_iff_lem_and_uniqueChoiceBool' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms choiceBool_iff_lem_and_uniqueChoiceBool
/-- info: 'LeanMindMap.uniqueChoiceCN_of_uniqueChoice' does not depend on any axioms -/
#guard_msgs in #print axioms uniqueChoiceCN_of_uniqueChoice
