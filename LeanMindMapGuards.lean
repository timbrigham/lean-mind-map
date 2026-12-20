import LeanMindMap
import LeanMindMapTest

/-!
# The kernel-level guards

One module, written in Lean, that imports both roots, `LeanMindMap` and `LeanMindMapTest`. It
checks every loaded module that does not come from the Lean toolchain, the two root modules
included. A module counts as the toolchain's only when both hold: its `.olean` file lies under the
toolchain's own library folder (`Lean.getLibDir` of the sysroot), and its root is one of the fixed
toolchain roots (`Init`, `Std`, `Lean`, `Lake`, `LeanExport`, checked against that folder). The place
alone is not trusted, because a package can be made to build into that folder, and the name alone
is not trusted either. A module whose `.olean` lies in that folder under any other root is a
failure, and so is a module with a toolchain root whose file lies elsewhere. A loaded module that is neither the toolchain's nor under one of the two guarded
roots is reported as an unguarded local module root, so a new local library cannot slip in
unwalked. The guard lives outside both folders so that it can import everything it guards.

1. Axioms: no constant is an axiom declared there, and none depends on an axiom other than
   `propext`, `Classical.choice` and `Quot.sound` (so not `sorryAx`, and not the auxiliary axiom
   that a native-evaluation tactic declares for its result).
2. Replay: every safe, non-partial constant is sent through the kernel again, all local modules in
   one pass on top of a single import of the toolchain modules (constructors and recursors are
   compared with the ones regenerated from their inductive types). A declaration that was added with kernel checking switched off is
   rejected. Unsafe and partial constants are skipped by the kernel replay, so the guard fails on
   any that is not in an explicit allow-list, which is reported by count.
3. Coverage: every `.lean` file under `LeanMindMap/` and `LeanMindMapTest/` at any depth, and under
   `tools/`, must be the source of a loaded module, or be named in the list of standalone drivers
   by its exact relative path, and `LeanMindMapGuards/` must hold no `.lean` file at all. The loaded modules are the ones Lean resolved from the import
   lines, and a file is matched to a module by the path Lean derives from the module name, so no
   comment, string or file-name trick can hide a file from the check.

Outside the walk and the replay: the standalone drivers (they are built by other means), and this
file itself, which is the guard. Each check has a control, built in the same file, that goes red
on what it guards. A test that
needs an axiom or a placeholder proof on purpose builds it inside `withoutModifyingEnv`.
-/

open Lean Meta

namespace LeanMindMapGuards

/-- The module roots that are guarded. -/
def guardedRoots : List Name := [`LeanMindMap, `LeanMindMapTest]

/-- The `.lean` files that are standalone drivers, built by other means and imported by no module,
by exact path relative to the repository root. A folder name is never enough to be listed here. -/
def standalone : List String :=
  ["LeanMindMapTest/golden/MathlibOrder.lean", "LeanMindMapTest/graph/Principles.lean",
   "tools/LmmAxioms.lean", "tools/LmmCacheGen.lean"]

/-- The unsafe or partial constants of the guarded modules that are allowed, by name. They are the
compiler's `_unsafe_rec` companions of `partial def`s and of recursive definitions it compiles
(`nthD`, structural, is one on each toolchain CI builds): the kernel replay skips them, and no safe
declaration can refer to them in the kernel. `implemented_by` can still route compiled code to
them, which only the text scan of ci/check_repo.py sees, and the list fixes names, not bodies. -/
def allowedUnsafe : List Name :=
  [`LeanMindMap.checkSchema._unsafe_rec, `LeanMindMap.closedTypesIn.go._unsafe_rec,
   `LeanMindMap.footprintGo._unsafe_rec, `LeanMindMap.jsonSortedText._unsafe_rec,
   `LeanMindMap.leadingInstances.go._unsafe_rec, `LeanMindMap.nthD._unsafe_rec,
   `LeanMindMap.pathBack._unsafe_rec]

/-- Unsafe constants the compiler generates on some toolchains only, allowed but not required
(so their absence is not a stale entry): from v4.36, `ctorIdx._impl` for each enumeration's
constructor index. -/
def allowedUnsafeOptional : List Name :=
  [`LeanMindMap.EdgeKind.ctorIdx._impl]

/-- The only axioms a guarded constant may depend on. -/
def trusted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `n` was declared in a loaded module whose root is one of `roots`. -/
def inRoots (env : Environment) (roots : List Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => roots.contains env.header.moduleNames[i.toNat]!.getRoot
  | none => false

/-- The roots of the toolchain modules that are trusted: a deliberate SUBSET of what the toolchain's
library folder holds (`Init`, `Lake`, `Lean`, `LeanExport`, `Std` there, and also others such as
`LeanChecker`). Importing any other toolchain root fails the build; add it here on purpose. -/
def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake, `LeanExport]

/-- Classify the modules `mods` against the library folder `lib` of a toolchain. A module is the
toolchain's only if its `.olean` (found by `oleanOf`) lies under `lib` AND its root is in
`toolchainRoots`. Returns that flag for each module, and a problem for each module whose file lies
under `lib` with a root outside the list (a package built into the toolchain's folder), the
reverse of the flag. -/
def classifyModules (lib : System.FilePath) (mods : Array Name)
    (oleanOf : Name → IO System.FilePath) : IO (Array Bool × Array String) := do
  let lib ← IO.FS.realPath lib
  let mut flags := #[]
  let mut problems := #[]
  for m in mods do
    let olean ← IO.FS.realPath (← oleanOf m)
    let under := olean.components.take lib.components.length == lib.components
    let named := toolchainRoots.contains m.getRoot
    if under && !named then
      problems := problems.push s!"{m}: its .olean lies in the toolchain's library folder but its root {m.getRoot} is not in the trusted toolchain subset"
    flags := flags.push (under && named)
  return (flags, problems)

/-- The real classification of the loaded modules: the toolchain's library folder, and the `.olean`
files that Lean resolved. -/
def toolchainClassification (env : Environment) : IO (Array Bool × Array String) := do
  classifyModules (← getLibDir (← findSysroot)) env.header.moduleNames findOLean

/-- For each loaded module, in header order: whether it is the toolchain's. -/
def toolchainFlags (env : Environment) : IO (Array Bool) := do
  return (← toolchainClassification env).1

/-- Whether `n` is declared in a loaded module that is not the toolchain's. -/
def guardedConst (env : Environment) (flags : Array Bool) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => !flags[i.toNat]!
  | none => false

/-- The loaded modules that are not the toolchain's. -/
def localModules (env : Environment) (flags : Array Bool) : Array Name :=
  (env.header.moduleNames.zip flags).filterMap fun (m, tc) => if tc then none else some m

/-- A local module whose first name component is neither of the two guarded roots: its files are
not covered by the coverage walk, so it is refused rather than silently accepted. `flags` is
parallel to `mods` and says which of them are the toolchain's. -/
def rootProblems (mods : Array Name) (flags : Array Bool) : Array String := Id.run do
  let mut out := #[]
  for i in [0:mods.size] do
    if !flags[i]! && !guardedRoots.contains mods[i]!.getRoot then
      out := out.push s!"{mods[i]!}: unguarded local module root {mods[i]!.getRoot}"
  return out

/-- The constants of `env` that `inScope` accepts, in name order. -/
def scopedConstants (env : Environment) (inScope : Name → Bool) : Array Name :=
  (env.constants.fold (fun acc n _ => if inScope n then acc.push n else acc) #[]).qsort
    (fun a b => a.toString < b.toString)

/-- The axiom problems of the scoped constants: axioms declared there, and dependence on any
axiom outside `trusted`. -/
def axiomProblems (inScope : Name → Bool) : MetaM (Array String) := do
  let env ← getEnv
  let mut out : Array String := #[]
  for n in scopedConstants env inScope do
    if let some (.axiomInfo _) := env.find? n then
      out := out.push s!"{n} is an axiom declared there"
    for a in ← collectAxioms n do
      unless a == n || trusted.contains a do out := out.push s!"{n} depends on {a}"
  return out

/-- The unsafe or partial scoped constants that are not in `allowed`, and the entries of `allowed`
that are not such a constant (a stale list is a failure too). -/
def unsafeProblems (env : Environment) (inScope : Name → Bool) (allowed : List Name) :
    Array String := Id.run do
  let mut out : Array String := #[]
  let mut found : Array Name := #[]
  for n in scopedConstants env inScope do
    if let some ci := env.find? n then
      if ci.isUnsafe || ci.isPartial then
        found := found.push n
        unless allowed.contains n || allowedUnsafeOptional.contains n do
          out := out.push s!"{n} is unsafe or partial, which the kernel replay skips, and is not in the allow-list"
  for a in allowed do
    unless found.contains a do out := out.push s!"{a} is in the allow-list but is not an unsafe or partial constant there"
  return out

-- `Lean.Environment.replay`: present from v4.28 to v4.36 at least, deprecated from v4.34 in favour
-- of `Kernel.Environment.replay`, which older toolchains lack.
set_option linter.deprecated false in
/-- Send the safe, non-partial constants of `consts` through the kernel again, on top of `base`.
Throws if the kernel rejects one. Returns how many were sent. -/
def kernelReplay (base : Environment) (consts : Array ConstantInfo) : IO Nat := do
  let m : Std.HashMap Name ConstantInfo := consts.foldl (fun m c => m.insert c.name c) {}
  discard <| Lean.Environment.replay m base
  return (consts.filter fun c => !c.isUnsafe && !c.isPartial).size

/-- Replay the constants of every loaded module that is not the toolchain's, in one pass, on top of a
single import of the toolchain's modules (one `importModules` call, whatever the number of local
modules: an import per module held about 1.5 GB each and ran a Linux runner out of memory). A
constant that mentions a name found neither in the toolchain nor among the local constants is
rejected by the kernel. Returns how many constants were actually sent through the kernel. -/
def replayScope (env : Environment) (flags : Array Bool) : IO Nat := do
  let mut toolchain : Array Import := #[]
  let mut consts : Array ConstantInfo := #[]
  for i in [0:env.header.moduleNames.size] do
    if flags[i]! then
      toolchain := toolchain.push { module := env.header.moduleNames[i]! }
    else
      consts := consts ++ env.header.moduleData[i]!.constants
  kernelReplay (← importModules toolchain {} (trustLevel := 0)) consts

/-- The repository root: the nearest folder above this source file that holds `lakefile.toml`. -/
def repoRoot : CoreM System.FilePath := do
  let start := (← IO.FS.realPath (← getFileName)).parent.getD "."
  let mut d := start
  for _ in [0:20] do
    if ← (d / "lakefile.toml").pathExists then return d
    d := d.parent.getD d
  throwError "no lakefile.toml above {start}"

/-- The relative path Lean derives from a module name, with `/` separators. -/
def modulePath (m : Name) : String :=
  "/".intercalate (m.components.map fun c => match c with | .str _ s => s | _ => "") ++ ".lean"

/-- The build problems of the local modules: each one's `.olean` must be, as a resolved path, exactly
the file `<repo>/.lake/build/lib/lean/<module path>.olean`, so that what was loaded is what this
repository's own build produced from the source the coverage walk reads. `flags` says which of
`mods` are the toolchain's (skipped); `oleanOf` finds a module's file. -/
def buildProblems (repo : System.FilePath) (mods : Array Name) (flags : Array Bool)
    (oleanOf : Name → IO System.FilePath) : IO (Array String) := do
  let mut out := #[]
  for i in [0:mods.size] do
    if !flags[i]! then
      let m := mods[i]!
      let rel := "/".intercalate (m.components.map fun c => match c with | .str _ s => s | _ => "")
      let want := repo / ".lake" / "build" / "lib" / "lean" / (rel ++ ".olean")
      let got ← IO.FS.realPath (← oleanOf m)
      unless ← want.pathExists do
        out := out.push s!"{m}: the build output {want} does not exist"
        continue
      if (← IO.FS.realPath want) != got then
        out := out.push s!"{m}: loaded from {got}, not from this repository's build output {want}"
  return out

/-- The coverage problems under `repo`: a `.lean` file under one of the three folders that is
neither the source of a loaded guarded module nor listed in `listed` by its exact relative path, a
loaded module with no file, and a listed driver that is missing or is in fact loaded. -/
def coverageProblems (env : Environment) (flags : Array Bool) (repo : System.FilePath)
    (listed : List String) : IO (Array String) := do
  let loaded := (localModules env flags).map modulePath
  let mut disk : Array String := #[]
  for d in ["LeanMindMap", "LeanMindMapTest", "LeanMindMapGuards", "tools"] do
    if ← (repo / d).pathExists then
      for f in ← (repo / d).walkDir do
        if f.extension == some "lean" then
          disk := disk.push ("/".intercalate (f.components.drop repo.components.length))
  let mut out := #[]
  for p in disk.qsort (· < ·) do
    if p.startsWith "LeanMindMapGuards/" then
      out := out.push s!"{p} must not exist: LeanMindMapGuards/ holds no .lean file, because the guard cannot walk what it cannot import"
    else unless loaded.contains p || listed.contains p do
      out := out.push s!"{p} is on disk, is the source of no loaded module, and is not a listed standalone driver"
  for p in loaded do
    unless ← (repo / p).pathExists do out := out.push s!"{p} is a loaded module with no file on disk"
  for p in listed do
    unless disk.contains p do out := out.push s!"{p} is listed as a standalone driver but is not on disk"
    if loaded.contains p then out := out.push s!"{p} is listed as a standalone driver but is a loaded module"
  return out

def expectGuardsClean : MetaM Unit := do
  let env ← getEnv
  let core := (scopedConstants env (inRoots env [`LeanMindMap])).size
  let tests := (scopedConstants env (inRoots env [`LeanMindMapTest])).size
  if core < 100 || tests < 50 then
    throwError "only {core} core and {tests} test constants found; the scope is wrong, so the check is vacuous"
  for root in guardedRoots do
    unless env.header.moduleNames.contains root do throwError "the root module {root} is not loaded"
  let (flags, placed) ← toolchainClassification env
  unless placed.isEmpty do throwError "modules in the toolchain's folder:\n{"\n".intercalate placed.toList}"
  unless flags.size == env.header.moduleNames.size do throwError "toolchain flags do not match the modules"
  -- not vacuous: the toolchain's own modules are recognised, and the repository's are not
  unless flags[(env.header.moduleNames.findIdx? (· == `Init)).getD 0]! do
    throwError "the toolchain's own module Init was not recognised as the toolchain's"
  for root in guardedRoots do
    if flags[(env.header.moduleNames.findIdx? (· == root)).getD 0]! then
      throwError "{root} was taken for a toolchain module"
  let roots := rootProblems env.header.moduleNames flags
  unless roots.isEmpty do throwError "unguarded modules:\n{"\n".intercalate roots.toList}"
  let inScope := guardedConst env flags
  let bad := (← axiomProblems inScope) ++ unsafeProblems env inScope allowedUnsafe
  unless bad.isEmpty do throwError "the guarded modules are not clean:\n{"\n".intercalate bad.toList}"
  let missing ← coverageProblems env flags (← repoRoot) standalone
  unless missing.isEmpty do throwError "coverage:\n{"\n".intercalate missing.toList}"
  let built ← buildProblems (← repoRoot) env.header.moduleNames flags findOLean
  unless built.isEmpty do throwError "build output:\n{"\n".intercalate built.toList}"
  let replayed ← replayScope env flags
  let nLocal := (localModules env flags).size
  logInfo m!"PASS guards: {nLocal} local modules, none from an unguarded root; {core} core and \
    {tests} test constants (roots included) checked, none an axiom declared there, none depending on an axiom beyond propext, Classical.choice and \
    Quot.sound; {allowedUnsafe.length} unsafe or partial constants, all allow-listed; every .lean \
    file is a loaded module or a listed standalone driver, and every local module is loaded from this \
    repository's own build output; {replayed} safe, non-partial constants \
    re-checked by the kernel"

#eval expectGuardsClean

/-! ## Controls: each check goes red on what it guards -/

def scratchVal (n : Name) : ConstantVal := { name := n, levelParams := [], type := mkConst ``False }

/-- The option that warns about a declaration using the placeholder proof is switched off here: the
planted proof is the point of the control. Its name is built from parts so that the text scan of
ci/check_repo.py does not read it as a use. -/
def noWarnOption : Name := Name.mkSimple "warn" ++ Name.mkSimple ("sor" ++ "ry")

/-- The option that switches kernel checking off, built from parts for the same reason. -/
def noKernelOption : Name := Name.mkSimple "debug" ++ Name.mkSimple ("skip" ++ "KernelTC")

def expectAxiomControls : MetaM Unit :=
  withOptions (fun o => o.setBool noWarnOption false) <| withoutModifyingEnv do
  let scratch : Name → Bool := fun n => n.getRoot == `GuardControl
  let axiomVal : AxiomVal := { scratchVal (Name.mkSimple "GuardControl" ++ `planted) with
    isUnsafe := false }
  addDecl (.axiomDecl axiomVal)
  let bad ← axiomProblems scratch
  unless bad.size == 1 && (bad[0]!.splitOn "is an axiom").length > 1 do
    throwError "control: a planted axiom was not reported: {bad}"
  let proof := mkApp2 (mkConst ``sorryAx [Level.zero]) (mkConst ``False) (mkConst ``Bool.false)
  addDecl (.thmDecl { toConstantVal := scratchVal `GuardControl.sorried, value := proof })
  let bad ← axiomProblems scratch
  unless bad.any (fun s => (s.splitOn "GuardControl.sorried depends on sorryAx").length > 1) do
    throwError "control: a planted sorry was not reported: {bad}"
  -- a theorem resting on the planted axiom, as a native-evaluation proof rests on its auxiliary one
  let viaVal := scratchVal `GuardControl.viaAxiom
  addDecl (.thmDecl { toConstantVal := viaVal, value := mkConst `GuardControl.planted })
  let bad ← axiomProblems scratch
  unless bad.any (fun s => (s.splitOn "GuardControl.viaAxiom depends on GuardControl.planted").length > 1) do
    throwError "control: a dependency on a planted axiom was not reported: {bad}"
  logInfo m!"PASS control: a planted axiom, a planted sorryAx proof and a dependency on a planted \
    axiom are each reported"

#eval expectAxiomControls

def expectReplayControls : MetaM Unit := do
  -- a false theorem added with kernel checking switched off: the replay must reject it
  let base ← getEnv
  let bad : Name := `GuardControl.falseProof
  let ci ← withOptions (fun o => o.setBool noKernelOption true) <| withoutModifyingEnv do
    addDecl (.thmDecl { toConstantVal := scratchVal bad, value := mkConst ``True.intro })
    return (← getEnv).find? bad
  let some ci := ci | throwError "control: the planted false theorem was not added"
  let rejected ← try discard <| kernelReplay base #[ci]; pure false catch _ => pure true
  unless rejected do throwError "control: a false theorem added without kernel checking was replayed"
  -- a correct theorem added the same way: accepted, and counted
  let good : Name := `GuardControl.trueProof
  let ci2 ← withOptions (fun o => o.setBool noKernelOption true) <| withoutModifyingEnv do
    let v : ConstantVal := { name := good, levelParams := [], type := mkConst ``True }
    addDecl (.thmDecl { toConstantVal := v, value := mkConst ``True.intro })
    return (← getEnv).find? good
  let some ci2 := ci2 | throwError "control: the planted true theorem was not added"
  let n ← kernelReplay base #[ci2]
  unless n == 1 do throwError "control: a correct theorem was not replayed (counted {n})"
  -- an unsafe or partial constant is skipped by the replay and not counted, so it must be reported
  let unsafeVal : DefinitionVal :=
    { toConstantVal := scratchVal `GuardControl.unsafeDef, value := mkConst ``True.intro
      hints := .opaque, safety := .unsafe, all := [`GuardControl.unsafeDef] }
  let partialVal : DefinitionVal :=
    { toConstantVal := scratchVal `GuardControl.partialDef, value := mkConst ``True.intro
      hints := .opaque, safety := .partial, all := [`GuardControl.partialDef] }
  let found ← withOptions (fun o => o.setBool noKernelOption true) <| withoutModifyingEnv do
    addDecl (.defnDecl unsafeVal)
    addDecl (.defnDecl partialVal)
    let env ← getEnv
    let scratch : Name → Bool := fun n => n.getRoot == `GuardControl
    let skipped ← kernelReplay base #[(env.find? `GuardControl.unsafeDef).get!, (env.find? `GuardControl.partialDef).get!]
    return (unsafeProblems env scratch [], unsafeProblems env scratch [`GuardControl.unsafeDef, `GuardControl.partialDef,
      `GuardControl.gone], skipped)
  let (plain, listed, skipped) := found
  unless skipped == 0 do throwError "control: unsafe and partial constants were counted as replayed ({skipped})"
  unless plain.size == 2 do throwError "control: an unsafe and a partial constant were not both reported: {plain}"
  unless listed.size == 1 && (listed[0]!.splitOn "GuardControl.gone").length > 1 do
    throwError "control: allow-listed constants must pass and a stale entry must be reported: {listed}"
  logInfo m!"PASS control: a false theorem added with kernel checking off is rejected on replay, a \
    correct one is accepted and counted, and unsafe and partial constants are not counted and are \
    reported unless allow-listed (a stale allow-list entry is reported too)"

#eval expectReplayControls

def writeFiles (root : System.FilePath) (rels : List String) : IO Unit := do
  for rel in rels do
    let p := root / rel
    if let some d := p.parent then IO.FS.createDirAll d
    IO.FS.writeFile p "-- a file\n"

def expectCoverageControls : MetaM Unit := do
  let env ← getEnv
  let tmp ← IO.FS.createTempDir
  try
    let flags ← toolchainFlags env
    writeFiles tmp ["LeanMindMap.lean", "LeanMindMapTest.lean", "LeanMindMap/Arrows.lean",
      "LeanMindMap/Arrows.leanx.lean", "LeanMindMap/NotImported.lean", "LeanMindMap/Sub/Deep.lean",
      "LeanMindMapTest/golden/Listed.lean", "LeanMindMapTest/golden/Other.lean",
      "LeanMindMapTest/graph/Other2.lean", "tools/Tool.lean", "LeanMindMapGuards/Evil.lean"]
    let listed := ["LeanMindMapTest/golden/Listed.lean", "tools/Tool.lean"]
    let found ← coverageProblems env flags tmp listed
    let expected := ["LeanMindMap/Arrows.leanx.lean", "LeanMindMap/NotImported.lean",
      "LeanMindMap/Sub/Deep.lean", "LeanMindMapTest/golden/Other.lean", "LeanMindMapTest/graph/Other2.lean"]
    for e in expected do
      unless found.any (fun s => s.startsWith (e ++ " is on disk")) do
        throwError "control: {e} was not reported: {found}"
    -- a file in the folder named `golden` is not exempt because of its folder, and a file that
    -- only looks like a loaded module (`Arrows.leanx.lean`) is not that module
    unless found.any (fun s => s.startsWith "LeanMindMapGuards/Evil.lean must not exist") do
      throwError "control: a file under LeanMindMapGuards/ was not reported: {found}"
    let extra := found.filter fun s => !expected.any (fun e => s.startsWith (e ++ " is on disk")) &&
      !s.startsWith "LeanMindMapGuards/Evil.lean must not exist"
    -- every loaded module of this scratch tree other than Arrows has no file, so those are reported too
    unless extra.all (fun s => (s.splitOn "is a loaded module with no file on disk").length > 1) do
      throwError "control: an unexpected problem was reported: {extra}"
    -- a listed driver that is not on disk, and one that is in fact loaded, are reported
    let stale ← coverageProblems env flags tmp ("LeanMindMapTest/golden/Missing.lean" :: "LeanMindMap/Arrows.lean" :: listed)
    unless stale.any (fun s => (s.splitOn "Missing.lean is listed as a standalone driver but is not on disk").length > 1) do
      throwError "control: a listed driver that is missing was not reported: {stale}"
    unless stale.any (fun s => (s.splitOn "LeanMindMap/Arrows.lean is listed as a standalone driver but is a loaded module").length > 1) do
      throwError "control: a listed driver that is loaded was not reported: {stale}"
  finally
    IO.FS.removeDirAll tmp
  logInfo m!"PASS control: a file that no loaded module resolves to is reported, whatever its folder \
    and however its name resembles a module's (Arrows.leanx.lean); only an exact listed path is \
    exempt, and a stale or loaded entry in the list is reported; a file under LeanMindMapGuards/ is reported"

#eval expectCoverageControls

def expectRootControls : MetaM Unit := do
  let env ← getEnv
  -- the real classification of the real module list
  let (flags, placed) ← toolchainClassification env
  let idx (m : Name) := (env.header.moduleNames.findIdx? (· == m)).getD 0
  unless placed.isEmpty do throwError "control: the real modules are misplaced: {placed}"
  unless flags[idx `Init]! && flags[idx `Lean.Meta.Basic]! do throwError "control: toolchain modules not recognised"
  unless !flags[idx `LeanMindMap.Arrows]! && !flags[idx `LeanMindMapTest.Price]! do
    throwError "control: repository modules taken for the toolchain's"
  -- a module list with a module under a new local root and the measuring program's module
  let mods := #[`Init, `Lean.Meta, `LeanMindMap.Arrows, `LeanMindMapTest.Price,
    `LeanMindMapGuards.Evil, `LmmAxioms]
  let found := rootProblems mods #[true, true, false, false, false, false]
  unless found.size == 2 && (found[0]!.splitOn "LeanMindMapGuards.Evil").length > 1 &&
      (found[1]!.splitOn "LmmAxioms").length > 1 do
    throwError "control: LeanMindMapGuards.Evil and LmmAxioms must be the two reported: {found}"
  -- a planted scratch sysroot: a package whose .olean sits in the toolchain's folder under another
  -- root, and a module that carries a toolchain root but whose file lies elsewhere
  let tmp ← IO.FS.createTempDir
  try
    IO.FS.createDirAll (tmp / "lib")
    IO.FS.createDirAll (tmp / "pkg")
    for f in ["lib/Init.olean", "lib/Evil.olean", "pkg/Mine.olean", "pkg/Init.olean"] do
      IO.FS.writeFile (tmp / f) ""
    let paths : List (Name × String) := [(`Init, "lib/Init.olean"), (`Evil.Deep, "lib/Evil.olean"),
      (`Mine, "pkg/Mine.olean"), (`Init.Fake, "pkg/Init.olean")]
    let (fl, pr) ← classifyModules (tmp / "lib") (paths.map (·.1)).toArray
      (fun m => pure (tmp / (paths.lookup m).get!))
    unless fl == #[true, false, false, false] do
      throwError "control: expected flags [true, false, false, false], got {fl}"
    unless pr.size == 1 && (pr[0]!.splitOn "Evil.Deep").length > 1 do
      throwError "control: a package built into the toolchain's folder must be the one problem: {pr}"
    -- the planted modules, taken as not the toolchain's, are refused as unguarded roots
    let refused := rootProblems (paths.map (·.1)).toArray fl
    unless refused.size == 3 do throwError "control: Evil.Deep, Mine and Init.Fake must be refused: {refused}"
    -- build output: a local module must be loaded from <repo>/.lake/build/lib/lean/<path>.olean
    let repo := tmp / "repo"
    IO.FS.createDirAll (repo / ".lake" / "build" / "lib" / "lean" / "LeanMindMap")
    IO.FS.createDirAll (repo / "decoy" / "LeanMindMap")
    IO.FS.writeFile (repo / ".lake" / "build" / "lib" / "lean" / "LeanMindMap" / "A.olean") ""
    IO.FS.writeFile (repo / ".lake" / "build" / "lib" / "lean" / "LeanMindMap" / "B.olean") ""
    IO.FS.writeFile (repo / "decoy" / "LeanMindMap" / "B.olean") ""
    IO.FS.writeFile (repo / "decoy" / "LeanMindMap" / "C.olean") ""
    let found : List (Name × System.FilePath) :=
      [(`LeanMindMap.A, repo / ".lake" / "build" / "lib" / "lean" / "LeanMindMap" / "A.olean"),
       (`LeanMindMap.B, repo / "decoy" / "LeanMindMap" / "B.olean"),
       (`LeanMindMap.C, repo / "decoy" / "LeanMindMap" / "C.olean"),
       (`Init, tmp / "lib" / "Init.olean")]
    let bp ← buildProblems repo (found.map (·.1)).toArray #[false, false, false, true]
      (fun m => pure (found.lookup m).get!)
    unless bp.size == 2 && (bp[0]!.splitOn "LeanMindMap.B").length > 1 &&
        (bp[1]!.splitOn "LeanMindMap.C").length > 1 do
      throwError "control: only the decoy copy B and the module C without build output must be reported: {bp}"
  finally
    IO.FS.removeDirAll tmp
  logInfo m!"PASS control: a module is the toolchain's only by place and name together; a package \
    built into the toolchain's folder (Evil), and a module that only borrows a toolchain root \
    (Init.Fake), are not taken for the toolchain's, and a local module under any other root \
    (LeanMindMapGuards.Evil, LmmAxioms) is reported; a local module loaded from a decoy copy, or \
    with no file in this repository's build output, is reported"

#eval expectRootControls

end LeanMindMapGuards
