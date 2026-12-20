import Lean

/-!
`lmm_axioms <module> <theorem> <nonce>`: print `LMM-AXIOMS <nonce> <json list>`, the axioms the
named theorem depends on.

The module is read from LEAN_PATH as a compiled .olean. The module's code is never run here:
this program does not call `enableInitializersExecution`, and `importModules` is left at its
default of not loading extensions, so an `initialize` block in the module does not execute.
Before the axioms are computed, every constant the module declares is sent through the kernel
again (`Lean.Kernel.Environment.replay`, on top of the module's own imports), so a declaration
that was added with kernel checking switched off is rejected here.
Exit codes: 0 printed the line; 1 the arguments are wrong, the module could not be imported, the
kernel rejected a constant, or the named constant does not exist, is not declared in the module
itself, or is not a theorem (a partial or
unsafe definition is skipped by the replay, so it is never accepted as an arrow's statement).
-/

open Lean

set_option linter.deprecated false in
/-- Replay `consts` through the kernel on top of `base`. `Lean.Environment.replay` exists from
v4.28 to v4.36 at least; from v4.34 it is deprecated in favour of `Kernel.Environment.replay`,
which older toolchains lack. -/
def replayOn (base : Environment) (consts : Std.HashMap Name ConstantInfo) : IO Unit :=
  discard <| Lean.Environment.replay consts base

def main (args : List String) : IO UInt32 := do
  let [modName, thm, nonce] := args
    | IO.eprintln "usage: lmm_axioms <module> <theorem> <nonce>"; return 1
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 0)
  let some idx := env.getModuleIdx? modName.toName
    | IO.eprintln s!"module {modName} is not loaded"; return 1
  let md := env.header.moduleData[idx.toNat]!
  let base ← importModules md.imports {} (trustLevel := 0)
  let consts : Std.HashMap Name ConstantInfo := md.constants.foldl (fun m c => m.insert c.name c) {}
  try replayOn base consts
  catch e =>
    IO.eprintln s!"the kernel rejected a constant of {modName}: {e}"
    return (1 : UInt32)
  let n := thm.toName
  unless env.contains n do
    IO.eprintln s!"no constant named {n}"
    return 1
  unless env.getModuleIdxFor? n == some idx do
    IO.eprintln s!"{n} is not declared in {modName}: the statement must be the arrow's own theorem"
    return 1
  match env.find? n with
  | some (.thmInfo _) => pure ()
  | _ =>
    IO.eprintln s!"{n} is not a theorem: only a theorem is accepted as an arrow's statement"
    return 1
  let ctx : Core.Context := { fileName := "<lmm_axioms>", fileMap := default }
  let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env := env }
  IO.println s!"LMM-AXIOMS {nonce} {(toJson (axs.map Name.toString)).compress}"
  return 0
