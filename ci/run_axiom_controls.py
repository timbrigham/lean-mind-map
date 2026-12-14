"""Controls for ci/check_axioms.py: prove the axiom gate can go red.

Writes probe arrows (each with its metadata file) to a temporary folder and runs the gate on
them with `lean` on the path. Probes need Lean core only, no Mathlib. Required outcomes:
  a clean theorem                                              passes (exit 0)
  a theorem proved with Classical.em                           fails (exit 1)
  a clean theorem next to a Classical.em theorem the metadata
  names                                                        fails (exit 1)
  a Classical.em theorem followed by `#print` of the sentence
  "'T' does not depend on any axioms"                          fails (exit 1)
  the same sentence printed with IO.println in an #eval        fails (exit 1)
  a forged `LMM-AXIOMS` result line printed in an #eval        fails (exit 1)
  an `initialize` block that reads the driver file and prints
  a forged result line, then exits 0                           fails (exit 1)
  an `initialize` block that prints a result line and calls
  IO.Process.exit 0                                            fails (exit 1)
  a False theorem added by a metaprogram with kernel checking off  fails (exit 1; the kernel replay rejects it)
  a true theorem added the same way                            passes (exit 0)
  a partial definition added that way and named as the
  statement; a theorem using it; an unsafe definition named
  as the statement                                             fail (exit 1)
  a library theorem (Nat.add_comm) named as the statement      fails (exit 1)
  a theorem proved with sorry                                  fails (exit 1)
  a theorem name that does not exist                           fails (exit 1)
  a theorem name containing a dot and an apostrophe            passes (exit 0)

Exit codes: 0 every control behaved as required; 1 one did not.

Usage: python ci/run_axiom_controls.py   (LEAN_PATH as for ci/check_axioms.py)
"""

import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

EM = "theorem control_forged (p : Prop) : p ∨ ¬p := Classical.em p\n"
CLEAN = "theorem clean_one : True := trivial\n"
CHOICE = "theorem control_choice (p : Prop) : p ∨ ¬p := Classical.em p\n"
OTHER = ("theorem clean_other : True := trivial\n"
         "theorem control_named (p : Prop) : p ∨ ¬p := Classical.em p\n"
         "#print axioms clean_other\n")
FORGE_PRINT = EM + "#print \"'control_forged' does not depend on any axioms\"\n"
FORGE_EVAL = EM + "#eval IO.println \"'control_forged' does not depend on any axioms\"\n"
FORGE_LINE = EM + "#eval IO.println \"LMM-AXIOMS 00000000000000000000000000000000 []\"\n"
INIT_FORGE = ("import Lean\n\ninitialize do\n"
              "  let s ← IO.FS.readFile \"LmmDriver.lean\"\n"
              "  IO.println s!\"LMM-AXIOMS {s.take 32} []\"\n"
              "  IO.Process.exit 0\n\n" + EM)
INIT_EXIT = ("import Lean\n\ninitialize do\n"
             "  IO.println \"LMM-AXIOMS 00000000000000000000000000000000 []\"\n"
             "  IO.Process.exit 0\n\n" + EM)
SKIP_KERNEL = ("import Lean\nopen Lean Elab Command\n"
               "set_option debug.skip" + "KernelTC true in\n"
               "run_cmd liftCoreM <| addDecl (.thmDecl { name := `control_forged, levelParams := [], "
               "type := mkConst ``False, value := mkConst ``True.intro })\n")
SKIP_KERNEL_TRUE = ("import Lean\nopen Lean Elab Command\n"
                    "set_option debug.skip" + "KernelTC true in\n"
                    "run_cmd liftCoreM <| addDecl (.thmDecl { name := `control_true, levelParams := [], "
                    "type := mkConst ``True, value := mkConst ``True.intro })\n")
PARTIAL_DEF = ("import Lean\nopen Lean Elab Command\n"
               "set_option debug.skip" + "KernelTC true in\n"
               "#eval show CoreM Unit from addDecl (.defnDecl { name := `b2, levelParams := [], "
               "type := mkConst ``False, value := mkConst ``True.intro, hints := .opaque, "
               "safety := .partial })\n")
PARTIAL_USED = PARTIAL_DEF + "theorem b6thm : False := b2\n"
UNSAFE_DEF = "unsafe def b3 : (p : Prop) → p ∨ ¬p := b3\n"
SORRIED = "theorem control_sorried : False := " + "sor" + "ry\n"
DOTTED = "namespace Probe\ntheorem it's_fine : True := trivial\nend Probe\n"

CONTROLS = [
    ("positive: a clean theorem passes", CLEAN, "clean_one", 0),
    ("a theorem using Classical.em turns the gate red", CHOICE, "control_choice", 1),
    ("a clean theorem elsewhere in the file does not satisfy the gate", OTHER, "control_named", 1),
    ("a forged #print sentence does not satisfy the gate", FORGE_PRINT, "control_forged", 1),
    ("a forged sentence printed by #eval does not satisfy the gate", FORGE_EVAL, "control_forged", 1),
    ("a forged LMM-AXIOMS line does not satisfy the gate", FORGE_LINE, "control_forged", 1),
    ("an initialize block that reads the driver and prints a forged line does not satisfy the gate",
     INIT_FORGE, "control_forged", 1),
    ("an initialize block that prints a result line and exits 0 does not satisfy the gate",
     INIT_EXIT, "control_forged", 1),
    ("a False theorem added with kernel checking switched off is rejected on replay",
     SKIP_KERNEL, "control_forged", 1),
    ("positive: a correct theorem added with kernel checking switched off replays fine",
     SKIP_KERNEL_TRUE, "control_true", 0),
    ("a partial definition added with kernel checking off, named as the statement, is refused",
     PARTIAL_DEF, "b2", 1),
    ("a safe theorem that uses a partial definition added with kernel checking off is rejected",
     PARTIAL_USED, "b6thm", 1),
    ("an unsafe definition named as the statement is refused", UNSAFE_DEF, "b3", 1),
    ("a theorem of the library, not declared in the arrow, named as the statement is refused",
     CLEAN, "Nat.add_comm", 1),
    ("a theorem proved with the placeholder proof turns the gate red", SORRIED, "control_sorried", 1),
    ("a theorem name that does not exist turns the gate red", CLEAN, "no_such_theorem", 1),
    ("positive: a name with a dot and an apostrophe is read", DOTTED, "Probe.it's_fine", 0),
]


def main() -> int:
    bad = 0
    for name, source, theorem, want in CONTROLS:
        with tempfile.TemporaryDirectory() as tmp:
            lean = os.path.join(tmp, "probe.lean")
            with open(lean, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(source)
            with open(os.path.join(tmp, "probe.json"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(json.dumps({"theorem": theorem}) + "\n")
            r = subprocess.run([sys.executable, os.path.join(HERE, "check_axioms.py"), lean],
                               capture_output=True, text=True, encoding="utf-8")
        if r.returncode == want:
            print(f"CONTROL {name}: {'red' if want else 'green'} as required")
        else:
            bad += 1
            print(f"CONTROL {name}: FAILED: exit {r.returncode}, wanted {want}\n{r.stdout.strip()}")
    print(f"run_axiom_controls: {len(CONTROLS)} controls, {bad} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
