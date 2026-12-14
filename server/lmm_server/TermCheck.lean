import Lean

/-!
# Term allow-list for the Lean Mind Map server

The server accepts user input only as a single TERM (a statement type), never as a command.
`#lmm_check_term "<text>"` parses the text with the term parser (the whole input must be one
term), then walks the syntax tree:

* atoms, identifiers and literals pass;
* a node whose kind is on `allowedKinds` passes if its children pass;
* any other node is expanded one macro step and the expansion is checked instead;
* a node that has a term elaborator of its own and is not on the allow-list is REFUSED, even if
  a macro also exists, because elaboration may prefer the elaborator, and elaborators can run
  arbitrary code (`by`, `run_tac`, `unsafe`, custom elaborators);
* a node with neither is refused.

So the default for anything unknown is refusal: a new notation is only accepted when it reduces,
by macros alone, to the core forms below. The check prints one info message holding a JSON
object `{"lmm_check": 1, "ok": …, "reason": …}`.

This file is sent to the REPL as source when the server starts; it is not part of `lake build`.
-/

open Lean Elab Command

namespace LmmServer

/-- Syntax kinds that elaborate without running user code: applications, binders, arrows,
`fun`, sorts, parentheses, ascriptions, holes, anonymous constructors and the core operator
elaborators (`binop%` and friends), which only elaborate their arguments. -/
def allowedKinds : List SyntaxNodeKind := [
  nullKind, `Lean.Parser.Term.app, `Lean.Parser.Term.namedArgument, `Lean.Parser.Term.ellipsis,
  `Lean.Parser.Term.paren, `Lean.Parser.Term.typeAscription, `Lean.Parser.Term.tuple,
  `Lean.Parser.Term.arrow, `Lean.Parser.Term.depArrow, `Lean.Parser.Term.forall,
  `Lean.Parser.Term.explicitBinder, `Lean.Parser.Term.implicitBinder,
  `Lean.Parser.Term.strictImplicitBinder, `Lean.Parser.Term.instBinder,
  `Lean.Parser.Term.binderIdent, `Lean.binderIdent, `Lean.Parser.Term.typeSpec,
  `Lean.Parser.Term.optType, `Lean.Parser.Term.binderType,
  `Lean.Parser.Term.fun, `Lean.Parser.Term.basicFun, `Lean.Parser.Term.funBinder,
  `Lean.Parser.Term.type, `Lean.Parser.Term.sort, `Lean.Parser.Term.prop,
  `Lean.Parser.Term.hole, `Lean.Parser.Term.syntheticHole,
  `Lean.Parser.Term.num, `Lean.Parser.Term.str, `Lean.Parser.Term.char, `Lean.Parser.Term.scientific,
  `Lean.Parser.Term.explicit, `Lean.Parser.Term.anonymousCtor, `Lean.Parser.Term.proj,
  `Lean.Parser.Term.binop, `Lean.Parser.Term.binop_lazy, `Lean.Parser.Term.binrel,
  `Lean.Parser.Term.binrel_no_prop, `Lean.Parser.Term.unop, `Lean.Parser.Term.leftact,
  `Lean.Parser.Term.rightact, `Lean.Parser.Term.explicitUniv, `Lean.Parser.Level.num,
  `Lean.Parser.Level.paren, `Lean.Parser.Level.max, `Lean.Parser.Level.imax,
  `Lean.Parser.Level.hole, `Lean.Parser.Level.addLit, `Lean.Parser.Level.ident,
  `Lean.Parser.Term.hygieneInfo, `Lean.Parser.Term.hygienicLParen, `hygieneInfo, `choice,
  `num, `str, `char, `scientific]

/-- Identifier roots refused outright, as the server spec asks: nothing about a statement needs
them, and refusing them keeps `IO` actions out of statement text entirely. -/
def refusedRoots : List Name := [`IO, `EIO, `BaseIO, `unsafeIO, `unsafeBaseIO, `Lean]

partial def check (stx : Syntax) (fuel : Nat) : CommandElabM (Option String) := do
  if fuel == 0 then return some "expansion budget exhausted (term too deep or a macro loop)"
  match stx with
  | .missing => return some "incomplete term"
  | .atom .. => return none
  | .ident _ _ n _ =>
    -- `_root_.IO.x` names `IO.x` too: measured 2026-12-14, the prefix test alone let
    -- `_root_.IO.Process.spawn` elaborate. Strip `_root_` (and macro scopes) before testing.
    let m := (n.eraseMacroScopes).replacePrefix `_root_ .anonymous
    if refusedRoots.any (·.isPrefixOf m) then return some s!"identifier {n} is refused"
    return none
  | .node _ kind args =>
    if allowedKinds.contains kind then
      for a in args do
        if let some r ← check a (fuel - 1) then return some r
      return none
    let env ← getEnv
    if !(Term.termElabAttribute.getEntries env kind).isEmpty then
      return some s!"{kind} has its own elaborator and is not on the allow-list"
    match ← liftMacroM (Macro.expandMacro? stx) with
    | some stx' => check stx' (fuel - 1)
    | none => return some s!"{kind} is neither on the allow-list nor a macro"

/-- Escape a string for a JSON string literal. -/
def jsonStr (s : String) : String := (Json.str s).compress

syntax (name := lmmCheckTerm) "#lmm_check_term " str : command

@[command_elab lmmCheckTerm] def elabLmmCheckTerm : CommandElab := fun stx => do
  let some input := stx[1].isStrLit? | throwError "#lmm_check_term expects a string literal"
  let env ← getEnv
  let reply (ok : Bool) (reason : String) : CommandElabM Unit :=
    logInfo m!"\{\"lmm_check\": 1, \"ok\": {ok}, \"reason\": {jsonStr reason}}"
  match Parser.runParserCategory env `term input "<input>" with
  | .error e => reply false s!"not a single term: {e}"
  | .ok t =>
    match ← check t 512 with
    | none => reply true ""
    | some r => reply false r

/-- Parse and check `input`; the parsed term when it passes, otherwise the refusal reason. -/
def parseChecked (input : String) : CommandElabM (Except String Syntax) := do
  match Parser.runParserCategory (← getEnv) `term input "<input>" with
  | .error e => return .error s!"not a single term: {e}"
  | .ok t =>
    match ← check t 512 with
    | none => return .ok t
    | some r => return .error r

syntax (name := lmmElab) "#lmm_elab " str : command

/-- `#lmm_elab "<text>"`: run the allow-list check, and only if it passes, elaborate the term
and print one JSON object `{"lmm_elab": 1, "ok", "reason", "term", "type", "is_prop"}`. The
check runs inside this command, so no caller can elaborate text the check has not seen. -/
@[command_elab lmmElab] def elabLmmElab : CommandElab := fun stx => do
  let some input := stx[1].isStrLit? | throwError "#lmm_elab expects a string literal"
  let fail (reason : String) : CommandElabM Unit :=
    logInfo m!"\{\"lmm_elab\": 1, \"ok\": false, \"reason\": {jsonStr reason}}"
  match ← parseChecked input with
  | .error r => fail r
  | .ok t =>
    let res ← liftTermElabM do
      try
        let e ← Term.withoutErrToSorry (Term.elabTerm t none)
        Term.synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        if e.hasMVar then return Except.error "the term has unresolved metavariables"
        let ty ← Meta.inferType e
        let isProp ← Meta.isProp e
        return .ok (toString (← Meta.ppExpr e), toString (← Meta.ppExpr ty), isProp)
      catch ex => return .error (← ex.toMessageData.toString)
    match res with
    | .error r => fail r
    | .ok (e, ty, isProp) =>
      logInfo m!"\{\"lmm_elab\": 1, \"ok\": true, \"reason\": \"\", \"term\": {jsonStr e}, \"type\": {jsonStr ty}, \"is_prop\": {isProp}}"

end LmmServer
