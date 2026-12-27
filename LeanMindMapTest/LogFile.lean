import LeanMindMap

/-!
# `mindmap.logFile`

The log has a start and an end line for each stage of a price and each row of a table. The report is
the same with and without it. A log that cannot be written, or that is locked by another program,
gives one warning and the same report. Writers that share a log lose no line.
A failed expectation throws, which fails the build.
-/

open Lean Meta LeanMindMap

namespace LeanMindMapTest.LogFile

def withLog {α : Type} (path : String) (x : MetaM α) : MetaM α :=
  withOptions (mindmap.logFile.set · path) x

def priceText : MetaM String := do (← (← priceOf ``WLPO).render).toString
def tableText : MetaM String := do
  return renderTable (← tableOf #[``WLPO, ``MP]) (← getOptions)

/-- The number of `ls` that contain `s`. -/
def count (ls : Array String) (s : String) : Nat := (ls.filter fun l => (l.splitOn s).length > 1).size

/-- Every started line has its end line, with a time. -/
def expectPaired (ls : Array String) (stages : Nat) : MetaM Unit := do
  unless ls.size == 2 * (stages + 1) && count ls "  start  " == stages + 1 &&
      count ls "  done   " == stages + 1 && count ls " ms" == stages + 1 do
    throwError "expected {stages} stages and the command, each started and done:\n{ls}"

run_meta
  IO.FS.withTempFile fun h path => do
    let _ := h
    let plain ← priceText
    let logged ← withLog path.toString priceText
    unless plain == logged do throwError "the log changed the price report"
    let ls ← IO.FS.lines path
    expectPaired ls 10
    unless count ls s!"price {``WLPO} | a. scan + mine" == 2 do throwError "no mining stage: {ls}"
    let plainT ← tableText
    let loggedT ← withLog path.toString tableText
    unless plainT == loggedT do throwError "the log changed the table"
    -- appended: the price's lines are still there
    let all ← IO.FS.lines path
    unless all.extract 0 ls.size == ls do throwError "the log was not appended to"
    expectPaired (all.extract ls.size all.size) 4
    unless count all s!"table of 2 | row 2: {``MP}" == 2 do throwError "no second row: {all}"
    -- control: with no log named, nothing is written
    let _ ← priceText
    unless (← IO.FS.lines path) == all do throwError "written to without the option"
    logInfo "LogFile PASS: stages and rows logged, reports unchanged"

/-- Run `x`; its result and the number of warnings it gave. Any other message is a failure. -/
def countWarnings {α : Type} (x : MetaM α) : MetaM (α × Nat) := do
  let saved := (← getThe Core.State).messages
  modifyThe Core.State fun s => { s with messages := {} }
  let a ← x
  let msgs := (← getThe Core.State).messages.toArray
  modifyThe Core.State fun s => { s with messages := saved }
  unless msgs.all (·.severity matches .warning) do throwError "a message that is not a warning"
  return (a, msgs.size)

-- A log that cannot be written (its folder does not exist): one warning, and the same report.
run_meta
  let plain ← priceText
  let (bad, n) ← countWarnings <| withLog "no-such-folder/x/y.log" priceText
  unless plain == bad do throwError "an unwritable log changed the report"
  unless n == 1 do throwError "expected one warning, got {n}"
  -- control: a log that can be written gives none
  let (_, n) ← countWarnings <| IO.FS.withTempFile fun _ p => withLog p.toString priceText
  unless n == 0 do throwError "a warning although the log was written"
  logInfo "LogFile PASS: an unwritable log warns and changes nothing"

-- A log locked through another handle: the report waits once, not once a line.
run_meta
  IO.FS.withTempFile fun h path => do
    let plain ← priceText
    h.lock
    let t0 ← IO.monoMsNow
    let (held, n) ← countWarnings <| withLog path.toString priceText
    let t := (← IO.monoMsNow) - t0
    h.unlock
    unless plain == held do throwError "a locked log changed the report"
    unless n == 1 do throwError "locked: expected one warning, got {n}"
    unless t < 10000 do throwError "locked: the report took {t} ms"
    -- locked partway: the lines before it are kept, and there is a warning
    let ((), n) ← countWarnings <| withLog path.toString <| logCommand "cmd" do
      logTimed "one" (pure ())
      h.lock
      logTimed "two" (pure ())
    h.unlock
    let ls ← IO.FS.lines path
    unless n == 1 && ls.size == 3 && count ls "done   one" == 1 do
      throwError "locked partway: {n} warnings, lines {ls}"
    logInfo "LogFile PASS: a locked log warns once, after one wait"

-- The lines of a command share one second of waiting, and none of it is in the times of a report.
run_meta
  IO.FS.withTempFile fun h path => do
    withLog path.toString do
      let (st, t) ← logCommand "cmd" do
        h.lock
        let free ← IO.asTask (prio := .dedicated) do IO.sleep 200; h.unlock
        let ((), t) ← timed "waits" (pure ())
        let _ ← IO.ofExcept free.get
        return (← logState.get, t)
      unless st.error.isSome || st.waited ≥ 100 do throwError "the wait was not counted: {st.waited} ms"
      unless t.ms < 100 do throwError "the wait is in the stage's time: {t.ms} ms"
      logState.set { waited := 1000 }
      h.lock
      let t0 ← IO.monoMsNow
      logLine "no time left"
      let t := (← IO.monoMsNow) - t0
      h.unlock
      let st ← logState.get
      logState.set {}
      unless st.error.isSome && t < 900 do
        throwError "waited again after the second was used up: {t} ms, {st.error}"
    logInfo "LogFile PASS: one second of waiting for the command, outside the stage times"

-- Writers sharing a log, each opening it for every line: all lines are there, whole.
run_meta
  IO.FS.withTempFile fun _ path => do
    let line (i j : Nat) := s!"writer {i} line {j} {"".pushn 'x' 60}"
    let tasks ← (List.range 4).mapM fun i => IO.asTask (prio := .dedicated) do
      for j in [0:200] do let _ ← appendLocked path.toString (line i j)
    for t in tasks do let _ ← IO.ofExcept t.get
    let ls ← IO.FS.lines path
    let want := (List.range 4).toArray.flatMap fun i => (List.range 200).toArray.map (line i)
    unless ls.qsort (· < ·) == want.qsort (· < ·) do
      throwError "{ls.size} lines of {want.size}, or damaged ones"
    logInfo "LogFile PASS: no line lost between writers"

end LeanMindMapTest.LogFile
