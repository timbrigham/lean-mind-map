import LeanMindMap.CacheGen

/-!
# `lake exe mindmap-cache`: write a project's edge-cache library

Run in the project that prices with lean-mind-map:

    lake exe mindmap-cache [--target N] [--lib NAME] [--scope PREFIX]… IMPORT…

`IMPORT…` are the modules the project's price files import (besides `LeanMindMap` and the cache
itself), e.g. `MyProject`. The program loads them, counts the theorems in each module, and writes
`NAME.lean` and `NAME/J1.lean`, … (default `MindMapCache`), each job up to N theorems (default
20000). Job files left over from an earlier run with more jobs are deleted. Then add the library
to the lakefile (printed below), build it with `lake build NAME`, and import `NAME` in price files
alongside the same imports. Commit the generated files; the `.olean` output stays in `.lake`.
-/

open Lean LeanMindMap

def usage : String :=
  "usage: lake exe mindmap-cache [--target N] [--lib NAME] [--scope PREFIX]... IMPORT..."

def main (args : List String) : IO UInt32 := do
  let mut target := 20000
  let mut lib := "MindMapCache"
  let mut scope : Array Name := #[]
  let mut imports : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--target" :: n :: r =>
      let some k := n.toNat? | IO.eprintln usage; return 2
      target := k; rest := r
    | "--lib" :: n :: r =>
      -- a dotted name would be written as `Foo.Bar/J1.lean` but imported as `Foo/Bar/J1.lean`
      if n.isEmpty || !Lean.isIdFirst n.front || n.any (fun c => !Lean.isIdRest c) then
        IO.eprintln s!"--lib {n}: one identifier (a letter or _ first; no dots)"; return 2
      lib := n; rest := r
    | "--scope" :: p :: r => scope := scope.push p.toName; rest := r
    | a :: r =>
      if a.startsWith "--" then IO.eprintln usage; return 2
      imports := imports.push a.toName; rest := r
    | [] => rest := []
  if imports.isEmpty then IO.eprintln usage; return 2
  initSearchPath (← findSysroot)
  let env ← importModules (imports.map ({ module := · })) {} (trustLevel := 0)
  let mods := cacheModules env scope
  let jobs := planJobs mods target
  let libName := lib.toName
  -- overwrite or delete only files this command wrote (they start with its marker line)
  let ours (f : System.FilePath) : IO Bool := do
    if !(← f.pathExists) then return true
    -- the marker opens the file; generators before 2026-12-19 wrote it after the imports
    return ((← IO.FS.readFile f).splitOn "\n").any (·.startsWith generatedMarker)
  let mut theirs : Array String := #[]
  for f in (#[s!"{lib}.lean"] ++ (List.range (jobs.size + 1)).toArray.map (s!"{lib}/J{· + 1}.lean")) do
    unless ← ours f do theirs := theirs.push f
  unless theirs.isEmpty do
    IO.eprintln s!"not written: {theirs.toList} exist and were not written by \
      `lake exe mindmap-cache`; choose another --lib, or move them"
    return 1
  IO.FS.createDirAll lib
  for h : i in [0:jobs.size] do
    let (ms, k) := jobs[i]
    IO.FS.writeFile s!"{lib}/J{i + 1}.lean" (jobFileText imports ms k)
  -- job files from an earlier run with more jobs
  let mut j := jobs.size + 1
  while ← System.FilePath.pathExists s!"{lib}/J{j}.lean" do
    unless ← ours s!"{lib}/J{j}.lean" do
      IO.eprintln s!"kept {lib}/J{j}.lean and any after it: not written by `lake exe mindmap-cache`"
      break
    IO.FS.removeFile s!"{lib}/J{j}.lean"
    j := j + 1
  IO.FS.writeFile s!"{lib}.lean" (rootFileText libName jobs.size)
  let total := mods.foldl (· + ·.2) 0
  IO.println s!"wrote {lib}.lean and {countWord jobs.size "job"} in {lib}/: \
    {countWord mods.size "module"}, {countWord total "theorem"}, at most {target} theorems a job (a larger module gets a job of its own)"
  for h : i in [0:jobs.size] do
    IO.println s!"  J{i + 1}: {countWord jobs[i].1.size "module"}, {countWord jobs[i].2 "theorem"}"
  IO.println s!"
Add to lakefile.toml (once):

  [[lean_lib]]
  name = \"{lib}\"

or to lakefile.lean: `lean_lib {lib}`. Then build it:

  lake build {lib}

Each job holds the whole import set in memory; if that is too much at once, build a few jobs at a
time first, e.g. `lake build {lib}.J1 {lib}.J2`.

and in each price file import, besides LeanMindMap: {" ".intercalate (imports.toList.map toString)} {lib}
A price file that imports more than that (importing the cache brings these in) refuses the
cache entries, mines live and says so; regenerate with its imports to cache it."
  return 0
