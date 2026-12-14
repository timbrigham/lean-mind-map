<#
.SYNOPSIS
  Write the principle graph (principles, kernel-checked arrows, cited and derived separations) to
  <OutDir>/principles.json. No Mathlib and no other project is needed.

.DESCRIPTION
  Builds LeanMindMap (unless -NoBuild), then runs LeanMindMapTest/graph/Principles.lean with
  `lake env lean` from the repository root, so `separations/` is read from the repository. The
  output is deterministic: sorted keys, no timestamps, no absolute paths. With -Check, the new
  output is compared byte for byte with the existing <OutDir>/principles.json instead of
  replacing it; exit code 1 on any difference.

  Exit codes: 0 success; 1 -Check found a difference; 2 the build or the driver failed.

.EXAMPLE
  pwsh LeanMindMapTest/graph/run-graph.ps1
  pwsh LeanMindMapTest/graph/run-graph.ps1 -Check

.NOTES
  Runs under Windows PowerShell 5.1 and under pwsh on Linux.
#>
param(
  [string] $OutDir = '',
  [switch] $NoBuild,
  [switch] $Check
)
$ErrorActionPreference = 'Stop'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$repo = (Resolve-Path (Join-Path (Join-Path $here '..') '..')).Path
if (-not $OutDir) { $OutDir = Join-Path $repo 'graph' }
New-Item -ItemType Directory -Force $OutDir | Out-Null
$OutDir = (Resolve-Path $OutDir).Path
$final = Join-Path $OutDir 'principles.json'
$tmp = Join-Path $OutDir 'principles.json.new'
$log = Join-Path $OutDir 'principles.log'

Push-Location $repo
# native tools write progress to stderr; under 'Stop', Windows PowerShell 5.1 would turn a
# redirected stderr line into a terminating error. Exit codes are checked instead.
$ErrorActionPreference = 'Continue'
try {
  if (-not $NoBuild) {
    & lake build LeanMindMap *> $log
    if ($LASTEXITCODE -ne 0) { Write-Output "lake build FAILED; log: $log"; exit 2 }
  }
  if (Test-Path $tmp) { Remove-Item $tmp }
  $env:LEANMINDMAP_GRAPH_OUT = $tmp
  & lake env lean (Join-Path (Join-Path 'LeanMindMapTest' 'graph') 'Principles.lean') *>> $log
  $code = $LASTEXITCODE
} finally {
  Remove-Item Env:LEANMINDMAP_GRAPH_OUT -ErrorAction SilentlyContinue
  Pop-Location
}
if ($code -ne 0 -or -not (Test-Path $tmp)) { Write-Output "graph driver FAILED (exit $code); log: $log"; exit 2 }

if ($Check) {
  if (-not (Test-Path $final)) { Write-Output "no $final to check against"; Remove-Item $tmp; exit 1 }
  $same = [IO.File]::ReadAllText($final) -ceq [IO.File]::ReadAllText($tmp)
  Remove-Item $tmp
  if ($same) { Write-Output "principles.json unchanged"; exit 0 }
  Write-Output "principles.json CHANGED: regenerate without -Check and review the diff"
  exit 1
}
Move-Item $tmp $final -Force
Write-Output "graph written: $final; log: $log"
exit 0
