<#
.SYNOPSIS
  Re-run a Mathlib slice report and diff it against its golden baseline.

.DESCRIPTION
  Compiles LeanMindMapTest/golden/<Slice>.lean (which writes slice-<Slice>.out in the working
  directory), prefixes the same header the golden file carries, and compares line by line.
  A line's KEY is its text before " via " (a located statement) or before the first ": " (a
  count line). Keys only in the new run are ADDED, keys only in the golden file are REMOVED, and
  keys in both with different text are CHANGED. Exit code 0 when identical, 1 otherwise.
  With -Update the new output replaces the golden file. A missing golden file is a failure
  (exit 1) unless -Init is given, which writes the first one; CI passes neither.

  Build LeanMindMap first (lake build). Every answer change is a finding: either a regression,
  or an improvement to be accepted with -Update and explained in the pull request.

.PARAMETER LeanPath
  LEAN_PATH entries for this repository's build and a Mathlib build at the same toolchain, with
  Mathlib's own dependencies, separated by the platform's path separator (";" on Windows, ":" on
  Linux and macOS).

.PARAMETER MathlibRev
  The Mathlib commit the LeanPath build is at; written into the header.

.PARAMETER GraphDir
  Optional. When given, the driver also writes the principle graph over the slice's scope
  (principles, kernel-checked arrows, cited and derived separations) to
  <GraphDir>/slice-<Slice>.json: deterministic, sorted keys, no absolute paths.

.EXAMPLE
  ./run-slice.ps1 -LeanPath $lp -MathlibRev 56a005855ea17e0b0958f73ec801ae140b0a1679

.NOTES
  Runs under Windows PowerShell 5.1 and under pwsh on Linux: every path is built with Join-Path,
  and LEAN_PATH with [IO.Path]::PathSeparator.
#>
param(
  [Parameter(Mandatory)] [string] $LeanPath,
  [Parameter(Mandatory)] [string] $MathlibRev,
  [string] $Slice = 'MathlibOrder',
  [string] $WorkDir = [IO.Path]::GetTempPath(),
  [string] $GraphDir = '',
  [switch] $Update,
  [switch] $Init
)
$ErrorActionPreference = 'Stop'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$repo = (Resolve-Path (Join-Path (Join-Path $here '..') '..')).Path
$toolchain = (Get-Content (Join-Path $repo 'lean-toolchain') -Raw).Trim()
$driver = Join-Path $here "$Slice.lean"
$golden = Join-Path $here "$Slice.golden"
$out = Join-Path $WorkDir "slice-$Slice.out"
$log = Join-Path $WorkDir "slice-$Slice.log"

$env:ELAN_TOOLCHAIN = $toolchain
$build = Join-Path $WorkDir 'build'
$env:LEAN_PATH = $LeanPath + [IO.Path]::PathSeparator + $build
Push-Location $WorkDir
try {
  if (Test-Path $out) { Remove-Item $out }
  $sw = [Diagnostics.Stopwatch]::StartNew()
  # compile each contributed arrow as module LeanMindMapArrows.A<hash>
  $arrowSrc = Join-Path $WorkDir 'LeanMindMapArrows'
  $arrowOut = Join-Path $build 'LeanMindMapArrows'
  New-Item -ItemType Directory -Force $arrowSrc, $arrowOut | Out-Null
  $imports = @()
  $arrowLog = @()
  foreach ($f in (Get-ChildItem (Join-Path $repo 'arrows') -Filter *.lean | Sort-Object Name)) {
    $m = "A$($f.BaseName)"
    Copy-Item $f.FullName (Join-Path $arrowSrc "$m.lean") -Force
    $arrowLog += (& lean (Join-Path 'LeanMindMapArrows' "$m.lean") -o (Join-Path $arrowOut "$m.olean") 2>&1)
    if ($LASTEXITCODE -ne 0) { $arrowLog | Out-File $log; Write-Output "arrow $($f.Name) FAILED; log: $log"; exit 2 }
    $imports += "import LeanMindMapArrows.$m"
  }
  $drv = Join-Path $WorkDir "driver-$Slice.lean"
  $text = (Get-Content $driver -Raw -Encoding utf8) -replace '(?m)^-- ARROWS.*$', ($imports -join "`n")
  $graphTmp = Join-Path $WorkDir "graph-$Slice.json"
  if ($GraphDir) {
    # the slice's scope, read off the driver's #mindmap_slice line
    $sm = [regex]::Match($text, '(?m)^#mindmap_slice\s+(.+?)\s+to\s+"')
    if (-not $sm.Success) { Write-Output "no #mindmap_slice line in $driver"; exit 2 }
    if (Test-Path $graphTmp) { Remove-Item $graphTmp }
    # Lean string literals: forward slashes on every platform
    $sepDir = (Join-Path $repo 'separations').Replace('\', '/')
    $graphLean = $graphTmp.Replace('\', '/')
    $text += "`nset_option mindmap.instantiateMinedMax 0 in`nset_option mindmap.maxNodes 2000 in`nset_option mindmap.separationsDir `"$sepDir`" in`n" +
      "#mindmap_graph_json `"$graphLean`" in $($sm.Groups[1].Value)`n"
  }
  [IO.File]::WriteAllText($drv, $text, (New-Object Text.UTF8Encoding $false))
  & lean $drv *> $log
  $code = $LASTEXITCODE
  $sw.Stop()
  Add-Content -Path $log -Value $arrowLog
} finally { Pop-Location }
if ($code -ne 0 -or -not (Test-Path $out)) {
  Write-Output "slice run FAILED (exit $code); log: $log"
  exit 2
}
Write-Output ("slice run: {0:N0} s; log: {1}" -f $sw.Elapsed.TotalSeconds, $log)
if ($GraphDir) {
  if (-not (Test-Path $graphTmp)) { Write-Output "graph not written; log: $log"; exit 2 }
  New-Item -ItemType Directory -Force $GraphDir | Out-Null
  $graphOut = Join-Path $GraphDir "slice-$Slice.json"
  Copy-Item $graphTmp $graphOut -Force
  Write-Output "graph written: $graphOut"
}

$header = @(
  "# LeanMindMap golden slice report",
  "# slice: $Slice",
  "# toolchain: $toolchain",
  "# mathlib: $MathlibRev",
  "# regenerate: LeanMindMapTest/golden/run-slice.ps1 -Update"
)
$new = $header + [IO.File]::ReadAllLines($out)

if (-not (Test-Path $golden) -and -not $Update -and -not $Init) {
  Write-Output "golden baseline missing: $golden (a missing baseline is a failure; -Init creates the first one)"
  exit 1
}
if ($Update -or ($Init -and -not (Test-Path $golden))) {
  [IO.File]::WriteAllLines($golden, $new, (New-Object Text.UTF8Encoding $false))
  Write-Output "golden written: $golden ($($new.Count) lines)"
  exit 0
}

function Get-Keyed([string[]] $lines) {
  # Case-sensitive keys: a plain or [ordered] hashtable compares keys without regard to case, so
  # two statements that differ only in case would collide.
  $map = New-Object 'System.Collections.Generic.Dictionary[string,string]' ([StringComparer]::Ordinal)
  foreach ($l in $lines) {
    $i = $l.IndexOf(' via ', [StringComparison]::Ordinal)
    if ($i -lt 0) { $i = $l.IndexOf(': ', [StringComparison]::Ordinal) }
    $k = if ($i -ge 0) { $l.Substring(0, $i) } else { $l }
    $n = 1
    $kk = $k
    while ($map.ContainsKey($kk)) { $n++; $kk = "$k #$n" }
    $map[$kk] = $l
  }
  return ,$map
}
$old = Get-Keyed ([IO.File]::ReadAllLines($golden))
$cur = Get-Keyed $new
# -cne: the comparison of a line with its baseline is case-sensitive too.
$added = @($cur.Keys | Where-Object { -not $old.ContainsKey($_) })
$removed = @($old.Keys | Where-Object { -not $cur.ContainsKey($_) })
$changed = @($cur.Keys | Where-Object { $old.ContainsKey($_) -and $old[$_] -cne $cur[$_] })

Write-Output "added $($added.Count); removed $($removed.Count); changed $($changed.Count)"
foreach ($k in $added) { Write-Output "+ $($cur[$k])" }
foreach ($k in $removed) { Write-Output "- $($old[$k])" }
foreach ($k in $changed) { Write-Output "~ $($old[$k])"; Write-Output "  -> $($cur[$k])" }
if ($added.Count + $removed.Count + $changed.Count -eq 0) { exit 0 } else { exit 1 }
