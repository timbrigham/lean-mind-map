<#
.SYNOPSIS
  Re-run a Mathlib slice report and diff it against its golden baseline.

.DESCRIPTION
  Compiles LeanMindMapTest/golden/<Slice>.lean (which writes slice-<Slice>.out in the working
  directory), prefixes the same header the golden file carries, and compares line by line.
  A line's KEY is its text before " via " (a located statement) or before the first ": " (a
  count line). Keys only in the new run are ADDED, keys only in the golden file are REMOVED, and
  keys in both with different text are CHANGED. Exit code 0 when identical, 1 otherwise.
  With -Update the new output replaces the golden file.

  Build LeanMindMap first (lake build). Every answer change is a finding: either a regression,
  or an improvement to be accepted with -Update and explained in the pull request.

.PARAMETER LeanPath
  LEAN_PATH entries (semicolon-separated) for this repository's build and a Mathlib build at the
  same toolchain, with Mathlib's own dependencies.

.PARAMETER MathlibRev
  The Mathlib commit the LeanPath build is at; written into the header.

.EXAMPLE
  ./run-slice.ps1 -LeanPath $lp -MathlibRev 56a005855ea17e0b0958f73ec801ae140b0a1679
#>
param(
  [Parameter(Mandatory)] [string] $LeanPath,
  [Parameter(Mandatory)] [string] $MathlibRev,
  [string] $Slice = 'MathlibOrder',
  [string] $WorkDir = [IO.Path]::GetTempPath(),
  [switch] $Update
)
$ErrorActionPreference = 'Stop'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$repo = Resolve-Path (Join-Path $here '..\..')
$toolchain = (Get-Content (Join-Path $repo 'lean-toolchain') -Raw).Trim()
$driver = Join-Path $here "$Slice.lean"
$golden = Join-Path $here "$Slice.golden"
$out = Join-Path $WorkDir "slice-$Slice.out"
$log = Join-Path $WorkDir "slice-$Slice.log"

$env:ELAN_TOOLCHAIN = $toolchain
$build = Join-Path $WorkDir 'build'
$env:LEAN_PATH = "$LeanPath;$build"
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
    $arrowLog += (& lean "LeanMindMapArrows\$m.lean" -o (Join-Path $arrowOut "$m.olean") 2>&1)
    if ($LASTEXITCODE -ne 0) { $arrowLog | Out-File $log; Write-Output "arrow $($f.Name) FAILED; log: $log"; exit 2 }
    $imports += "import LeanMindMapArrows.$m"
  }
  $drv = Join-Path $WorkDir "driver-$Slice.lean"
  $text = (Get-Content $driver -Raw -Encoding utf8) -replace '(?m)^-- ARROWS.*$', ($imports -join "`n")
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

$header = @(
  "# LeanMindMap golden slice report",
  "# slice: $Slice",
  "# toolchain: $toolchain",
  "# mathlib: $MathlibRev",
  "# regenerate: LeanMindMapTest/golden/run-slice.ps1 -Update"
)
$new = $header + [IO.File]::ReadAllLines($out)

if ($Update -or -not (Test-Path $golden)) {
  [IO.File]::WriteAllLines($golden, $new, (New-Object Text.UTF8Encoding $false))
  Write-Output "golden written: $golden ($($new.Count) lines)"
  exit 0
}

function Get-Keyed([string[]] $lines) {
  $map = [ordered]@{}
  foreach ($l in $lines) {
    $i = $l.IndexOf(' via ')
    if ($i -lt 0) { $i = $l.IndexOf(': ') }
    $k = if ($i -ge 0) { $l.Substring(0, $i) } else { $l }
    $n = 1
    $kk = $k
    while ($map.Contains($kk)) { $n++; $kk = "$k #$n" }
    $map[$kk] = $l
  }
  return $map
}
$old = Get-Keyed ([IO.File]::ReadAllLines($golden))
$cur = Get-Keyed $new
$added = @($cur.Keys | Where-Object { -not $old.Contains($_) })
$removed = @($old.Keys | Where-Object { -not $cur.Contains($_) })
$changed = @($cur.Keys | Where-Object { $old.Contains($_) -and $old[$_] -ne $cur[$_] })

Write-Output "added $($added.Count); removed $($removed.Count); changed $($changed.Count)"
foreach ($k in $added) { Write-Output "+ $($cur[$k])" }
foreach ($k in $removed) { Write-Output "- $($old[$k])" }
foreach ($k in $changed) { Write-Output "~ $($old[$k])"; Write-Output "  -> $($cur[$k])" }
if ($added.Count + $removed.Count + $changed.Count -eq 0) { exit 0 } else { exit 1 }
