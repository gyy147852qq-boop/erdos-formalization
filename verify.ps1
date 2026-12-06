# 一键验证：编译全部模块、统计定理数量、确认零 sorry。
# 用法：pwsh -File verify.ps1
#
# 注意：这里逐个模块串行编译，不用 `lake build` 全量并发。
# 并发时每个 lean 进程都要映射整套 Mathlib olean，内存有限的机器会随机报
# "failed to read file '....olean'"，那是资源竞争，不是证明有问题。

$ErrorActionPreference = "Stop"
$env:PATH = "C:\Program Files\Git\cmd;$env:USERPROFILE\.elan\bin;$env:PATH"
$root = $PSScriptRoot
Set-Location $root

$files = Get-ChildItem "$root\ErdosFormalization" -Recurse -Filter *.lean | Sort-Object FullName
Write-Host "modules: $($files.Count)"

$theorems = ($files | Select-String -Pattern '^\s*(theorem|lemma)\s+\S+' | Measure-Object).Count
$defs     = ($files | Select-String -Pattern '^\s*(def|abbrev)\s+\S+' | Measure-Object).Count
Write-Host "theorems/lemmas: $theorems"
Write-Host "definitions:     $defs"

# 检查真正的 sorry（跳过块注释和行注释）
$sorries = 0
foreach ($f in $files) {
    $lines = Get-Content $f.FullName
    $inBlock = $false
    foreach ($line in $lines) {
        $t = $line
        if ($t -match '/-') { $inBlock = $true }
        if ($inBlock) { if ($t -match '-/') { $inBlock = $false }; continue }
        if ($t -match '--') { $t = $t.Substring(0, $t.IndexOf('--')) }
        if ($t -match '\bsorry\b') { $sorries++; Write-Host "SORRY in $($f.Name): $line" }
    }
}
Write-Host "sorries: $sorries"
if ($sorries -gt 0) { exit 1 }

Write-Host "`nbuilding (sequential)..."
$failed = @()
foreach ($f in $files) {
    $rel = $f.FullName.Substring($root.Length + 1) -replace '\\', '.' -replace '\.lean$', ''
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $out = & lake build $rel 2>&1
    $code = $LASTEXITCODE
    $sw.Stop()
    if ($code -eq 0) {
        Write-Host ("  OK   {0,-45} {1,5:n0}s" -f $rel, $sw.Elapsed.TotalSeconds)
    } else {
        Write-Host ("  FAIL {0}" -f $rel)
        $out | Select-String "error" | Select-Object -First 3 | ForEach-Object { Write-Host ("       " + $_.Line) }
        $failed += $rel
    }
}

if ($failed.Count -gt 0) {
    Write-Host "`nFAILED: $($failed -join ', ')"
    exit 1
}
Write-Host "`nOK: $($files.Count) modules compile, zero sorry."
