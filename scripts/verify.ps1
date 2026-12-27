# Desktop entry point. The Python driver also works outside Windows.
param(
    [ValidateSet("none","project","fresh","both")][string]$Kernel = "none",
    [ValidateSet("1","2")][string]$Jobs = "1",
    [switch]$Online
)
$ErrorActionPreference = "Stop"
$verifyArgs = @("-X","utf8",(Join-Path $PSScriptRoot "verify.py"),"--kernel",$Kernel,"--jobs",$Jobs)
if ($Online) { $verifyArgs += "--online" }
& python @verifyArgs
if ($LASTEXITCODE -ne 0) { throw "Verification failed with exit code $LASTEXITCODE." }
