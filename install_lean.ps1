$ErrorActionPreference = "Stop"
$s = Invoke-RestMethod https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1
$sb = [scriptblock]::Create($s)
& $sb -NoPrompt $true -DefaultToolchain "stable"
& "$env:USERPROFILE\.elan\bin\lean.exe" --version
