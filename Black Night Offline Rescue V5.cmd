@echo off
setlocal EnableExtensions DisableDelayedExpansion
color 0B
title BLACK NIGHT - OFFLINE WINDOWS RECOVERY
cls
echo ==============================================================
echo BLACK NIGHT PROTOCOLS - INDEPENDENT OFFLINE RECOVERY
 echo ==============================================================
echo Run this from Windows Recovery Environment Command Prompt.
echo No operation will select or delete a driver automatically.
echo Removing boot-critical drivers can make Windows unbootable.
echo.
set "TARGET="
:choose
set /p "DRIVE=Offline Windows drive letter (example D): "
if not defined DRIVE goto choose
if not "%DRIVE:~1%"=="" goto invalid
echo(%DRIVE%| findstr /R /I "^[A-Z]$" >nul
if errorlevel 1 goto invalid
set "TARGET=%DRIVE%:\"
if not exist "%TARGET%Windows\System32\config\SYSTEM" goto invalid
if not exist "%TARGET%Windows\System32\config\SOFTWARE" goto invalid
echo Found offline Windows at %TARGET%
echo Verify this is the correct installation before proceeding.
set /p "YES=Type YES to continue: "
if /I not "%YES%"=="YES" goto end
:menu
cls
echo BLACK NIGHT OFFLINE RECOVERY  -  %TARGET%
echo 1. List third-party drivers (read only)
echo 2. List Windows update packages (read only)
echo 3. Inspect one driver (read only)
echo 8. DRY RUN - Preview driver removal without changes
echo 4. Remove one selected third-party driver (confirmation)
echo 5. Remove one selected update package (confirmation)
echo 6. Check offline Windows image health (read only)
echo 7. Exit
echo.
set /p "CHOICE=Select 1-7: "
if "%CHOICE%"=="1" goto drivers
if "%CHOICE%"=="2" goto packages
if "%CHOICE%"=="3" goto inspect
if "%CHOICE%"=="8" goto dryrun
if "%CHOICE%"=="4" goto removedriver
if "%CHOICE%"=="5" goto removepackage
if "%CHOICE%"=="6" goto health
if "%CHOICE%"=="7" goto end
goto menu
:drivers
dism /Image:%TARGET% /Get-Drivers /Format:Table
pause
goto menu
:packages
dism /Image:%TARGET% /Get-Packages /Format:Table
pause
goto menu
:inspect
set "INF="
set /p "INF=Published driver name (example oem42.inf): "
echo(%INF%| findstr /R /I "^oem[0-9][0-9]*\.inf$" >nul
if errorlevel 1 goto badinf
dism /Image:%TARGET% /Get-DriverInfo /Driver:%INF%
pause
goto menu
:dryrun
set "INF="
set /p "INF=Published driver name to PREVIEW (example oem42.inf): "
echo(%INF%| findstr /R /I "^oem[0-9][0-9]*\.inf$" >nul
if errorlevel 1 goto badinf
echo [DRY RUN] Checking offline driver information...
dism /Image:%TARGET% /Get-DriverInfo /Driver:%INF%
echo [DRY RUN] Would execute: dism /Image:%TARGET% /Remove-Driver /Driver:%INF%
echo [DRY RUN] No driver was removed. Boot dependency safety is NOT verified.
pause
goto menu
:removedriver
set "INF="
set /p "INF=Published driver name (example oem42.inf): "
echo(%INF%| findstr /R /I "^oem[0-9][0-9]*\.inf$" >nul
if errorlevel 1 goto badinf
dism /Image:%TARGET% /Get-DriverInfo /Driver:%INF%
echo.
echo WARNING: A storage, chipset, or boot-critical driver may be required to start Windows.
set /p "YES=Type REMOVE to delete %INF% from the offline Windows image: "
if not "%YES%"=="REMOVE" goto menu
dism /Image:%TARGET% /Remove-Driver /Driver:%INF%
echo DISM returned exit code %ERRORLEVEL%
pause
goto menu
:removepackage
set "PKG="
set /p "PKG=Exact Package Identity from the package list: "
if not defined PKG goto menu
echo(%PKG%| findstr /R "^[A-Za-z0-9_.~\-][A-Za-z0-9_.~\-]*$" >nul
if errorlevel 1 goto badpkg
dism /Image:%TARGET% /Get-PackageInfo /PackageName:%PKG%
echo.
echo WARNING: Package removal can fail or affect boot and servicing dependencies.
set /p "YES=Type REMOVE to remove this exact package: "
if not "%YES%"=="REMOVE" goto menu
dism /Image:%TARGET% /Remove-Package /PackageName:%PKG% /NoRestart
echo DISM returned exit code %ERRORLEVEL%
pause
goto menu
:health
dism /Image:%TARGET% /Cleanup-Image /CheckHealth
pause
goto menu
:badinf
echo Invalid driver name. Only published OEM INF names are accepted.
pause
goto menu
:badpkg
echo Invalid package identity. Use the exact identity from DISM output.
pause
goto menu
:invalid
echo No valid offline Windows installation detected at that drive.
goto choose
:end
echo No further actions taken.
endlocal
