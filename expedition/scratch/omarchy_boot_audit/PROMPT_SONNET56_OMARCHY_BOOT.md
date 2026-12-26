# Omarchy Dual-Screen Bootup Audit & Safety Hardening (`claude-sonnet-5-6`)

You are auditing this Arch/Omarchy Linux Zenbook Duo machine's display & bootup customizations because on the user's last reboot, the dual screens (`eDP-1` 3840x2160 main screen + `DP-3` 3840x1100 lower ScreenPad Plus) behaved wonkily. The user plans to reboot right after we finish so they can reset the RTX 3080 GPU and get a rock-solid boot!

## MANDATORY FIRST STEP
**READ `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/omarchy/SKILL.md` FIRST** (and any relevant reference files it points to) BEFORE touching any file under `~/.config/`! Follow Omarchy's official conventions strictly.

## HARD SAFETY CONSTRAINTS
1. **NEVER trigger a reboot, logout, `systemctl restart` of the display manager, or `hyprctl reload` that blanks/breaks active monitors!** (Note: `hyprctl reload` only if you are 100% sure config syntax is valid AND it won't drop `eDP-1`/`DP-3`; verify syntax via `luac -p` / `hyprctl configerrors` FIRST!).
2. **BACK UP EVERY FILE BEFORE EDITING** into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/omarchy_boot_audit/backups/` (preserving exact filenames + SHA-256).
3. **NEVER touch any project code, git repos, or ML weights.** Stay strictly focused on `~/.config/hypr/`, `~/.config/omarchy/`, `~/.config/systemd/user/`, and boot/display diagnostics.
4. **NEVER open any GUI window or leave background daemons running.**

## EXACT DIAGNOSTIC & FIX WORKFLOW
1. **Inventory ALL display/boot customizations & overrides:**
   - Inspect `~/.config/hypr/` (`hyprland.conf`, `monitors.lua`, `aletheia-zenbook-duo.conf`, `autostart.*`, `looknfeel.lua`, `input.lua`, `bindings.lua`, `envs.conf` / `envs.lua`, any `.bak` or stray scripts).
   - Inspect `~/.config/omarchy/` and `~/.config/systemd/user/` (especially any `aletheia*`, `zenbook*`, `screen*`, `monitor*`, `gpu*`, or `deck*` units/services/timers!).
   - Run read-only diagnostics:
     - `hyprctl configerrors`
     - `hyprctl monitors all` (and `-j`)
     - `hyprctl devices -j` (check ELAN touch/stylus mapping!)
     - `ls -la /sys/class/drm/` (check which DRM card / connector owns `eDP-1` vs `DP-3`, and whether `DP-3` is MST/USB-C/internal eDP-2 or could renumber across reboots!)
     - `journalctl -b 0 -p err..warning --no-pager | tail -n 80` and `journalctl -b -1 -p err..warning --no-pager | grep -iE 'hypr|drm|nvidia|i915|xe|dp-|edp|monitor|display|wayland|xid' | tail -n 80` (check why screens were wonky on last boot AND why RTX 3080 hit `GPU_NEEDS_RESET`/`Xid 119` if visible in logs!).
     - Check `/etc/modprobe.d/` or kernel cmdline (`/proc/cmdline`) read-only if relevant to NVIDIA/iGPU hybrid boot.
2. **Root-Cause Diagnosis (be brutally honest and specific!):**
   Check specifically for:
   - Conflict between legacy `.conf` (`aletheia-zenbook-duo.conf`) and Omarchy's `.lua` config (`monitors.lua`, `hyprland.conf` sourcing order),
   - Hardcoded connector name fragility (`DP-3` vs `desc:...` monitor descriptor!),
   - Fractional/integer scale or coordinate overlaps/gaps (`3840x2160@scale` vs `3840x1100@scale` y-offset mismatch!),
   - Touch/stylus `output` mapping pointing at a wrong or un-described monitor name,
   - `autostart` or user systemd services racing Hyprland monitor init at boot (e.g. launching `aletheia-deck` or bar/wallpaper before `DP-3` finishes enumerating!),
   - Missing fallback rule (`monitor=,preferred,auto,auto`) so if `DP-3` enumerates as `DP-4` or late at boot, Hyprland doesn't leave a black/offscreen workspace!
   - Any Hyprland `env` / `AQ_DRM_DEVICES` / NVIDIA hybrid-GPU variables that could hang or glitch boot when the dGPU resets!
3. **Apply Safe, Minimal, Verified Fixes:**
   - Back up every file you intend to edit first.
   - Fix every genuine boot/display conflict cleanly following `omarchy/SKILL.md` (e.g., use stable monitor `desc:` or clean fallback rule, fix coordinate/scale alignment if off, guard any boot-race autostart/unit, remove dead/conflicting directives).
   - Validate Lua syntax (`luac -p` or `lua` syntax check if installed) on every modified `.lua` file, AND verify `hyprctl configerrors` reports **ZERO errors**!
   - Confirm active `eDP-1` and `DP-3` monitors remain healthy and properly aligned (`hyprctl monitors -j`).
4. **Write Two Crisp Reports in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/omarchy_boot_audit/`:**
   - **`OMARCHY_BOOT_AUDIT_SONNET56.md`**: complete root-cause findings, exact diffs applied (with backup paths), why RTX 3080 hit `GPU_NEEDS_RESET` (if visible in `journalctl`), and verification evidence.
   - **`RECEIPT_SONNET56_OMARCHY.md`** (`<=35L`): verdict (`SAFE_TO_REBOOT=TRUE/FALSE`), exact files audited/modified + SHA-256s + backup paths, `hyprctl configerrors` output (`0`), and 1-sentence summary of each fix.
