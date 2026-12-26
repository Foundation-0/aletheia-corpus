# OS Display / Unclean Reboot / Lagginess Cleanup & Fix Brief (2026-12-08)

Load profile: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
**MANDATORY SKILLS — READ FIRST BEFORE ANY CONFIG EDIT:**
1. `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/omarchy/SKILL.md` (REQUIRED for any `~/.config/`, `~/.config/hypr/`, `~/.config/omarchy/` inspection/edits!)
2. `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/diagnose-crash/SKILL.md` (for core dumps / crash triage)

## CRITICAL SAFETY CONSTRAINTS
- **NEVER kill `agy` (current live CLI coordinator session), `Hyprland`, `aletheia_mcp_server.py`, or any active `swarm` worker / `theta-shell-probe` / `expedition` python process!**
- **NEVER run `reboot`, `systemctl restart display-manager`, or `hyprctl dispatch exit`!** Leave any reboot-required changes clearly documented for the user to apply at their convenience.
- Do NOT break monitor layout (`eDP-1` 3840x2160 + `DP-3` 3840x1100*) or existing Omarchy user configs; back up any edited file before modifying.

## Symptoms Reported by User
1. **"OS doesnt reboot cleanly (screens sometimes dont turn on)"**
2. **"plus its very laggy now so please dispatch an OS cleanup/fix worker"**

## Diagnostic & Fix Checklist
1. **Unclean Reboot & Black Screen on Boot/Wake:**
   - Inspect `journalctl -b -1 -p warning..emerg --no-pager | tail -n 120` and `journalctl -b -p warning..emerg --no-pager | tail -n 120` (also check previous reboot shutdown tail: `journalctl -b -1 -n 120 --no-pager`).
   - Inspect `[REDACTED_SECRET:unix_home_path]/.local/bin/aletheion-therm-display-guard` (currently observed at `~4.9%` continuous CPU!) and all user/system systemd units/timers (`systemctl --user list-units --failed`, `systemctl --failed`, `systemctl --user list-timers`, `cat` unit files for `aletheion-*` / display / thermal guards).
   - Inspect `~/.config/hypr/` monitor/DPMS/misc/nvidia/env configs (per `omarchy` skill) and DRM/GPU status (`hyprctl monitors`, `nvidia-smi`, `lsmod | grep -E 'nvidia|i915|xe'`, `/proc/cmdline`, `/etc/systemd/system.conf*` shutdown timeouts, `coredumpctl list`).
   - Identify exact cause(s) of: (a) reboot hang/timeout or unclean shutdown, (b) screens staying blank on boot/wake (e.g., dual GPU i915+NVIDIA DRM modeset / `aletheion-therm-display-guard` fighting Hyprland DPMS/modeset / stale monitor rule / Wayland/DRM race / shutdown hang unit).
2. **Current Lagginess & Resource Cleanup:**
   - Inspect RAM, swap, zram, PSI (`/proc/pressure/{cpu,memory,io}`), `swapon --show`, `free -h`, top CPU/RAM/IO processes, `iostat`/disk usage (`df -h`), systemd journal bloat (`journalctl --disk-usage`), stale `/tmp` or cache artifacts, `localsearch-3`, orphaned external CLI processes (check if `opencode.exe` or old daemons are orphans vs active!), and thermal throttling (`sensors` / `cat /sys/class/thermal/thermal_zone*/temp` / `nvidia-smi`).
   - Diagnose why `agy` is using `~15 GiB` RSS (read-only inspection — e.g. `/proc/<pid>/smaps_rollup`, open FDs, conversation/swarm size — DO NOT kill it!) so we can advise the user cleanly (e.g. clean restart after wave finishes).
   - Perform SAFE live cleanups right now (kill ONLY verified orphaned/zombie non-swarm processes if any, fix `aletheion-therm-display-guard` if it is spinning or misbehaving, vacuum stale caches/temp files outside active workspaces, fix Hyprland/Omarchy/systemd user config bugs per `omarchy` skill).
   - If any fix requires `sudo` (e.g. kernel param, `DefaultTimeoutStopSec`, nvidia module option, journald vacuum), write an exact, minimal, copy-pasteable command block in the report instead of failing silently.

## Output
- Write full diagnostic + fixes applied + remaining sudo/reboot actions to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/OS_DISPLAY_CLEANUP_DEC08.md` (with `<=35L` executive summary at top).
- Run `aletheia audit-check` if touching expedition files (0 secret leaks).
- Final turn: `post_message` (`<=8L` / `<=1500 B` `[done]` with report path, SHA-256, fixes applied live, and root causes found) + `swarm_wait`.
