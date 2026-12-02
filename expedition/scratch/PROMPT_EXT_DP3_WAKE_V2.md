# Fix DP-3 Wake-on-Resume (eDP-1-Disabled Resource-Min Mode + 1% Floor + Synced Wake)

Work strictly as ONE agent. Do NOT invoke subagents.

Inspect and patch `$HOME/Projects/expedition/publish/aletheia-shell-s52-display-guard/bin/aletheion_therm_display_guard.py` (and `bin/aletheion_display.py` + `tests/test_dp3_wake_resume.py` + `tests/test_aletheion_display_thermal_guard_r5.py`):

## Root Cause Found
In `aletheion_therm_display_guard.py`, `decide_wake_action()` has:
`if edp is None or not edp["dpms"]: return none("primary_asleep")`
AND `SCREENPAD_SAFE_MIN = 25`.
When the user turns off the main screen (`eDP-1` `disabled=true`, resource-minimization mode) or wakes from toolbar `sleep-all`, `DP-3` can be `disabled=false, dpms=true` with `actual_brightness == 0` and stay permanently black!

## Exact Required Fixes
1. **Lower `SCREENPAD_SAFE_MIN` from `25` to `3`** (`1%` hardware PWM floor on `asus_screenpad` 0..255) so 1% dimming works cleanly without wake forcing 10% brightness, while still refusing `0` blackout! Update any tests asserting `SCREENPAD_SAFE_MIN == 25`.
2. **Support `eDP-1`-disabled resource-minimization mode:**
   - When `eDP-1` is `disabled=true` AND `DP-3` is `disabled=false` and `dpms=true`: DO NOT return `"primary_asleep"`!
   - Track DPMS wake transitions (`dpms: false -> true`) on ANY enabled monitor (`eDP-1` OR `DP-3`) in the reconciler loop.
   - Whenever `should_on` is true, `DP-3` is enabled (`disabled=false`) AND `dpms=true`, AND `actual_brightness == 0` persists for `>= 0.8s` (whether or not a wake transition was caught, and whether `eDP-1` is enabled or intentionally disabled!), ALWAYS restore `asus_screenpad` brightness to `max(3, saved_screenpad_brightness)`! Never allow an enabled, DPMS-on `DP-3` to sit permanently dark at `actual_brightness == 0`.
3. **Toolbar `sleep-all` & Activity Wake-Both:**
   - When `eDP-1` is enabled (dual mode) and toolbar `sleep-all` turns off both screens (DPMS off + `asus_screenpad=0`), any cursor/key activity wakes Hyprland DPMS and reconciler ensures BOTH enabled displays (`eDP-1` and `DP-3`) have DPMS on AND `asus_screenpad` restored to `saved_screenpad_brightness` (`>= 3`).
   - NEVER re-enable `eDP-1` if `eDP-1` is currently `disabled=true`!
4. **Tests (`3x -I`):**
   - Add unit tests in `tests/test_dp3_wake_resume.py` explicitly covering: (a) `eDP-1` disabled + `DP-3` wakes dark (`actual_brightness=0`) -> restores to `>= 3`; (b) `1%` brightness (`raw=3`) preserved across wake; (c) `DP-3` enabled+DPMS-on+`actual_brightness=0` without wake_transition recovers after `>= 0.8s`; (d) `eDP-1` disabled is NEVER re-enabled by reconciler.
   - Run ALL tests in `publish/aletheia-shell-s52-display-guard/tests/` under `-I -B`, `-I -O -B`, `-I -B -W error` (`0` warnings, `100%` PASS).
5. **Deploy & Verify Live:**
   - Install updated `bin/aletheion_therm_display_guard.py` and `bin/aletheion_display.py` to `~/.local/bin/aletheion-therm-display-guard` and `~/.local/bin/aletheion-display`.
   - Restart `systemctl --user restart aletheion-therm-display-guard.service` and verify `is-active`.
   - Verify live state: `eDP-1` remains `disabled=true`, `DP-3` remains `disabled=false, dpms=true`, and `asus_screenpad/actual_brightness` remains `3` (1%)!
6. Write concise `<=10`-line receipt to `$HOME/Projects/expedition/scratch/EXT_DP3_WAKE_V2_RECEIPT.md`.
