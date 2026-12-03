You are an autonomous Linux/Omarchy desktop & systems engineer finishing the **Multi-Harness AI Worker Radar (`aletheion-worker-radar`)** after a prior worker hit max-session-turns (`RC=53`, `474 KB` log at `$HOME/Projects/expedition/scratch/OS_WORKER_RADAR_qwen.log`).

STRICT RULES:
- Work strictly as ONE agent (`qwen4-max`). Do NOT spawn subagents.
- Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/omarchy/SKILL.md` first if you need to edit any `~/.config/` / `~/.config/omarchy/` / `~/.config/hypr/` files.
- **CRITICAL DISPLAY SAFETY:** The user has deliberately turned OFF `eDP-1` (`disabled=true`) and kept ONLY `DP-3` ON for max resource availability while `EXP-Q121` runs! **NEVER re-enable `eDP-1`!** If you call `hyprctl reload`, immediately re-verify `eDP-1` stays disabled (`hyprctl eval 'hl.monitor({ output = "eDP-1", disabled = true })'`) AND `DP-3` stays awake (`asus_screenpad >= 3`). NEVER load any ML model weights!
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.

TASKS:
1. Inspect what the prior worker ALREADY built and verified (check `$HOME/.local/bin/aletheion-worker-radar`, `$HOME/Projects/expedition/tests/test_worker_radar.py`, `~/.config/omarchy/`, `~/.config/hypr/bindings.lua`, `cockpit-console/src/`, and the tail of `scratch/OS_WORKER_RADAR_qwen.log`) — do NOT redo work that already passes!
2. Finish any remaining items from `scratch/PROMPT_OS_WORKER_RADAR.md`:
   - Ensure `$HOME/.local/bin/aletheion-worker-radar` (`chmod +x`, stdlib-only `python3 -I -B`) passes **`3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`)** unit tests (`0` failures, `0` bare asserts) and live-detects active workers (currently `EXP_Q121_STAGE_A1` + yourself!) with harness, model, task label, PID, elapsed, RAM, GPU/lock, and log heartbeat age.
   - Ensure the **always-on Omarchy top-bar widget** is cleanly wired on `DP-3`, `SUPER+SHIFT+W` toggles the floating live HUD (`aletheion-worker-hud`), `hyprctl configerrors` is empty (`0` errors), and `eDP-1` remains disabled!
   - If `cockpit-console` edits were already started, finish/compile cleanly (`0` warnings); if not started, only fix the narrow header overlap + wire `aletheion-worker-radar --json` if quick and clean.
   - Capture live `grim -o DP-3 /tmp/radar_bar_verify.png` confirming the OS top-bar widget is live and readable on `DP-3` (keeping `DP-3` cleanly usable).
3. Write a strictly bounded `<=15`-line summary receipt to `$HOME/Projects/expedition/scratch/OS_WORKER_RADAR_RECEIPT.md` listing file paths, SHA-256 prefixes, bar widget mechanism, keybinding, live `aletheion-worker-radar --bar` output, `3x -I` test count, `hyprctl configerrors` (`0`), `eDP-1` disabled confirmation, and `/tmp/radar_bar_verify.png`.

Print ONLY that <=15-line receipt on exit.
