You are a senior Linux/Omarchy desktop & systems engineer building a live OS-level **Multi-Harness AI Worker Radar (`aletheion-worker-radar`)** so the user always has instant situational awareness of every active AI worker across all harnesses and models (preventing accidental logouts/config changes while a worker like Claude/Qwen/Vibe/Muse/OpenCode/Hermes/Antigravity is active).

MANDATORY FIRST STEP — READ THE OMARCHY SKILL:
1. Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/omarchy/SKILL.md` (and any bar/widget/keybinding docs referenced by it) BEFORE editing ANY file in `~/.config/` or `~/.config/omarchy/` or `~/.config/hypr/`!
2. Inspect the live desktop bar & configuration (check `ps` for `omarchy-shell` / `waybar`, check `~/.config/omarchy/`, `~/.config/waybar/`, `~/.config/hypr/bindings.lua`, etc.) so you use the **EXACT native Omarchy bar/widget API** supported on this system (zero guessing, zero breaking existing widgets!).

DESIGN & DELIVERABLES:

1. **Unified Fast Telemetry Backend (`$HOME/.local/bin/aletheion-worker-radar`, `chmod +x`, stdlib-only `python3 -I -B`, `<30ms` execution):**
   - Scans live `/proc/*/cmdline`, `/proc/*/stat`, `/proc/*/status`, `/proc/*/cwd` (read-only, graceful on vanished PIDs) to detect ALL active workers across harnesses:
     - `claude` (parse `--model <m>`, `--effort <e>`, `-p`, distinguish active headless `-p` worker vs interactive TUI)
     - `qwen` (parse `-m <m>`, `--fallback-model`, distinguish active `-p` worker vs interactive TUI)
     - `vibe` (parse `--model <m>`)
     - `muse` (parse `--model <m>`)
     - `opencode` (parse `-m <p/m>`, ignore idle `opencode.exe serve` / `opencode-pty daemon` unless actively running `opencode run`, or mark daemons separately as `daemon` not `worker`!)
     - `hermes` (`hermes chat -q ...`)
     - `commandcode` (`commandcode -p ...`)
     - `codex`
     - Active Antigravity swarm workers from latest `$HOME/.gemini/antigravity-cli/brain/*/swarm/members.json` (`state == "working"`)
     - Heavy GPU / RAM model-loader lock holder (`heavy_model_loader.lock` if held + `nvidia-smi --query-compute-apps=pid,process_name,used_memory --format=csv,noheader`)
   - **Smart Task/Prompt Attribution:**
     - Inspect each worker's parent shell cmdline/env or open `/proc/<pid>/fd/*` symlinks (e.g., redirected stdout pointing to `scratch/HYGIENE_AUDIT_qwen.log`, `LANE2_FINISH_qwen.log`, `CORPUS_PASS105_r2_qwen.log`) so EVERY worker gets a crystal-clear human task label (e.g., `LANE2_FINISH`, `HYGIENE_AUDIT`, `CORPUS_PASS105`) AND live log size + seconds since last log write (`heartbeat age`, flagging `STALL?` if >180s unchanged)!
   - **Output modes:**
     - `--json`: clean machine-readable JSON array + summary counts by harness (`{total, by_harness, gpu_lock, workers: [...]}`)
     - `--bar`: compact single-line summary for the OS top bar (e.g., idle: `◈ 0` | active: `◈ 3 · Q:2 C:1` or `◈ 3 · qwen×2 claude×1`) + structured tooltip / status class (`idle`, `active`, `claude-active`, `gpu-active`)
     - `--waybar`: JSON `{"text": ..., "tooltip": ..., "class": ...}`
     - `--hud`: crisp, high-contrast live ANSI table (1s refresh loop, press `q` to quit, `r` to refresh) showing Harness | Model | Task | PID | Elapsed | CPU% | RAM | Log KB / Heartbeat Age | GPU/Lock.

2. **Always-On OS Top-Bar Widget (visible on BOTH `DP-3` and `eDP-1`, even when `cockpit-stage` is killed or `eDP-1` is off!):**
   - Integrate using the EXACT mechanism documented in `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/omarchy/SKILL.md` (whether `omarchy-shell` custom bar module, Waybar custom module, or Omarchy panel plugin — check what actually renders the top bar on `DP-3` and `eDP-1` right now!).
   - Clicking the top-bar widget (AND keybinding `SUPER+SHIFT+W` in `~/.config/hypr/bindings.lua` via Omarchy's `o.bind` / `hl.dsp` syntax — verify `hyprctl reload && hyprctl configerrors` = 0 errors!) toggles a clean floating live Worker Radar HUD window (`aletheion-worker-hud`, e.g., floating `foot --app-id aletheion-worker-hud -e aletheion-worker-radar --hud` sized cleanly to fit `DP-3` `920×420` or native Qt Quick popup — floating, always readable, instant escape with `q` or `Esc`!).
   - **CRITICAL DISPLAY SAFETY:** Do NOT re-enable or alter monitor power states unexpectedly; if `hyprctl reload` is called, verify `hyprctl configerrors` is empty and leave `eDP-1` and `DP-3` on cleanly (both are currently ON for the user's showcase!). Do NOT kill `cockpit-stage` or `aletheion-console`!

3. **Upgrade `aletheion-console` Touch Deck + Fix Half-Width Header Overlap (bonus clean polish):**
   - Check `$HOME/Projects/expedition/cockpit-console/src/` (briefly!) — if it's clean & quick, wire its `SWARM · GROUND0` status chip to read `aletheion-worker-radar --json` (showing live harness+model breakdown!) and fix the `ALETHEION CONSOLE` vs `11.5pt · AGY NEO` text overlap in `Main.qml` at narrow (`~440px`) terminal widths, recompile cleanly (`0` warnings) — do NOT kill the user's live preview window; just leave the freshly compiled binary ready!

4. **Verification & Pixel Check:**
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) unit tests for `aletheion-worker-radar` (write `$HOME/Projects/expedition/tests/test_worker_radar.py`, testing cmdline parsing for `claude`, `qwen`, `vibe`, `muse`, `opencode`, `hermes`, daemon exclusion, fd log-label attribution, `--json`, `--bar`, `--waybar`, 0 bare asserts).
   - Run `aletheion-worker-radar --json` and `--bar` live right now and verify it accurately detects the currently running workers (`task-33845`, `task-33846`, `task-33847`, plus itself!).
   - Verify the OS top-bar widget actually appears live on screen using `grim -o DP-3 /tmp/radar_bar_verify.png` (and verify zero `hyprctl configerrors`!).
   - Write a concise `<=15`-line receipt to `$HOME/Projects/expedition/scratch/OS_WORKER_RADAR_RECEIPT.md` with file paths, SHA-256 prefixes, bar integration mechanism used, keybinding, live detection output, `3x -I` test count, and `grim` PNG path.

Print ONLY that <=15-line receipt on exit.
