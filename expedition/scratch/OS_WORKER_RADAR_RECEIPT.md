# OS WORKER RADAR — FINAL VERIFY RECEIPT · 2026-12-01 · qwen4-max (single agent, no subagents)
1. Scanner `~/.local/bin/aletheion-worker-radar` sha256 `1b31a51af15d07e2` · stdlib `-I -S -B` · 0 bare asserts.
2. `~/Projects/expedition/tests/test_worker_radar.py` sha `72757105c8137a1e` · 3x -I (`-B` / `-O -B` / `-B -W error`): 52/52 OK each, 0 failures.
3. Bar widget `~/.config/omarchy/plugins/aletheia.worker-radar/BarWidget.qml` sha `3417207a11531f63` · shell.json `right` section (omarchy.agents ↔ omarchy.bluetooth) · 2 s `--waybar` poll.
4. Click: L = toggle HUD `~/.local/bin/aletheion-worker-hud`, R = refresh now, hover = sanitized worker tooltip · hotkey `SUPER+SHIFT+W` in `~/.config/hypr/bindings.lua` sha `6ee81c66c5ae850b`.
5. Live `--bar`: `◈ 5 · qwen×3 antigravity×1 claude×1` · `--json`: total=5, class=claude-active, gpu_lock.held=false (qwen: WAVE35_2611_34816 / RADAR_FINAL_VERIFY / ALETHEION_OS_PR; agy coordinator gemini-4-neon-xhigh; claude TUI).
6. `hyprctl configerrors`: 0 errors · pixel proof: /tmp/radar_bar_verify.png + /tmp/radar_bar_final.png (red ◈5 live on DP-3 bar, 10:59 local).
7. Header overlap FIXED in `cockpit-console/src/Main.qml` sha `b04a5dada5f7af3f`: pt/scrollback/cols pills gated ≥620/700/560 px strip width, title ElideMiddle + gap>48 guard (no ALETHEION CONSOLE vs 11.5pt overlap at ~440 px).
8. `--json` wiring DONE: `cockpit-console/src/status_probe.cpp` sha `c08be031141d14d5` scanRadar→parseRadarFeed→SWARM·GROUND0 chip · `make -C cockpit-console/build`: 0 warnings (-Wall -Wextra) · running window PID 1912784 NOT killed, fresh binary ready.
9. C++ `cockpit-console/tests/tst_console.cpp` sha `2f50a2cfcf326e6e`: fixed NUL-truncated cmdline literals (const char* → QByteArrayLiteral) + regenerated stale build-tests Makefile via qmake6 · 7/7 pass (was 6 pass / 1 fail).
10. eDP-1 `disabled: true` (restored via sanctioned runtime `hyprctl eval 'hl.monitor({output="eDP-1",disabled=true})'`; was re-enabled by prior session's `omarchy system wake`→clamshell) · DP-3 awake dpms=1, asus_screenpad 38/255 ≥ 3.
11. Caveat: `~/.config/hypr/monitors.lua` left untouched (user dual config); any reload/clamshell wake re-applies dual — re-run the eval disable afterwards.
