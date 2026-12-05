# Omarchy 4.5.0 / Hyprland 0.56.2 Terminal Lag & Split-to-Fullscreen Resize Fix Receipt

**Host:** `ahraz` — ASUS ZenBook Pro Duo UX582HS (Intel Core i9-11900H 8C/16T 45W PL1, Intel TigerLake-H GT1 UHD Graphics 32-EU iGPU `/dev/dri/card2` + NVIDIA RTX 3080 Mobile `/dev/dri/card1`, 31 GiB RAM + 31 GiB `zstd` `/dev/zram0`)  
**Stack:** Omarchy `4.5.0-3`, Hyprland `0.56.2` (Aquamarine `0.15.1`), `foot 1.28.0` (sole installed terminal emulator, CPU-rendered via `libpixman-1` + `libfcft` + `wl_shm`)  
**Displays:** `eDP-1` (`3840x2160@60`, `scale=2`, intentionally `disabled=true`, `intel_backlight=0/528`), `DP-3` ScreenPad Plus (`3840x1100@60`, `scale=2`, active, `asus_screenpad=3/255`)  
**Session Safety:** Zero processes killed; active `foot` (PID `181802`), `agy` (PID `182472`), `Hyprland` (PID `1431`), `quickshell` (PID `1532`), all active swarm workers, and `eDP-1` disabled display state preserved intact. Zero files touched under `/usr/share/omarchy/`.

---

## 1. Root-Cause Diagnosis

### Symptom A — Sudden Severe Terminal Lag Right Now
Four compounding live bottlenecks were active simultaneously (zero non-swarm runaway/orphan processes found):

1. **Equal-Priority (`nice=0`) CPU Saturation + Severe Thermal Throttling (Primary):**
   - Baseline load average **`13.11–13.57`**, `vmstat` runnable queue **`r = 14–18`**, CPU `us=79–81% / sy=7% / id=12–13%`, `cpu PSI some avg10 = 5.38%`.
   - Active swarm compute batch jobs were all running at **`nice=0`** (same CFS/EEVDF priority as `Hyprland`, `foot`, and `agy`):
     - `probe_qwen4_sililoop.py --workers 6` (`PID 2811961` + 6 workers `2812023/2812026/2812027/2812028/2812029/2812030`) = **~580% CPU** + ~3.8 GiB RSS + ~2.5 GiB swap.
     - `compile_aletheia_corpus.py` (`PID 2814732` / `2838195`) = **~89–97% CPU**.
     - `leanchecker --fresh Sop12ZeroDrop` (`PID 2817991/2824353/2830530`) = **~95–98% CPU**.
     - `tests/run_all.py` + `aletheia mutate` + 4× `test_cite_witness.py` = **~400% CPU** bursts.
     - `agy --dangerously-skip-permissions` (`PID 182472`, uptime 22h50m) = **30.5% CPU**.
   - CPU package at **`89–91°C`** (`TCPU=91°C`, `acpitz=90°C`, `x86_pkg_temp=89°C`), triggering continuous Intel package thermal throttling: `package_throttle_count = 1,194,628` (**2,970.3 s cumulative**, single stalls up to **144 ms**).
   - Hyprland `hyprland.log` recorded direct input-lag faults:
     - `[libinput] event3 - AT Translated Set 2 keyboard: client bug: event processing lagging behind by 500ms, your system is too slow`
     - `[libinput] event5 - Logitech Wireless Mouse: client bug: event processing lagging behind by 30ms, your system is too slow`

2. **`zstd` zram Swap Eviction of `Hyprland`, `foot`, and `quickshell` (Co-Primary):**
   - `agy` (`PID 182472`) held **12.8–13.8 GiB RSS + 12.9 GiB VmSwap (~25.7 GiB total)**, filling `/dev/zram0` to **14.6–16.0 GiB uncompressed (6.76 GiB compressed via `zstd`)** under Omarchy's `vm.swappiness=150`.
   - `wayland-wm@hyprland.desktop.service` had **no cgroup memory/CPU protection** (`MemoryLow=0`, `CPUWeight=unset`), causing the kernel to evict **67% of `Hyprland` (`83.5 MB swap / 37.8 MB RSS`)**, **67% of `foot` (`63.1 MB swap / 30.8 MB RSS`)**, and **69% of `quickshell` (`235 MB swap / 103 MB RSS`)** (cgroup swap peak **970.2 MB**, live **914.4 MB**) into `zstd` zram. Interactive keystrokes and resizes suffered page-fault decompression stalls on the saturated CPU.

3. **Additional Background Polling Overhead (Identified, Read-Only/Out-of-Scope — See §5 Follow-Ups):**
   - `aletheion-therm-display-guard` (`~/.local/bin/aletheion-therm-display-guard:531-536`) runs `nvidia-smi` every 5 s even while the RTX 3080 is idle (`2 MiB / 8192 MiB`), keeping `0000:01:00.0` in PCIe `runtime_status=active` (**~8.8 W** continuous waste heat into shared laptop heatpipes + **2.0% continuous CPU = 30m40s/24h**).
   - `omarchy-hyprland-monitor-watch` + `omarchy-hyprland-monitor-clamshell` (`/usr/share/omarchy/bin/`, read-only): classifies built-in `DP-3` as an external display (`external_monitors=YES`) and, because `eDP-1` was disabled via the Display panel without `internal-monitor-disable.lua`, runs every 2 s taking **`246 ms` wall / `291 ms` CPU** per tick and invoking `hyprctl eval 'hl.monitor({ output = "eDP-1", ... })'` every 2 s.
   - `omarchy-agent-usage-agy` (`/usr/share/omarchy/bin/`, read-only): scans **7.2 GiB** under `~/.gemini/antigravity-cli/brain/` (50–84 MB `transcript_full.jsonl` files), spiking to **78% CPU / 136 MB RSS for >6 s** per widget refresh.
   - `aletheion-worker-radar --waybar` runs every 2 s (`123 ms` wall per tick).

---

### Symptom B — Chronic Slow Split-Screen <-> Fullscreen CLI Resize (UX582HS-Specific)

1. **GPU / Compositor Audit (Verified — NO `llvmpipe` / NO PCIe cross-GPU copy):**
   - Hyprland/Aquamarine primary renderer is confirmed hardware-accelerated **Intel TigerLake-H GT1 (`Mesa Intel(R) UHD Graphics (TGL GT1)`, `/dev/dri/card2`, `renderD129`, OpenGL ES 3.2, explicit sync supported)** — NOT `llvmpipe` and NOT NVIDIA cross-GPU copy.
   - **Hybrid GPU side-effect caught:** Because `AQ_DRM_DEVICES` is unset, Aquamarine also registers secondary `/dev/dri/card1` (`nvidia-drm`). Hyprland's default `cursor:no_hardware_cursors = 2` (`auto`) disables hardware cursor planes globally whenever any NVIDIA DRM backend is loaded, causing **`hardwareCursorsInUse: false` on BOTH Intel-wired panels** (`eDP-1`, `DP-3`) despite Intel `card2` advertising 4 DRM cursor planes (`Plane 165, 303, 441, 579 type 2`).
   - **UX582HS pixel budget vs typical Omarchy hosts:** TigerLake-H GT1 has only **32 EUs** driving dual 4K-wide panels (`3840x2160 @ scale=2` = 8.29M px; `3840x1100 @ scale=2` = 4.22M px) — 2×–4× the pixels of a 1080p/1440p Omarchy machine.

2. **`foot` Forced Single-Threaded CPU Rendering (`workers=0`) on 4K `scale=2`:**
   - `~/.config/foot/foot.ini` (copied from stock `/usr/share/omarchy/config/foot/foot.ini`) hardcoded **`workers=0`** (`Threads: 1` confirmed on live PID `181802`), which disables **both** multi-threaded row rasterization AND background threaded `pre-apply-damage` double-buffer copies (`man 5 foot.ini`).
   - On `DP-3` (`3840x1100 @ scale=2`, `266 cols × 28 rows` = 7,448 cells, **16.9 MiB** ARGB8888 SHM buffer) and `eDP-1` (`3840x2160 @ scale=2`, `266 cols × 61 rows` = 16,226 cells, **33.2 MiB** SHM buffer), every split <-> fullscreen toggle forces `foot` to reallocate `wl_shm` pools, reflow `10,000` scrollback lines, emit `SIGWINCH` to `agy`, and CPU-rasterize the entire 4K grid on **one single thread**.

3. **Hyprland `windowsMove` 379 ms `easeOutQuint` Animation + Active Terminal Alpha-Blending (`0.985 0.96`):**
   - Stock Omarchy `/usr/share/omarchy/default/hypr/looknfeel.lua` leaves `windowsMove` unset (`overridden: 0, enabled: -1`), inheriting `windows` (`speed = 3.79`, `bezier = easeOutQuint`, long asymptotic tail).
   - Every split <-> fullscreen transition (`SUPER+F`, `SUPER+ALT+F`, split open/close) ran **~23 frames (379 ms)** of animated 4K texture scaling while `o.transparent_window({ tag = "terminal" })` forced active terminals to `opacity = 0.985` (1.5% transparency — visually imperceptible, yet forcing full-screen 4K alpha blending on the 32-EU iGPU).
   - Note: `misc:vfr` was relocated to `debug:vfr` in Hyprland 0.55+ and is already `true` (default); `hyprctl configerrors` was `0` before and after.

---

## 2. Exact Changes Applied (All User-Scoped & Omarchy-Compliant)

### Backups Created (`$HOME/Projects/expedition/scratch/omarchy_backups/`)
| Original File | Timestamped Backup | Backup SHA-256 | New SHA-256 |
|---|---|---|---|
| `~/.config/hypr/looknfeel.lua` | `looknfeel.lua.bak.20261204_195525` | `e9a272c2c40ad7785011618c5ff8f5bdbb2bf75ba276655ab92f6a544d53da5a` | `546c14a7afa42688ff38679cdbb8acdc7b500ea159a98c6d05140be3010824a5` |
| `~/.config/foot/foot.ini` | `foot.ini.bak.20261204_195525` | `a5165f8a0a93c6d7262aaae6c00c11617ffb2f35bafca73f458b6549a9dca5cf` | `4d72d69bd0b371213eb8c2bae31eae53baad31c9bc80a6423a88775c302d1b6f` |
| `~/.config/systemd/user/wayland-wm@hyprland.desktop.service.d/60-interactive-priority.conf` | *(new user drop-in)* | *(none)* | `58ff5e634db36e5d494627de1def9e83a2705cc9766ffca2766556d4cd3b343e` |

### Exact `diff -u` — `~/.config/hypr/looknfeel.lua` (**TAKES EFFECT IMMEDIATELY**)
```diff
--- [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/omarchy_backups/looknfeel.lua.bak.20261204_195525	2026-11-04 21:12:47.000000000 -0600
+++ [REDACTED_SECRET:unix_home_path]/.config/hypr/looknfeel.lua	2026-12-04 19:55:41.296511050 -0600
@@ -53,3 +53,23 @@
 --     column_width = 0.97,
 --   },
 -- })
+
+-- Eliminate slow split-screen <-> fullscreen resize lag on UX582HS dual 4K Intel iGPU:
+-- 1. Make split/fullscreen/resize transitions instant instead of inheriting the 379ms
+--    easeOutQuint `windows` animation (avoids ~23 frames of 4K translucent scaling while
+--    foot + TUI CLIs reflow and redraw). Open/close animations remain intact.
+hl.animation({ leaf = "windowsMove", enabled = false })
+
+-- 2. Enable hardware cursor planes on Intel i915 (card2). Hyprland's default `auto` (2)
+--    disables hardware cursors globally when a secondary NVIDIA GPU (card1) is present,
+--    forcing software-cursor compositor repaints on every pointer move.
+hl.config({
+  cursor = {
+    no_hardware_cursors = 0,
+  },
+})
+
+-- 3. Make focused terminals fully opaque (1.0 vs default 0.985) to skip unnecessary
+--    full-screen 4K alpha blending while keeping inactive terminals at 0.96.
+--    Omarchy Appearance toggles (loaded afterwards) still take precedence if enabled.
+o.window({ tag = "terminal" }, { opacity = "1 0.96" })
```

### Exact `diff -u` — `~/.config/foot/foot.ini` (**TAKES EFFECT IN NEW `foot` WINDOWS**)
```diff
--- [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/omarchy_backups/foot.ini.bak.20261204_195525	2026-12-03 21:02:43.268349785 -0600
+++ [REDACTED_SECRET:unix_home_path]/.config/foot/foot.ini	2026-12-04 19:55:41.284511087 -0600
@@ -4,7 +4,9 @@
 font=JetBrainsMono Nerd Font:size=9
 pad=14x14
 initial-window-mode=windowed
-workers=0
+# Use physical core count (i9-11900H = 8C) so 4K scale=2 rendering and
+# pre-apply-damage double-buffering run multi-threaded instead of single-threaded.
+workers=8
 
 [scrollback]
 lines=10000
```

### New User Drop-In — `~/.config/systemd/user/wayland-wm@hyprland.desktop.service.d/60-interactive-priority.conf` (**APPLIED LIVE + PERSISTENT**)
```ini
[Service]
# Protect Hyprland compositor + shell responsiveness under heavy batch compute and zram swap pressure.
CPUWeight=500
MemoryLow=512M
```
Applied live without restarting Hyprland via:
```bash
systemctl --user daemon-reload
systemctl --user set-property wayland-wm@hyprland.desktop.service CPUWeight=500 MemoryLow=512M
```

### Non-Destructive Live Scheduler Priority Yield (**TAKES EFFECT IMMEDIATELY, SESSION-ONLY**)
Applied `renice -n 15` and `ionice -c 2 -n 7` to **10 active CPU-bound batch child processes** (`probe_qwen4_sililoop.py` PID `2811961` + 6 workers `2812023/2812026/2812027/2812028/2812029/2812030`, `qwen-code` `2816810`, `compile_aletheia_corpus.py` `2838195`, `test_cite_witness.py` `2844375`). Strictly excluded `Hyprland` (`1431`), `foot` (`181802`), `agy` (`182472`), and `quickshell` (`1532`), which remain at `nice=0`.

---

## 3. Immediate vs New-Window Effect Matrix & Before/After Verification

| Metric / Behavior | Before | After | Scope / Effect Timing |
|---|---|---|---|
| `hyprctl configerrors` | `0` errors (`[]`) | `0` errors (`[]`) | **Immediate** (verified after `hyprctl reload`) |
| `windowsMove` animation | `overridden: 0, enabled: -1` (inherited 379 ms `easeOutQuint`) | `overridden: 1, enabled: 0` (0 ms instant split/fullscreen) | **Immediate** (applies to current `foot` + `agy` now) |
| `cursor:no_hardware_cursors` | `int: 2` (`auto` -> disabled by NVIDIA `card1`) | `int: 0` (enabled on Intel `card2`) | **Immediate** |
| `hardwareCursorsInUse` (`DP-3` / `eDP-1`) | `false` / `false` | **`true` / `true`** (zero DRM errors in log) | **Immediate** |
| Active terminal opacity | `0.985 0.96` (full-screen 4K alpha-blend) | `1 0.96` (opaque focused terminal) | **Immediate** |
| `wayland-wm@hyprland.desktop.service` cgroup | `CPUWeight=unset`, `MemoryLow=0`, swap **`914.4 MB`** | `CPUWeight=500`, `MemoryLow=512M` (`536870912`), swap **`377.3 MB`** | **Immediate** + persists across logins |
| CPU PSI `some avg10` / 1m load | `5.38%` / `13.57` | **`1.08%` / `8.14`** (batch jobs yielded to `nice +15`) | **Immediate** |
| `foot.ini` validation (`foot --check-config`) | `workers=0` (single-threaded, `Threads: 1`) | `workers=8` (8 physical cores + threaded `pre-apply-damage`), `PASS` | **New `foot` windows** (running `foot` PID `181802` intentionally untouched) |
| Active session state (`eDP-1` / `DP-3` / `foot` / `agy`) | `eDP-1 disabled=true` (`bl=0`), `DP-3` active (`bl=3`), `foot 181802`, `agy 182472` | **100% preserved identical** (re-disabled `eDP-1` immediately post-reload) | **Verified** |

---

## 4. Rollback Commands

All edits are cleanly reversible in one step each:

```bash
# 1. Restore Hyprland looknfeel.lua
cp -a "$HOME/Projects/expedition/scratch/omarchy_backups/looknfeel.lua.bak.20261204_195525" "$HOME/.config/hypr/looknfeel.lua"
hyprctl reload && hyprctl configerrors
# (If eDP-1 was intentionally off, re-disable it: hyprctl eval 'hl.monitor({ output = "eDP-1", disabled = true })')

# 2. Restore foot.ini (applies to new foot windows)
cp -a "$HOME/Projects/expedition/scratch/omarchy_backups/foot.ini.bak.20261204_195525" "$HOME/.config/foot/foot.ini"
foot --check-config

# 3. Remove systemd user cgroup drop-in and reset live properties
rm -f "$HOME/.config/systemd/user/wayland-wm@hyprland.desktop.service.d/60-interactive-priority.conf"
systemctl --user daemon-reload
systemctl --user set-property wayland-wm@hyprland.desktop.service CPUWeight=100 MemoryLow=0
```

---

## 5. Optional Follow-Up Recommendations (Not Modified to Respect Scope/Read-Only Boundaries)

1. **Let RTX 3080 sleep in D3cold (~8.8 W cooler CPU heatpipes + 2% less CPU):** In `~/.local/bin/aletheion-therm-display-guard` (`read_cpu_gpu_temps`, lines 530–537), skip `nvidia-smi` when `/sys/bus/pci/devices/0000:01:00.0/power/runtime_status` reads `suspended` (returning `t_gpu = 0`) so idle polling doesn't wake the dGPU every 5 s.
2. **Stop the 2-second clamshell `hyprctl eval` poll when running ScreenPad-only:** When intentionally running with `eDP-1` off, using Omarchy's official toggle (`omarchy-hyprland-monitor-internal off` / `on`) creates `internal-monitor-disable.lua`, which makes `omarchy-hyprland-monitor-clamshell` short-circuit immediately instead of spending `246 ms` every 2 s.
3. **Prune/archive old `agy` transcripts when convenient:** `~/.gemini/antigravity-cli/brain/` is `7.2 GiB`, which causes Omarchy's `omarchy-agent-usage-agy` bar collector to spike CPU/RAM; restarting long-lived `agy` after the current swarm wave also reclaims its `~25.7 GiB` RSS+zram footprint and lets a new `foot` window pick up `workers=8`.
4. **Launch future heavy swarm batch jobs under `nice -n 15 ionice -c 2 -n 7`:** Prevents CPU-bound swarm workers from starving `Hyprland`, `foot`, and `agy` on the 45 W thermal envelope.
