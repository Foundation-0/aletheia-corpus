# OS Display, Unclean Reboot & Lagginess Diagnostic and Cleanup Report (2026-12-08)

## Executive Summary
- **Hardware / OS:** ASUS ZenBook Pro Duo UX582HS (Intel TigerLake-H `i915` driving `eDP-1` 3840x2160@60 + `DP-3` 3840x1100@60; NVIDIA RTX 3080 Mobile `nvidia-open` 615.78.08 headless), Omarchy Linux `7.2.15-1-omarchy`, Hyprland via UWSM/SDDM.
- **Root Causes of Lagginess (All Proven Live):**
  1. **CPU clamped to 1.22 GHz (`power-saver`/`quiet`/`EPP=power`) on AC:** `~/.local/state/omarchy/powerprofiles/ac` saved `power-saver` (Dec 7 11:25), overriding `asusd` on boot/AC and starving Hyprland (`libinput` lag up to `339 ms`).
  2. **`aletheion-therm-display-guard` burned `5.7%` continuous CPU (`1h 03m 30s` over 18h36m):** `Dp3WakeReconciler` polled `/sys/class/backlight/asus_screenpad/actual_brightness` at 5 Hz while asleep (and 1 Hz awake); live benchmark proved each read blocks **`21.50 ms`** in the ASUS ACPI/WMI EC driver (477x slower than `brightness` at `0.045 ms`). It also ran `nvidia-smi` every 5s, preventing GPU RTD3 sleep.
  3. **RAM exhaustion (`MemAvailable=3.5 GiB`, `8.0 GiB` zram, kernel `order:0 page allocation failure`):** `agy` (PID 15544, untouched) holds **`15.13 GiB RSS` + `4.70 GiB Swap` = `19.83 GiB`** across 18h20m / 1,442 historical swarm workers; `/tmp` (`tmpfs`) held **`2.3 GiB`** of orphaned `claude-1000` (`2.2 GiB`) and `opencode` (`114 MiB`) scratch files.
  4. **Bar telemetry I/O & CPU storms:** `omarchy-agent-usage-agy` re-parses all `1,515` `transcript.jsonl` files (`8.7 GB` in `brain/`) in Python (`93%` CPU, `505 MiB` RSS, `57 MB/s` encrypted Btrfs reads for ~39s per refresh); `aletheia.worker-radar` ran a `118 ms` Python scan every `2s` (~`6%` continuous CPU).
- **Root Causes of Unclean Reboot & Blank Screens on Boot/Wake (Proven):**
  1. **`NVreg_PreserveVideoMemoryAllocations=1` active while `nvidia-{suspend,hibernate,resume}.service` are ALL `disabled`:** Boot `-1` suffered 8 rapid lid-close `s2idle` cycles (`omarchy-sleep-lock.service` failed each time; `NVRM: rm_power_source_change_event status=0x11`) and ended in a hard power-cut at `Dec 07 15:09:50` (`asus_wmi: Unknown key code 0x6a`, zero shutdown logs).
  2. **Dual-GPU DRM race & `AQ_DRM_DEVICES` unset:** Early initramfs loads `nvidia_drm` (`fbdev=Y`) before `i915`, so headless NVIDIA takes `/dev/dri/card1` (`Cannot find any crtc or sizes`) and Intel iGPU takes `/dev/dri/card2` (plus unused `xe` loads). Without `AQ_DRM_DEVICES`, Hyprland opens BOTH cards (holding 9 FDs on NVIDIA, keeping RTX 3080 awake `99.95%` of uptime at ~13W idle) and risks blank screens on boot/SDDM.
  3. **Zero/near-zero backlight saved on idle reboot:** `aletheia.screen-sleep` cuts `asus_screenpad=0` (and `intel_backlight` was `5/528 = 0.95%` live); `systemd-backlight` persists those values across reboot. Also `aletheion-brightness-sync` wrote `display_state.json` instead of `display_guard.json`.
- **Live Fixes Applied Now (0 protected procs killed; 0 reboots; backups in `~/.local/state/aletheion/backup-dec08/`):**
  - Switched AC power profile `power-saver -> balanced` (`4.5 GHz` boost restored; load avg `9.44 -> 3.12`).
  - Reclaimed **`2.3 GiB` RAM** from orphaned `/tmp/claude-1000` + `/tmp/opencode` and cleanly stopped idle orphan `opencode.exe` (`PID 1425705`, `130 MiB`); `MemAvailable` rose **`3.5 -> 6.8 GiB`**, `Swap` fell **`8.0 -> 5.2 GiB`**, `psi/memory` fell **`4.61 -> 0.66`**.
  - Patched `aletheion-therm-display-guard` (11/11 `--self-test` PASS): wake thread dropped **`4.6% -> 0.0%` CPU** (`0` ticks/6s), total daemon **`5.7% -> 0.2%`** (`<0.05%` GPU-idle), RTD3-safe GPU polling; fixed `aletheion-brightness-sync` state path + flock.
  - Tuned `aletheia.worker-radar` (`2s -> 10s`) and `omarchy.agents` (`refreshIntervalSec: 900 -> 3600`); pinned future Hyprland sessions to Intel iGPU via `~/.config/uwsm/env.d/20-ux582hs-igpu.conf` (`AQ_DRM_DEVICES=/dev/dri/card2`).
- **Remaining User Actions (`sudo` + convenient reboot):** See Section 4 for copy-pasteable commands (enable NVIDIA sleep services, load `i915` before `nvidia_drm` + `blacklist xe` + `fbdev=0`, raise `vm.min_free_kbytes`, remove `4.2 GB` `leanchecker` core dumps, disable `asusd` AC/DC profile fight, and restart `agy` after current wave finishes).

---

## 1. Unclean Reboot & Blank-Screen Forensic Analysis

### 1.1 Boot & Shutdown History (`journalctl --list-boots`)
| Boot | Start (CST) | End (CST) | Gap to Next | Shutdown Status |
|---|---|---|---|---|
| `-6` | Nov 24 04:19:23 | Nov 27 05:01:13 | `25s` | Clean systemd unmount |
| `-5` | Nov 27 05:01:38 | Nov 28 23:26:02 | `4m 01s` | Clean systemd unmount |
| `-4` | Nov 28 23:30:03 | Nov 29 08:29:13 | `44m 29s` | Clean systemd unmount |
| `-3` | Nov 29 09:13:42 | Dec 03 19:04:35 | `3m 36s` | Clean systemd unmount |
| `-2` | Dec 03 19:08:11 | Dec 07 10:31:18 | `22m 55s` | Clean systemd unmount |
| `-1` | Dec 07 10:54:13 | Dec 07 15:09:50 | `5m 27s` | **UNCLEAN — zero shutdown logs (hard hang / forced power-off)** |
| `0` | Dec 07 15:15:17 | active | — | Current boot (`up 18h36m`) |

**Proven Boot `-1` timeline:**
- `13:50:35`: Lid closed -> `omarchy-shell` logged `qt.qpa.wayland: There are no outputs - creating placeholder screen` -> `systemd-logind` entered `s2idle` suspend.
- `13:52:20`–`14:29:41`: **8 consecutive suspend/resume cycles** (every 30–180s). On every wake, `omarchy-sleep-lock.service` failed with `status=1/FAILURE` (`systemd-inhibit: The operation inhibition has been requested for is already running`), and at `14:29:39` the kernel logged `NVRM: rm_power_source_change_event: Failed to handle Power Source change event, status=0x11`.
- `14:58:45`–`14:58:46`: On AC plug-in, `asusd` set `Performance` (`14:58:45`), `nvidia-powerd` started with `ERROR! DC power limits table is not supported` / `ERROR! Failed to get SysPwrLimitGetInfo!!`, and 1 second later (`14:58:46`) `platform_profile` flipped back to `Power` (`quiet`) due to Omarchy's `powerprofiles/ac = power-saver`.
- `15:09:48`–`15:09:50`: Last journal entries before complete silence were `kernel: asus_wmi: Unknown key code 0x6a` (twice). `/var/lib/systemd/backlight/` mtimes are still `Dec 07 10:31` (from Boot `-2`), proving Boot `-1` never executed systemd shutdown.
- **Inference (clearly separated from proof):** The 3.5–5.5 min gaps after boots `-5`, `-3`, and `-1`, combined with silent cmdline (`quiet splash loglevel=0 systemd.show_status=false`) and dual-GPU DRM init order below, match user reports of reboot stalls / blank screens requiring hard power cycles.

### 1.2 Proven Blank-Screen & Reboot Failure Mechanisms
1. **NVIDIA VRAM preservation enabled WITHOUT systemd sleep hooks (Proven):**
   - `/usr/lib/modprobe.d/nvidia-utils.conf` sets `options nvidia NVreg_PreserveVideoMemoryAllocations=1` (verified live in `/sys/module/nvidia/parameters/NVreg_PreserveVideoMemoryAllocations = 1`).
   - `systemctl list-unit-files` shows `nvidia-suspend.service`, `nvidia-hibernate.service`, `nvidia-resume.service`, and `nvidia-suspend-then-hibernate.service` are **ALL `disabled`**.
   - Without these units calling `/usr/bin/nvidia-sleep.sh`, NVIDIA VRAM state is not properly saved/restored across `s2idle` sleep/wake, risking GPU/display wedging after lid-close cycles like Boot `-1`.
2. **Dual-GPU DRM probe order & missing `AQ_DRM_DEVICES` (Proven):**
   - `/etc/mkinitcpio.conf.d/nvidia.conf` early-loads `nvidia nvidia_modeset nvidia_uvm nvidia_drm` before `i915`.
   - Kernel boots with `card1` = NVIDIA RTX 3080 (`0000:01:00.0`, only disconnected `HDMI-A-1`; kernel logs `nvidia 0000:01:00.0: [drm] Cannot find any crtc or sizes`), `card2` = Intel TigerLake-H `i915` (`0000:00:02.0`, both `eDP-1` and `DP-3`), plus unused `xe` (`5.2 MiB`) also loaded.
   - `nvidia_drm.fbdev=Y` is enabled by default on driver 615 / kernel 7.2, causing redundant framebuffer probing on a headless dGPU during Plymouth/early KMS.
   - Because `AQ_DRM_DEVICES` was unset in UWSM/Hyprland, Hyprland opened **both** `card2` and `card1` (holding 9 open FDs to `/dev/dri/card1`, `/dev/dri/renderD128`, `/dev/nvidia0`, `/dev/nvidiactl`). This both exposes SDDM/Hyprland to DRM primary-card races on boot and prevented RTX 3080 PCI RTD3 suspend (`runtime_active_time = 66,749,885 ms` vs `runtime_suspended_time = 34,491 ms` -> **99.95% active** at ~13W / 62°C idle!).
3. **Zero / near-zero backlight persistence across idle reboot (Proven):**
   - `aletheia.screen-sleep` runs `aletheion-display sleep-all` after 180s idle, cutting `asus_screenpad` hardware brightness to `0`. Live reading during diagnostic was `asus_screenpad: cur=0 actual=0 max=255` and `intel_backlight: cur=5 actual=0 max=528` (`0.95%`).
   - If reboot occurs while idle/dimmed, `systemd-backlight@backlight:asus_screenpad` saves `0` (and `intel_backlight` saves `5`), restoring pitch-black/near-black screens on boot until manual brightness/wake intervention.
   - Also found state-file bug: `~/.local/bin/aletheion-brightness-sync` wrote `saved_screenpad_brightness` to `display_state.json`, whereas `aletheion-display` and `aletheion-therm-display-guard` read `display_guard.json` (which was stuck at `saved_screenpad_brightness: 3`, i.e., 1% brightness!).
4. **Silent boot cmdline & shutdown timers (Proven):**
   - `/etc/limine-entry-tool.d/omarchy-defaults.conf` sets `quiet splash loglevel=0 systemd.show_status=false` (so any boot/reboot stall displays only a black screen).
   - `asus-shutdown.service` (`PID 1293`, from `asusctl`) holds a `shutdown` delay inhibitor with `SendSIGKILL=no` and `TimeoutStopSec=45`.
   - `/etc/systemd/system.conf.d/10-faster-shutdown.conf` sets `DefaultTimeoutStopSec=5s` for PID 1, but `/etc/systemd/user.conf.d/` has no `DefaultTimeoutStopSec` drop-in (user services default to 90s).
5. **Continuous ACPI/WMI Embedded Controller hammering (Proven):**
   - `aletheion-therm-display-guard` executed `asus_screenpad/actual_brightness` (`21.5 ms` synchronous ACPI/WMI EC call) at 5 Hz while screens were asleep (>300,000 EC calls/day), contending on the same ASUS EC bus used by hotkeys, backlight, and ACPI power transitions.

---

## 2. Lagginess, Memory, CPU & Crash Diagnostics

### 2.1 Before vs After Live Measurements
| Metric | Before Fixes (09:42 CST) | After Live Fixes (09:52 CST) | Root Cause / Action |
|---|---|---|---|
| AC Power Profile | `power-saver` / `quiet` / `EPP=power` | **`balanced` / `balanced` / `EPP=balance_power`** | Fixed `~/.local/state/omarchy/powerprofiles/ac` via `omarchy-powerprofiles-set ac balanced` |
| Active CPU Freq | `1,228 MHz` (clamped) | **`4,500–4,512 MHz`** turbo active | Unlocked from `quiet`/`power` clamp |
| Load Average (1m / 5m / 15m) | `5.25 / 9.31 / 9.44` | **`3.12 / 4.63 / 6.97`** | Unthrottled CPU + eliminated polling storms |
| `MemAvailable` | `3.5 GiB` | **`6.5–6.8 GiB`** (`+3.0–3.3 GiB`) | Reclaimed `/tmp/claude-1000` (`2.2 GiB`), `/tmp/opencode` (`114 MiB`), idle `opencode.exe` (`130 MiB`) |
| `Swap` used (`zram0`) | `8.0 GiB` | **`5.2 GiB`** (`-2.8 GiB`) | Pressure relief from tmpfs reclamation |
| `/tmp` (`tmpfs`) usage | `2,358 MiB` (`15%`) | **`43 MiB` (`1%`)** | Removed verified orphaned dirs (0 open FDs, 0 `claude` procs) |
| PSI memory (`some avg10 / avg300`) | `0.17 / 4.61` (`full 4.51`) | **`0.66 / 2.65`** | No new kernel `page allocation failure` |
| `aletheion-therm-display-guard` CPU | **`5.7%`** (`1h03m30s` / 18h36m; wake thread `4.6%` / `33 ticks/5s`) | **`0.2%` total; wake thread `0.0%` (`0 ticks/6s`)** | Eliminated `21.5 ms` ACPI EC polling while asleep/steady + RTD3-safe GPU polling |
| `aletheia.worker-radar` poll | Every `2s` (`118 ms/run` ≈ `6%` CPU) | **Every `10s`** (`5x` reduction) | Edited `~/.config/omarchy/plugins/aletheia.worker-radar/BarWidget.qml` |
| `omarchy.agents` refresh | Every `900s` (`39s` @ `93%` CPU / `505 MiB` / `57 MB/s`) | **Every `3600s`** (`4x` reduction) | `omarchy bar set omarchy.agents refreshIntervalSec 3600 --json` |

### 2.2 Live `asus_screenpad` Sysfs Benchmark (Proven)
```
asus_screenpad/actual_brightness:  avg = 21.500 ms/read   (synchronous ACPI/WMI EC transaction!)
asus_screenpad/brightness:         avg =  0.045 ms/read   (477x faster cached sysfs value)
intel_backlight/actual_brightness: avg =  0.036 ms/read
```
At `WAKE_POLL_ASLEEP_S = 0.2` (5 Hz), `Dp3WakeReconciler.tick()` spent `5 × 21.5 ms = 107.5 ms/s` (`~10.8%` of one core in kernel `stime`) reading `actual_brightness` while screens were DPMS-off, even though `decide_wake_action()` immediately returned `primary_asleep` without using the value.

### 2.3 `agy` (PID 15544) Memory Analysis (Read-Only — Untouched)
- **`/proc/15544/smaps_rollup`:** `VmRSS = 15,866,460 kB` (`15.13 GiB`), `Private_Dirty / Pss_Anon = 15,824,088 kB` (`15.09 GiB`), `AnonHugePages = 5.81 GiB`, `VmSwap = 4,928,560 kB` (`4.70 GiB`), `VmPeak = 23.47 GiB`, `38` threads, `89` open FDs, `18h20m` uptime.
- **Total anonymous heap footprint:** **`19.83 GiB`** (`62%` of 31 GiB physical RAM).
- **Disk footprint driving `omarchy-agent-usage-agy` scans:** `~/.gemini/antigravity-cli/conversations/` = `13 GB`, `brain/` = `8.7 GB` (`1,515` conversations; top session `e0430754-...` = `502 MB`; active swarm roster has `1,442` historical entries: `1,440` killed, `2` waiting).
- **Kernel `order:0 page allocation failure` (`Dec 08 09:15:51`, `09:16:04`, `09:41:15`, and prior boots `-4`, `-5`):** Triggered inside `shrink_folio_list` (`zsmalloc` compressing anonymous pages into `zram0` when `Node 0 Normal free = 23 MiB < min = 64.8 MiB` with `vm.min_free_kbytes = 67584` and `7.26 GiB` physical RAM already consumed by `zram0` compressed pools).
- **Recommendation:** Do NOT kill `agy` mid-wave. Once the current wave finishes, cleanly exit and restart `agy` (frees ~15–19 GiB immediately), and archive older `brain/`/`conversations/` folders so `omarchy-agent-usage-agy` scans finish in `<2s` instead of ~39s / 505 MiB.

### 2.4 Coredump & Crash Triage (`diagnose-crash` Skill)
- **Facts (`coredumpctl list` / `coredumpctl info 3116756`):** Dozens of `SIGSEGV` (`SEGV_MAPERR`) crashes in `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker` (Dec 5–7), plus 1 `vibe-rs` `SIGABRT` (Dec 5) and 1 `lean` `SIGABRT` (Dec 6). Three compressed dumps remain on disk in `/var/lib/systemd/coredump/` totaling **`4.2 GB`** (`2.0G + 1.9G + 313M`).
- **Backtrace (PID 3116756, Dec 07 02:24:12):** Command line was `leanchecker --help`; crashed in thread `3116824` at `#0 lean_name_eq` <- `#1 l_Lean_findOLean` <- `#2 l___private_Lean_Environment_0__Lean_readModuleDataPartsOfMod` <- recursive `Lean_importModulesCore_go`.
- **Assessment:** Upstream Lean `v4.36.0` `leanchecker` toolchain bug (note current live `leanchecker` jobs use `v4.35.0` without crashing). Not an Omarchy bug; zero user data lost.
- **Optional notification mute (NOT run unprompted):** To silence crash notifications solely for `leanchecker` (and how to undo it):
  ```bash
  omarchy-crash-mute "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker"      # silence
  omarchy-crash-mute "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker" off  # re-enable
  ```

### 2.5 Other Disk / Background Checks
- Root `/` (`btrfs` on LUKS NVMe): `337G / 952G` (`36%`, `614G` free); `/boot`: `254M / 2.0G` (`13%`).
- `journalctl --disk-usage`: `138.9M` (healthy, no bloat).
- `~/.cache`: `131G` total (`80G huggingface`, `17G uv`, `11G l2s-stage`, `8.8G mise`, `1.6G chromium`, `314M tracker3` — left untouched to preserve research model caches).
- `localsearch-3`: `0.5%` continuous CPU throwing warnings on `~/video-studio/node_modules/*.d.mts` & temporary `.wav`/`.mp4` files (optional disable/exclude in Section 4).
- `hyprctl configerrors`: clean (0 errors); monitors intact (`eDP-1` 3840x2160@60 at `0x0` scale 2, `DP-3` 3840x1100@60 at `0x1080` scale 2).

---

## 3. Safe Live Fixes Applied & Verified

Backups created prior to all edits in `~/.local/state/aletheion/backup-dec08/`:
- `aletheion-therm-display-guard`, `aletheion-brightness-sync`, `shell.json`, `BarWidget.qml`, `powerprofiles.ac`.

1. **Unthrottled AC CPU power profile (`power-saver -> balanced`):**
   - Executed `omarchy-powerprofiles-set ac balanced`.
   - Verified `platform_profile=balanced`, `epp=balance_power`, active cores boosting to `4.5 GHz`, fan ramping cleanly (`1400 -> 3400 RPM` under active GPU+Lean load).
2. **Reclaimed `2.3 GiB` RAM from `/tmp` (`tmpfs`) + stopped idle orphan `opencode.exe`:**
   - Verified 0 running `claude` processes and 0 open FDs before removing `/tmp/claude-1000` (`2.2 GiB` stale video scratchpad; final `~/video-studio/out/film_I-II_v05_share.mp4` intact) and `/tmp/opencode` (`114 MiB` from Dec 7 18:15–18:21). Left `/tmp/theta-upstream` and active runtime sockets untouched.
   - Cleanly stopped idle orphan `opencode.exe serve --service` (`PID 1425705`, `130 MiB` RSS, `0` clients on `127.0.0.1:49374`, idle since `07:19 CST`) via `SIGTERM`.
3. **Optimized `~/.local/bin/aletheion-therm-display-guard` & restarted user service:**
   - Skips `21.5 ms` `asus_screenpad/actual_brightness` ACPI EC reads whenever primary display is DPMS-asleep or DP-3 is off/disabled.
   - Uses `0.045 ms` `asus_screenpad/brightness` fast-path during steady-state awake ticks with `30s` authoritative `actual_brightness` verification cache (always reads real `actual_brightness` on wake/reload, brightness change, `0`, or WMI upper-byte flag `>255`).
   - Tuned poll intervals `0.2s -> 0.5s` (asleep) and `1.0s -> 2.0s` (awake); made `read_cpu_gpu_temps()` RTD3-aware (reads PCI `runtime_status` sysfs first, throttles `nvidia-smi` to `30s` when cool/idle, keeps `5s` when warm/shedding).
   - Verified: `compile()` OK, `--self-test` 11/11 PASS (`payload_sha256: 538058db4b0d66eb7e188381e8aadd98fc1c2ef35affcb74c785d0372153eaab`), `--once --dry-run` OK, live wake-thread CPU **`4.6% -> 0.0%`**.
4. **Fixed `~/.local/bin/aletheion-brightness-sync`:**
   - Pointed `STATE_PATH` from mismatched `display_state.json` to `display_guard.json` using the shared `.display_guard.json.lock` flock and atomic `0o600` replace, so brightness keys immediately update wake-restore brightness.
5. **Reduced Omarchy bar polling overhead:**
   - `omarchy bar set omarchy.agents refreshIntervalSec 3600 --json` (`~/.config/omarchy/shell.json`, hot-reloaded).
   - Raised `~/.config/omarchy/plugins/aletheia.worker-radar/BarWidget.qml` `Timer.interval` from `2000` -> `10000` ms (hot-reloaded).
6. **Pinned future Hyprland sessions to Intel iGPU (`AQ_DRM_DEVICES`):**
   - Created `~/.config/uwsm/env.d/20-ux582hs-igpu.conf` resolving `/dev/dri/by-path/pci-0000:00:02.0-card` (`AQ_DRM_DEVICES=/dev/dri/card2`). Validated with `bash -n` and subshell test. Takes effect on next login/reboot (allows RTX 3080 to enter RTD3 D3cold at 0W idle and eliminates Hyprland dual-GPU DRM races).

---

## 4. Remaining `sudo` & Reboot-Required Actions (Copy-Pasteable)

Run these when convenient (none will force a reboot; reboot only after your active swarm wave finishes):

```bash
# 1. Enable required NVIDIA sleep/resume units (matches NVreg_PreserveVideoMemoryAllocations=1)
sudo systemctl enable nvidia-suspend.service nvidia-hibernate.service nvidia-resume.service

# 2. Load Intel i915 BEFORE nvidia_drm in initramfs, blacklist unused `xe`, disable headless nvidia_drm fbdev
printf 'MODULES+=(i915)\n' | sudo tee /etc/mkinitcpio.conf.d/05-i915-first.conf >/dev/null
printf 'blacklist xe\noptions nvidia_drm modeset=1 fbdev=0\n' | sudo tee /etc/modprobe.d/99-ux582hs-gpu.conf >/dev/null
sudo limine-mkinitcpio

# 3. Raise kernel free-memory watermark (stops zram/shrink_folio_list order:0 allocation failures)
printf 'vm.min_free_kbytes = 262144\n' | sudo tee /etc/sysctl.d/99-zram-watermark.conf >/dev/null
sudo sysctl --system

# 4. Cap user systemd service stop timeout to 10s (matches system 5s timeout for fast reboots)
sudo mkdir -p /etc/systemd/user.conf.d
printf '[Manager]\nDefaultTimeoutStopSec=10s\n' | sudo tee /etc/systemd/user.conf.d/10-faster-shutdown.conf >/dev/null

# 5. Stop asusd from fighting Omarchy's power-profiles-daemon on AC/battery switch
#    (keeps 80% charge limit & ASUS WMI intact)
sudo sed -i \
  -e 's/change_platform_profile_on_ac: true/change_platform_profile_on_ac: false/' \
  -e 's/change_platform_profile_on_battery: true/change_platform_profile_on_battery: false/' \
  /etc/asusd/asusd.ron
sudo systemctl restart asusd.service

# 6. Reclaim 4.2 GB of stale Lean 4.36.0 core dumps
sudo rm -f /var/lib/systemd/coredump/core.leanchecker.*.zst
```

**Optional user-level follow-ups (no `sudo` needed):**
- **After current swarm wave completes:** Restart `agy` cleanly to release its `19.8 GiB` heap (`15.1 GiB` RSS + `4.7 GiB` swap), then optionally reboot to activate `AQ_DRM_DEVICES`, early `i915`, `blacklist xe`, `nvidia_drm fbdev=0`, and NVIDIA sleep units.
- **Keep AC at max burst if desired:** Run `omarchy-powerprofiles-set ac performance` (currently set to thermally safe `balanced`, which already boosts to `4.5 GHz`).
- **Restore comfortable screen brightness before rebooting** (so `systemd-backlight` never saves `0` / `5`): e.g. `~/.local/bin/aletheion-brightness-sync 40%`.
- **Optional: stop `localsearch-3` indexing noise** if GNOME file search isn't needed:
  `systemctl --user mask --now localsearch-3.service`
