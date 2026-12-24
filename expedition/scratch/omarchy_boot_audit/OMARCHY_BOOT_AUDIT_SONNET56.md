# Omarchy dual-screen boot audit (2026-12-22)

**Verdict: SAFE_TO_REBOOT=TRUE**, with one caveat: the iGPU pin added on Dec 8 has never been through a boot.

## Before you reboot
1. **Turn brightness up.** Right now eDP-1 is at 5/528 and DP-3 at 3/255. systemd saves this at shutdown, so the next boot would be very dim (systemd restores at about 5% at least) and could look broken.
2. **If shutdown hangs** (the RTX 3080 is wedged), hold the power button. If `nvidia-smi` still shows `ERR!` after booting, do a full power-off rather than a restart.
3. **If the screens come up black:** Ctrl+Alt+F3, log in, then
   `mv ~/.config/uwsm/env.d/20-ux582hs-igpu.conf{,.disabled} && reboot` (uwsm skips `*.disabled`).
4. **The HDMI port will not work** after this reboot. It is wired to the NVIDIA GPU, and the pin hides that GPU from Hyprland.

## What caused the wonky screens: not established
The last boot was Dec 7 15:15. Its logs show Hyprland setting both panels to their correct modes (3840x2160 and 3840x1100), with no display error that explains a symptom. The journal for the boot before it showed no display fault either. These are candidates, not proven causes:

| Candidate | Evidence | Status |
|---|---|---|
| Hyprland used both GPUs | The last boot's compositor scans card1 (NVIDIA) and card2 (Intel); the live process still holds card1 and `/dev/nvidia0`. NVIDIA registered its DRM device before i915. | Addressed on Dec 8 by `~/.config/uwsm/env.d/20-ux582hs-igpu.conf` (not by this audit). Not boot-tested. |
| Thermal/display daemon started before the compositor | Started 15:15:19; Hyprland started 15:15:20-21 | Fixed here. The script tolerates a missing compositor, so this is hardening. |
| Disk-unlock splash across two panels | `quiet splash` with two internal panels | Speculative; not changed. |

If it happens again, note what you see (black panel, wrong position, dim, wrong touch target) and at which stage.

## Checks that came back clean
- **Legacy `.conf` conflict:** none at runtime. There is no `hyprland.conf`, Omarchy loads `hyprland.lua`, and nothing sourced `aletheia-zenbook-duo.conf`.
- **Connector names:** eDP-1 and DP-3 are both on the Intel GPU (card2). DP-3 is not an MST name. `desc:` rules were not adopted because the helper scripts, window rules and touch mapping all use `DP-3`.
- **Fallback rule:** present (`output = ""`, preferred, auto).
- **Layout:** eDP-1 at 0x0, scale 2 (1920x1080 logical); DP-3 at 0x1080, scale 2. No gap or overlap.
- **Touch/stylus:** elan9008 maps to eDP-1 and elan9009 to DP-3; all four device names exist. Physical touch accuracy was not tested.
- **NVIDIA env:** Omarchy's `nvidia.lua` forces NVIDIA GLX/VA-API only if NVIDIA is the boot GPU. Intel is (`boot_vga=1`).
- **Autostart:** `autostart.lua` is empty; nothing launches `aletheia-deck` at boot.
- **Omarchy toggles:** no monitor-disabling toggle is present.

## Changes applied
Backups and `SHA256SUMS` are in `backups/`.

### 1. `~/.config/systemd/user/aletheion-therm-display-guard.service`
```diff
 [Unit]
 Description=Aletheion HQ Hysteretic Thermal-Display Governor (UX582HS OLED + ScreenPad Plus)
+PartOf=graphical-session.target
 After=graphical-session.target
@@
 [Install]
-WantedBy=default.target
+WantedBy=graphical-session.target
```
Then `daemon-reload` and `reenable`; the enablement link moved from `default.target.wants` to `graphical-session.target.wants`. The running daemon was not restarted.
Undo: `cp backups/aletheion-therm-display-guard.service ~/.config/systemd/user/ && systemctl --user daemon-reload && systemctl --user reenable aletheion-therm-display-guard`
If this unit is installed from one of your repos, a reinstall would overwrite the fix.

### 2. Removed `~/.config/hypr/aletheia-zenbook-duo.conf`
It was not loaded. It described a different layout (`eDP-2`, scale 1.5, y=1440), so sourcing it by mistake would have broken the screens.
Undo: `cp backups/aletheia-zenbook-duo.conf ~/.config/hypr/`

No `.lua` file was edited, and `hyprctl reload` was not run.

## RTX 3080 failure
The literal string `GPU_NEEDS_RESET` did not turn up; the kernel reports `NV_ERR_RESET_REQUIRED`.

| Time (Dec 11) | Kernel log |
|---|---|
| 21:04:23 | `GSP failed to halt with GFW_BOOT`; wait for GFW boot failed (0x65) |
| 21:04:29-46 | `Xid 119`: GSP RPC timeouts (first caller `nvidia-smi`) |
| 21:04:46 | `Xid 154`: recovery action set to PF FLR |
| 21:04:47 on | `Reset required`, repeating until now |

**Inference:** the GPU failed to re-initialise while waking from runtime power-off (D3), and `nvidia-smi` was the call that found it. Runtime D3 is enabled (fine-grained). A similar GFW-boot-then-Xid-119 sequence appears on Nov 28 21:06.

**This matters for the iGPU pin.** It is meant to let the RTX 3080 sleep more, which means more wake cycles and possibly more of this failure. If it recurs, one option is to disable runtime D3 (`options nvidia NVreg_DynamicPowerManagement=0x00` in `/etc/modprobe.d/`, then rebuild the initramfs). It costs idle power and heat. Not applied.

## Noticed, not changed
- The guard state has `manual_override: pin-on`, which pauses automatic thermal shedding of DP-3. `~/.local/bin/aletheion-display auto` re-enables it.
- `aletheia-toroid-watchdog.service` is in a failed state. It is not a display unit and was not investigated.

## Verification
- `hyprctl configerrors`: empty (0 errors).
- `luac -p`: all six `.lua` files pass.
- `systemd-analyze --user verify`: passes for the edited unit.
- `hyprctl monitors -j`: eDP-1 3840x2160 at 0,0 and DP-3 3840x1100 at 0,1080; both scale 2, enabled, DPMS on.
- uwsm's `prepare-env.sh` sources `~/.config/uwsm/env.d/*`; sourcing the pin file by hand gives `AQ_DRM_DEVICES=/dev/dri/card2`.
- Not verified: an actual boot.
