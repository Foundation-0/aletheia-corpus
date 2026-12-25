# Shutdown/reboot hang: diagnosis, 2026-12-25 (read-only; no fix applied or tested)
**Machine:** ASUS UX582HS, BIOS .303 (2022-04-21) · 7.2.15-1-omarchy · RTX 3080M `10de:249c` + TigerLake iGPU · nvidia-open-dkms 615.78.08 · Limine 12.9.4 (UKI) · systemd 262
**Config:** cmdline `quiet splash loglevel=0` (hides shutdown text), no nvidia params; `nvidia_drm modeset=1`; runtime D3 **fine-grained**; powerd/persistenced disabled
## Cause (strong correlation; hang point is inferred)
NVIDIA GSP firmware wedges during use; the driver then most likely blocks tearing down the dead GPU at shutdown.
- Chain: `gpu_suspend.c:221` assert → ~1 s later GSP stops answering → 6 s RPC timeout `Xid 119` (`nvidia-smi`) → `Xid 154` reset required, never done.
- Wedged boots (journal -b -8,-5,-3,-2,-1; assert precedes 4 of 5, not -5). No system suspend in them, so runtime D3 is the suspected trigger.
- -b -1/-2/-3: `Xid 119` at 12-25 01:40 / 12-24 14:00 / 12-11 21:04; each shutdown logs `gmmu_walk.c:842` + `GCx pre-requisite ... 0x62`.
- Reboots, last entry → next boot: not wedged (-10, -9) **26 s, 25 s**; wedged (-8,-5,-2,-1) **4, 23, 11, 2 min**.
- Limit: -1/-2/-3 reach `/boot`/`/home` unmount, then journald stops. Arrival at `systemd-shutdown`/kernel is **not** provable from logs.
- Unlikely: asus_wmi/xhci/ucsi (no errors at shutdown); hooks (none); `user@1000` 5 s timeout (killed, sequence continues). Hyprland segfault and ACPI `\CTDP` also occur unwedged.
- **Would disprove it:** any hang from a boot with no Xid. You report *every* shutdown hangs; -7/-6 poweroffs (no Xid) can't be judged from logs.
## Test first (changes nothing; save work)
`journalctl -k -b 0 | grep -c 'NVRM: Xid'` (was 0 when checked) then `systemctl reboot`. Should complete. If it hangs, this diagnosis is wrong or incomplete.
## A (recommended, prevention): disable runtime D3. Cost: more idle power/heat
Trial, gone on reboot, apply while healthy: `echo on | sudo tee /sys/bus/pci/devices/0000:01:00.0/power/control`
Run for several days (wedges took 4 h to 4 days): `journalctl -k -b 0 | grep -c 'Xid.*119'` should stay 0.
Persist: `echo 'options nvidia NVreg_DynamicPowerManagement=0x00' | sudo tee /etc/modprobe.d/zz-nvidia-rtd3-off.conf && sudo limine-mkinitcpio`
Undo: `sudo rm /etc/modprobe.d/zz-nvidia-rtd3-off.conf && sudo limine-mkinitcpio`. Rebuilds the boot image: first confirm Limine shows a Snapshots entry (/boot unreadable to me).
## B (escape hatch for reboot only): skip driver teardown when wedged
Try by hand on a wedged boot (kills everything at once): `sudo sh -c 'sync; echo s >/proc/sysrq-trigger; echo u >/proc/sysrq-trigger; sleep 3; echo b >/proc/sysrq-trigger'`
Install: `printf '%s\n' '#!/bin/sh' '[ "$1" = reboot ] || exit 0' "dmesg | grep -qE 'GCx pre-requisite|NV_ERR_RESET_REQUIRED' || exit 0" 'sync; echo s >/proc/sysrq-trigger; echo u >/proc/sysrq-trigger; sleep 3; echo b >/proc/sysrq-trigger' | sudo install -m755 /dev/stdin /usr/lib/systemd/system-shutdown/zz-nvidia-wedge`
Undo: `sudo rm /usr/lib/systemd/system-shutdown/zz-nvidia-wedge`. Does not fix poweroff (reboot, then power off) or a hang before the hook runs.
## C (weakest, may reduce exposure): pause GPU polling
`systemctl --user stop aletheion-therm-display-guard` (undo: `start`). **Also stops your OLED/thermal governor.** `aletheion-display` and `-worker-radar` also call `nvidia-smi`.
It polls every 5 s; `nvidia-smi` hit the timeout, but that does not show it caused the wedge.
## Optional: capture the hang point on a wedged boot
`sudo sh -c 'echo Y >/sys/module/kernel/parameters/initcall_debug; dmesg -n 8'; systemctl reboot`, press Esc, photograph the last line (screen may blank first).
