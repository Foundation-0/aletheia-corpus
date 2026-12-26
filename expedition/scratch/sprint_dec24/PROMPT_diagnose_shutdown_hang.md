Diagnose why this Linux laptop (Arch / Omarchy / Hyprland, ASUS ZenBook Duo with `asus_screenpad` + Intel iGPU + NVIDIA RTX 3080 Laptop GPU) hangs on **every** shutdown and reboot right after turning the screens off, forcing a hard power-button shutdown.

### Hard Constraints
1. **STRICTLY READ-ONLY:** Do NOT modify any system files, `/etc/*`, bootloader entries, kernel parameters, or `~/.config/*`. Diagnose thoroughly and present concrete evidence + safe, reversible fix options for the user to approve.
2. **ZERO GPU** (`CUDA_VISIBLE_DEVICES=""`).
3. Read `$HOME/.gemini/config/skills/omarchy/SKILL.md` briefly if relevant to Omarchy's boot/shutdown/display hooks.

### Diagnostic Checklist
1. Inspect hardware & kernel environment:
   - `uname -a`, `cat /proc/cmdline`, `/sys/class/dmi/id/{sys_vendor,product_name,bios_version,bios_date}`, `lspci -nnk | grep -A3 -E 'VGA|3D|Display|XHCI|Audio|Network'`
   - Installed NVIDIA & ASUS packages/modules: `pacman -Qs 'nvidia|asus|limine|systemd-boot|grub|mkinitcpio|omarchy'`, `lsmod | grep -iE 'nvidia|asus|i915|xe|xhci|tpm|thunderbolt|bt'`
2. Inspect previous boot shutdown logs across the last 3 boots (`journalctl -b -1`, `-b -2`, `-b -3`):
   - Check the final 60 lines of each shutdown sequence (already observed: systemd cleanly unmounted `/boot`, `/home`, flushed journal at `02:13:06` — verify whether ALL recent shutdowns reach kernel handoff after `home.mount` / `systemd-shutdown`, OR if a specific systemd service/hook/device/NVIDIA persistence/suspend/powerd daemon hangs!).
   - Check `journalctl -b -1 -p warning..emerg` around shutdown AND boot (`nvidia`, `NVRM`, `ACPI`, `PCIe`, `rtd3`, `asus_wmi`, `xhci`, `i915`, `ucsi`, `tpm`).
   - Check `/etc/systemd/system.conf`, `/etc/systemd/system.conf.d/*`, `/etc/modprobe.d/*`, `/etc/udev/rules.d/*`, `/etc/mkinitcpio.conf`, bootloader config (`/boot/limine.conf` or `/boot/loader/entries/*` if readable), and `~/.config/hypr/` shutdown/exit hooks if any exist.
3. Determine the **exact root cause** (distinguishing cleanly between: (a) kernel-level ACPI/PCIe/NVIDIA D3cold/reboot-vector hang post-`systemd-shutdown`, (b) `nvidia-drm` / `nvidia-powerd` / `nvidia-persistenced` / `rtd3` teardown hang, (c) `asus-wmi` / `asus_screenpad` / `xhci_hcd` / USB-C `ucsi_acpi` hang, or (d) an Omarchy/Hyprland hook or systemd shutdown timeout).
4. Write a crystal-clear, evidence-backed receipt (`<=35L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/SHUTDOWN_HANG_DIAGNOSIS_RECEIPT.md`:
   - Exact hardware/kernel/NVIDIA/bootloader fingerprint,
   - Exact smoking-gun evidence from `journalctl -b -1/-2/-3` and `/etc/modprobe.d` / `/proc/cmdline`,
   - Ranked **Recommended Fix (Option A)** + **Two Distinct Alternates (Option B & C)** (reversible kernel cmdline / modprobe / systemd-shutdown drop-in, plus exact 1-command safe test procedure so the user can test cleanly without risk of an unbootable system!).
