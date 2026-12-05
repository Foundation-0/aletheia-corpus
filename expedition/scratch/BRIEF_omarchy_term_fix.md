# Mission: Local System & Omarchy/Hyprland Terminal Lag + Split-to-Fullscreen Resize Fix

## Mandatory First Step
Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/omarchy/SKILL.md` COMPLETELY before inspecting or modifying ANY file under `~/.config/`, `~/.config/hypr/`, `~/.config/omarchy/`, `~/.config/ghostty/`, `~/.config/alacritty/`, `~/.config/kitty/`, or `~/.config/foot/`. Follow Omarchy's official customization conventions (user override files, never breaking upstream Omarchy defaults).

## Two User-Reported Symptoms to Diagnose & Fix
1. **Sudden severe terminal lag right now:** Diagnose live CPU, RAM, swap/zram, PSI (`cpu`/`memory`/`io`), GPU (`nvidia-smi` + Intel iGPU / DRM / `dmesg` / `journalctl --user`), Hyprland compositor frame timing / clients (`hyprctl monitors`, `hyprctl clients`, `hyprctl activewindow`), and top processes (`ps aux --sort=-%cpu`, `ps aux --sort=-%mem`). Identify what is causing the sudden lag right now!
2. **Chronic slow split-screen <-> fullscreen CLI adjustment (NOT present on user's other Omarchy machine):**
   - Identify which terminal emulator is in use (ghostty / alacritty / kitty / foot / etc.), whether `tmux`/`zellij` is involved, what GPU Hyprland & the terminal are rendering on (NVIDIA RTX 3080 vs Intel iGPU / `AQ_DRM_DEVICES` / `LIBGL` / Vulkan / `llvmpipe` software fallback / PCIe cross-GPU copy!), and inspect `DP-3` (`3840x1100*`) monitor scaling/refresh/vrr/blur/shadow/animations.
   - Check specifically for:
     - **Compositor/GPU mismatch or software rendering** (e.g., terminal falling back to llvmpipe, or Hyprland on Intel while terminal renders on NVIDIA or vice-versa, or NVIDIA explicit sync / `WLR`/`AQ` DRM stalls).
     - **Hyprland animated resize `SIGWINCH` storm** (Hyprland sending continuous intermediate configure/resize events during split <-> fullscreen animations so the TUI CLI re-layouts 30-60x on a wide `3840x1100` display; check `animations`, `misc:vfr`, `xwayland`, `blur`, `decoration`, `dwindle`/`master` resize rules, `windowrulev2` / `windowrule`).
     - **Terminal emulator resize/reflow settings** (scrollback size, `window-step-resize`, `resize-overlay`, `sync`/frame pacing, GTK/Wayland vs OpenGL/Vulkan backend, fractional DPI buffer reallocation).
     - **Any Omarchy/Hyprland config errors or deprecations** (`hyprctl configerrors`, `journalctl` warnings).

## Strict Safety Rules (DO NOT BREAK LIVE SESSION!)
- **NEVER kill the user's active terminal, `agy` CLI, Hyprland, or active swarm workers** (`qwen4-loop-probe`, `steel-fv-cave`, `fv-codegen-cave`, `corpus-pass-115`, `council-aletheia-r7`, `tokgroup-ship-forge`, or coordinator)!
- If you find a confirmed runaway/stale orphan non-swarm process causing the sudden lag, check carefully before terminating (or report PID+cmd clearly if uncertain).
- Before editing ANY config file, create a timestamped backup under `$HOME/Projects/expedition/scratch/omarchy_backups/` and record exact `diff -u`.
- Only apply **safe, clean, reversible** fixes that comply with `omarchy/SKILL.md`. Test Hyprland config validity (`hyprctl configerrors`) after any Hyprland edit — confirm `0` config errors.
- Clearly distinguish fixes that **take effect immediately** (live `hyprctl reload`, immediate bottleneck relief) vs any fix that requires opening a **new terminal window or re-logging in** (e.g., env vars / terminal config).

## Output
1. Write full diagnostic + exact changes + before/after measurements + rollback commands to `$HOME/Projects/expedition/scratch/OMARCHY_TERM_FIX_RECEIPT.md`.
2. Post a concise `<=8L / <=1,500 B` `[done]` summary to `@coordinator` with exact root causes found, fixes applied, live verification, and receipt path + SHA-256, then call `swarm_wait`.
