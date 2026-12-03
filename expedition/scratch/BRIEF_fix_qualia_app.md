# Brief: `fix-qualia-app` — Diagnose & Fix Qualia Desktop App on Linux/Hyprland (Omarchy)

## Mandate
The user signed into Qualia in the browser (`app.quadrillion.ai` / `quadrillion.io/desktop-login`), but reports **"the app isnt functional"**.
Diagnose why `$HOME/.local/bin/qualia` / `$HOME/.local/opt/qualia/qualia` is failing on this Linux/Hyprland (Omarchy) machine and fix it cleanly!

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules
- **NEVER print or log tokens, cookies, passwords, or auth callback codes!**
- **DO NOT touch local GPU (`CUDA_VISIBLE_DEVICES=""`) or `$HOME/Documents/aletheia/setup/`.**
- **DO NOT run `sudo` or touch system files** — user-space fixes only (`~/.local/bin/qualia`, `~/.local/share/applications/`, `~/.config/qualia*`).

## Diagnostic & Fix Checklist
1. **Inspect Running Processes & Logs:**
   - Check `pgrep -fa "qualia|quadrillion"` (bounded `cut -c1-160`).
   - Inspect Qualia / Electron logs under `~/.config/Qualia/`, `~/.config/qualia/`, `~/.local/share/qualia/`, `~/.cache/qualia/` (strip any tokens/auth strings; NEVER print credentials!).
2. **Check Common Linux/Hyprland/Electron Failure Modes:**
   - **`chrome-sandbox` SUID issue:** In user-space installs (`~/.local/opt/qualia`), Electron's `chrome-sandbox` is NOT owned by `root:root` mode `4755`, so launching Electron without `--no-sandbox` immediately crashes with `FATAL:setuid_sandbox_host.cc`! Verify `ls -la ~/.local/opt/qualia/chrome-sandbox` and test a quick headless/version/smoke launch (`timeout 8s` capturing stderr, NEVER leaving orphan processes!).
   - **`--password-store=gnome-libsecret`:** Check if `gnome-keyring-daemon` / `org.freedesktop.secrets` is active on D-Bus; if missing/locked, `gnome-libsecret` breaks Electron `safeStorage` login token persistence (check `--password-store=basic` or `kwallet`/`gnome-libsecret` availability).
   - **Wayland / Hyprland Ozone flags:** Check if `ELECTRON_OZONE_PLATFORM_HINT=wayland` causes blank/crash vs `--ozone-platform-hint=auto` / `--enable-features=UseOzonePlatform` / `--disable-gpu-sandbox`.
   - **`qualia://` URI Callback Handoff:** Verify `~/.local/share/applications/` `.desktop` file, `xdg-mime query default x-scheme-handler/qualia`, and that `%u` passes the `qualia://` callback URL into `~/.local/bin/qualia` properly (and whether `Exec=` uses absolute path instead of `$HOME` — `.desktop` files do NOT expand `$HOME`!).
   - **`quadrillion-server` backend:** Check if the desktop app spawns its own local server or expects a port/daemon, and check whether `https://app.quadrillion.ai` works directly in the browser as a fallback!
3. **Apply Clean Fix & Smoke-Verify:**
   - Fix any broken `.desktop` `Exec=` path, missing `--no-sandbox` (if user-space `chrome-sandbox` lacks SUID), broken `--password-store`, or Ozone flag in `~/.local/bin/qualia` and `~/.local/share/applications/qualia*.desktop`.
   - Update desktop database (`update-desktop-database ~/.local/share/applications` if available).
   - Run a clean non-blocking smoke test (`timeout` bounded, kill test instance cleanly if needed, verify zero fatal stderr and live `qualia://` MIME resolution).
4. **Write Receipt & Handoff (`SOP-17`):**
   - Save concise, secret-free findings & fix summary to `$HOME/Projects/expedition/scratch/QUALIA_APP_FIX.md` and run `audit-check --safety-scan --include-host-hygiene`.
   - Post a `<=8`-line `[done]` summary to `@coordinator` (root cause(s), exact fix applied, whether user just needs to relaunch `qualia` + click sign-in once, plus whether browser `app.quadrillion.ai` works directly, and path + SHA-256), then call `swarm_wait` in the same final turn!
