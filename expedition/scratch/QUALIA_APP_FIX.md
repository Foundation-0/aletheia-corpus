# Qualia Desktop App Diagnosis & Fix Receipt

- **Date (UTC):** `2026-12-03`
- **Status:** **`FIXED_READY_FOR_USER_LAUNCH`** *(All blocking user-space root causes resolved and end-to-end smoke-verified CPU-only with `CUDA_VISIBLE_DEVICES=""`; zero orphan processes or temp leaks remaining.)*
- **Scope & Discipline:** User-space fixes only (`$HOME/.local/bin/qualia`, `$HOME/.cache/qualia/tmp`, `$HOME/.local/share/applications/`); `CUDA_VISIBLE_DEVICES=""`, zero `sudo`, zero changes to `$HOME/Documents/aletheia/setup/`, zero secrets/tokens/cookies/PII logged.

---

## 1. Root Cause Analysis

### Primary Root Cause — `/tmp` Per-User `usrquota` (`EDQUOT`) Killed `quadrillion-server` Unpack
1. **Observed Failure in `$HOME/.config/Qualia/logs/main.log` (`01:10:10` and `01:11:56`):**
   - Both user launch attempts failed within `0.1–1.8s` with:
     - `Backend: Error, couldn't unpack file to target path.: Disk quota exceeded`
     - `Backend process exited with code 2` -> `Error: Backend failed to start`
   - The `01:11:56` failure left a stale `SingletonLock` and an unusable onboarding UI without a running backend, explaining why browser login at `app.quadrillion.ai` / `quadrillion.io/desktop-login` did not yield a functional desktop app.
2. **Underlying Mechanism:**
   - `/tmp` is mounted as a `16267632k` (`~15.5 GiB`) `tmpfs` with **`usrquota`** enabled (`/proc/mounts`: `tmpfs /tmp tmpfs rw,nosuid,nodev,size=16267632k,nr_inodes=1048576,inode64,huge=advise,usrquota 0 0`).
   - `quadrillion-server` (`582 MB` Nuitka `--onefile` ELF) unpacks **`1.7 GB`** on every launch into `${TMPDIR:-/tmp}/onefile_{PID}_{TIME_US}_{RANDOM}`.
   - Eight orphaned `/tmp/onefile_*` directories from earlier interrupted runs (`8.8 GB` total) accumulated under the user UID, exhausting the per-user `/tmp` quota (`OSError(122, 'Disk quota exceeded')` / `EDQUOT` on even a 6-byte write) despite `df -h /tmp` still reporting `3.2 GiB` globally available.

### Secondary Findings & Linux/Hyprland/Electron Checks
1. **Browser-vs-Desktop Auth Handoff:**
   - Desktop sign-in (`account:sign-in`) opens `https://quadrillion.io/desktop-login` with `callback_url=http://127.0.0.1:<ephemeral_port>/auth/callback` (and `qualia://auth/callback` deep-link fallback). Signing into `https://app.quadrillion.ai` independently in the browser while the desktop backend is down does **not** populate the local desktop credential store.
2. **Second-Instance `qualia://` URI Behavior:**
   - `qualia.desktop` (`Exec` using absolute path to `$HOME/.local/bin/qualia %U`) validates cleanly (`desktop-file-validate` exit `0`), and `xdg-mime` / `xdg-settings` both resolve `x-scheme-handler/qualia` and `application/x-qualia-workspace` to `qualia.desktop`.
   - Electron logs `Registered deep link protocol: { protocol: 'qualia', registered: false }` on Linux regardless of `CHROME_DESKTOP`, and in `app.asar` (`main-DDuu_YBx.js`), a second instance (`requestSingleInstanceLock() === false`) calls `app.quit()` asynchronously without guarding `app.whenReady()`, briefly invoking a second `quadrillion-server` on port `8477`. Redirecting `TMPDIR` off `/tmp` ensures this cannot trigger `/tmp` `EDQUOT`.
3. **Sandbox, Keyring & Wayland (Hyprland):**
   - **`chrome-sandbox`:** `$HOME/.local/opt/qualia/chrome-sandbox` is user-owned `0755` (non-SUID), and kernel unprivileged user namespaces work cleanly — Electron launches without `--no-sandbox` and without `FATAL:setuid_sandbox_host.cc`.
   - **Keyring (`--password-store=gnome-libsecret`):** `gnome-keyring-daemon` is active, `org.freedesktop.secrets` is owned (`true`), and `/org/freedesktop/secrets/aliases/default` reports `Locked=(<false>,)`. Backend secret storage uses its Linux file store (`secret_store.py`).
   - **Wayland / Hyprland:** Runs natively under Wayland (`xwayland: false`, `mapped: true`, `0` Crashpad dumps, `0` GPU crashes). Hyprland reports empty `class` on the frameless transparent onboarding window even with `--class=Qualia`.
4. **Arch PEP 668 System Python Note (Non-Fatal):**
   - `quadrillion-server` logs a non-fatal `externally-managed-environment` failure when probing `/usr/bin/python3` for `pip`/`ipykernel`; Qualia's UI explicitly handles this (`Jupyter not available - frontend will offer installation`) via its `uv`-backed Managed Python environment.

---

## 2. Fixes Applied (User-Space Only)

1. **Cleared Orphaned `/tmp/onefile_*` Directories:**
   - Verified all 8 owner PIDs were dead (`! kill -0`) and removed the 8 stale `/tmp/onefile_*` directories (`8.8 GB`), reducing `/tmp` usage from `80%` (`EDQUOT`) to `24%` (`12 GiB` free) and confirming normal `/tmp` writes succeed.
2. **Hardened Launcher Wrapper (`$HOME/.local/bin/qualia`, `0755`, SHA-256 `1119e3651bad2034c695d5b9bfaaa895dbc4deced50da11cc3fb174d4d019d72`):**
   - Redirected `TMPDIR` and `TEMP` to `$HOME/.cache/qualia/tmp` (`0700`, backed by `/home` with `677 GiB` free and no `tmpfs` `usrquota`; verified preserved across Electron's `bash -l -c printenv` shell-env loader).
   - Added startup pruning of dead-PID `onefile_<pid>_*` directories inside `$HOME/.cache/qualia/tmp` (only when `kill -0 "$pid"` fails, safe for live instances).
   - Set `ELECTRON_OZONE_PLATFORM_HINT="${ELECTRON_OZONE_PLATFORM_HINT:-auto}"`, `CHROME_DESKTOP="${CHROME_DESKTOP:-qualia.desktop}"`, `QUALIA_ENABLE_SENTRY="${QUALIA_ENABLE_SENTRY:-false}"`, and `--class=Qualia` alongside `--password-store=gnome-libsecret`.
3. **Refreshed Desktop Entry Cache:**
   - Validated `$HOME/.local/share/applications/qualia.desktop` (`SHA-256`: `79be567e7642a1b7cc460af540af41ad07ce61a99b4d1b3b483b0fcd931019ac`, `desktop-file-validate` exit `0`) and ran `update-desktop-database "$HOME/.local/share/applications"`.

---

## 3. Verification Results (Post-Edit)

| Check | Result |
|---|---|
| `which qualia` & mode | `$HOME/.local/bin/qualia` (`-rwxr-xr-x`) |
| `desktop-file-validate` & `update-desktop-database` | Exit `0` |
| MIME & protocol bindings | `x-scheme-handler/qualia -> qualia.desktop`; `application/x-qualia-workspace -> qualia.desktop`; `xdg-settings get default-url-scheme-handler qualia -> qualia.desktop` |
| End-to-end `qualia` launch + `/health` | `http://127.0.0.1:8476/health` returned `200 OK` at `23s` (`Backend is ready!`) |
| Temp isolation during live run | `0` `onefile_*` dirs created in `/tmp`; unpacked cleanly inside `$HOME/.cache/qualia/tmp` |
| Hyprland Wayland window check | `mapped: true`, `hidden: false`, `xwayland: false`, `title: "Qualia"`, `size: [941, 500]` |
| Graceful shutdown & orphan check | Clean `SIGTERM` exit (`code 0`, `App will quit`); `0` lingering `qualia`/`quadrillion` processes; `0` leftover `onefile_*` dirs; `0` new Crashpad dumps |
| Browser fallback (`https://app.quadrillion.ai`) | `HTTP/2 200` (`status_banners=200`) |

---

## 4. Next Step for User

1. **Relaunch `qualia`** (from terminal `qualia` or the Omarchy app launcher) and wait ~25 seconds for the local backend to finish starting.
2. Click **Sign in** inside the Qualia desktop onboarding screen (while Qualia stays open) to complete the local `127.0.0.1` OAuth handoff in your browser; `https://app.quadrillion.ai` also works directly in the browser as a fallback.
3. For notebook Python cells on Arch Linux, choose Qualia's **Managed Python** (`uv`) environment when prompted (instead of PEP 668 `/usr/bin/python3`).
