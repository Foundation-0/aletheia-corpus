You are an autonomous release & systems engineer packaging today's OS/desktop additions into a clean, demo-video-ready public Pull Request on **`Foundation-0/aletheion`** (verify exact spelling under `Foundation-0` via `gh api`: `aletheion` vs `atheleion`!).

STRICT RULES:
- Work strictly as ONE non-Claude agent (`qwen4-max`). Do NOT spawn subagents.
- **PUBLIC REPO HYGIENE (ZERO EXCEPTIONS):**
  - Verify `isPrivate == false` via `gh api` on the target repo before pushing/opening the PR.
  - Verify `gh auth status` has `ahrazzle` active; set commit author/email to `ahrazzle <38987266+ahrazzle@users.noreply.github.com>`.
  - **ZERO compiled binaries, ZERO `build/` directories, ZERO `.o`/`.moc`/`.pyc`/`__pycache__`, ZERO screenshots/videos, ZERO weights!** Source code, build files, tests, configs/templates, and docs ONLY!
  - **ZERO internal IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `WAVE-*`, `STRIKE-*`, `#45xx`), **ZERO raw `[REDACTED_SECRET:unix_home_path]` paths** (use `$HOME` / `~` / `os.path.expanduser("~")`), **ZERO secrets**, **ZERO model/CLI brand leaks** in commit messages, PR body, comments, or code!
  - Check `gh api repos/Foundation-0/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` before touching any GitHub workflow files (do NOT add duplicate `codeql.yml` if already `"configured"`!).
- **CRITICAL DISPLAY SAFETY:** Do NOT touch display power states (`eDP-1` stays disabled, `DP-3` stays awake) and do NOT kill the user's running `aletheion-console` window!
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. Work inside a clean temporary clone `/tmp/aletheion_pr_stage/` (delete `/tmp/aletheion_pr_stage/` when finished!).

STEP 1 — WAIT BRIEFLY FOR CONCURRENT RADAR VERIFIER (IF STILL RUNNING):
- If `$HOME/Projects/expedition/scratch/OS_WORKER_RADAR_RECEIPT.md` does not yet exist, wait gently up to 240s (15s sleep) for the concurrent OS Worker Radar verifier (`task-33936`) to finish so we include the finalized `aletheion-worker-radar`, `tests/test_worker_radar.py`, and `cockpit-console` fixes cleanly!

STEP 2 — INSPECT `Foundation-0/aletheion` LAYOUT:
- Verify exact repo name (`Foundation-0/aletheion` or search `gh repo list Foundation-0 --json name,isPrivate`). Confirm `isPrivate == false`.
- Inspect `main` directory tree, existing `README.md`, existing `cockpit-native` / `cockpit-console` / `display-guard` / `omarchy` paths, existing CI workflows, and open PRs/branches so our new additions fit the repo's EXACT layout and conventions with zero duplication or conflicts!

STEP 3 — PACKAGE ALL 4 NEW ADDITIONS CLEANLY:
1. **`cockpit-stage` v2.0** (from `$HOME/Projects/expedition/cockpit-native/`): OpenGL 4.6 glowing 4D→3D mathematical stage (`stage_gl_item.cpp`, `backend.cpp`, `hypr_ipc.cpp`, QML/headers/project files — source only, zero `build/` artifacts!).
2. **`aletheion-console`** (from `$HOME/Projects/expedition/cockpit-console/`): Bare-metal Qt Quick 6 + `libvterm` native terminal + dual-screen Touch Deck (`Main.qml` with integer `font.pixelSize` + narrow-width elide fix + live worker radar JSON wiring, C++ sources, project files — source only, zero `build/` artifacts!).
3. **Synced Dual-Screen Brightness & `DP-3` Wake-Guard v2** (from `$HOME/.local/bin/aletheion-brightness-sync`, `$HOME/Projects/expedition/publish/aletheia-shell-s52-display-guard/`, and a clean example snippet of the Omarchy `o.rebind` Hyprland 2.0 Lua keybinds — sanitized of any host paths/personal details!).
4. **OS Multi-Harness AI Worker Radar (`aletheion-worker-radar`)** (from `$HOME/.local/bin/aletheion-worker-radar`, `$HOME/Projects/expedition/tests/test_worker_radar.py`, plus the sanitized Omarchy top-bar widget integration & `SUPER+SHIFT+W` HUD toggle docs/config!).

STEP 4 — VERIFY BEFORE PUSHING:
- Verify zero `[REDACTED_SECRET:unix_home_path]` leaks, zero internal IDs (`Track S`, `EXP-Q`, `SOP-`, `CS-`, `AUDIT-`, `WAVE-`, `KG-`), zero secrets, zero binaries/build artifacts in `git diff` / `git status`!
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on ALL Python tests (worker radar + display guard) inside `/tmp/aletheion_pr_stage/`.
- Verify C++/Qt builds (`qmake6`/`make` in a `/tmp` out-of-tree build dir, then delete the build dir!) compile cleanly with `0` errors (`0` warnings if feasible).
- Update `README.md` concisely (if appropriate) to document the new modules clearly for visitors coming from the demo video!

STEP 5 — PUSH BRANCH & OPEN PUBLIC PR:
- Push branch `feat/stage-v2-native-console-worker-radar-display-sync` to `origin` (verify `ahrazzle` has push access; if fork needed, fork cleanly).
- Open ONE crisp, share-ready public PR on `Foundation-0/<repo>` against `main` with:
  - Clear summary of all 4 additions (great companion to the dual-screen OS demo video!)
  - Architecture & build/usage notes
  - Exact verification table (`3x -I` test counts, C++/Qt build check, zero-leak scan)
  - Zero internal expedition IDs or raw host paths!
- Check initial `gh pr view` / `gh pr checks` status, clean up `/tmp/aletheion_pr_stage/`.

REQUIRED OUTPUT:
Write a strictly bounded `<=15`-line summary receipt to `$HOME/Projects/expedition/scratch/ALETHEION_PR_RECEIPT.md` with:
- Exact public PR URL, repo `isPrivate=false`, branch name, commit SHA, files/lines changed
- Verification summary (`3x -I` tests, C++/Qt build status, `0` leaks/binaries scan, CI check status)
- Confirmation `/tmp/aletheion_pr_stage/` cleaned up and `eDP-1` untouched.

Print ONLY that <=15-line receipt on exit.
