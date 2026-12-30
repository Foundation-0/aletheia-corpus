# VIBE-ASTRA11-CLOSE: Verify Live HF Dataset + Open Lightweight `Foundation-0/physics0` PR + Write `b3_cascade/`

## Already Completed (DO NOT RE-STAGE OR RE-UPLOAD HF!)
The previous pass already staged all 340 files in `$HOME/hf-releases/j1j2-heisenberg-2d-exact-cert/` and uploaded them to **`https://huggingface.co/datasets/ahrazzle/j1j2-heisenberg-2d-exact-cert`** in 2 commits, hitting `turn_limit` while verifying the remote HF tree hashes.

Work efficiently in **<= 15 turns** by chaining commands cleanly with `&&`.

## Step 1: Verify Live HF Dataset (1 turn, DO NOT re-upload unless missing files)
1. Query the HF Hub API (`https://huggingface.co/api/datasets/ahrazzle/j1j2-heisenberg-2d-exact-cert` and `/tree/main?recursive=true&expand=true`, paging if needed) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (do NOT use `/usr/bin/python3` for `huggingface_hub`, or use stdlib `urllib.request`) to confirm:
   - Live `sha` (HEAD commit on `main`)
   - Total remote files == `340` (matching `$HOME/hf-releases/j1j2-heisenberg-2d-exact-cert/SHA256SUMS`), checking `lfs.oid` for LFS blobs and git/sha256 for non-LFS files (`0` missing).
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict "$HOME/hf-releases/j1j2-heisenberg-2d-exact-cert/README.md"` (confirm `0/0`).

## Step 2: Open Lightweight `Foundation-0/physics0` PR (no `.bin` files in git!)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first (mandatory external writing gate).
1. Clone `Foundation-0/physics0` cleanly into `$HOME/.cache/pr_stage/astra11_physics0/` (NEVER `/tmp`), inspect the exact directory convention used by recent merged/open PRs (especially `#34`, `studies/kagome_heisenberg_16site_exact_cert/` or equivalent).
2. Create branch `feat/j1j2-2d-heisenberg-exact-bounds` from `origin/main`.
3. Add a clean lightweight study folder (e.g., `studies/j1j2_heisenberg_2d_exact_bounds/`, total `< 2 MB`, **ZERO `.bin` certificate files in git**):
   - Copy exact scripts and small verified artifacts from `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra11_j1j2_spin_liquid_sos/` (or `$HOME/hf-releases/j1j2-heisenberg-2d-exact-cert/`): `exact_core.py`, `angular.py`, `verify_j1j2_exact.py`, `verify_handoff.py`, `mutations.py`, `lean_handoff.json`, `R4.txt`, `MUTATIONS.txt`, `CONFIRMATION.txt`, plus a clean `SHA256SUMS` covering all files in the study folder (and referencing the full `269 MB` `106,930`-pivot certificate on `https://huggingface.co/datasets/ahrazzle/j1j2-heisenberg-2d-exact-cert`).
   - Write a crisp `README.md` in Raz's voice (`apros` compliant: British spelling where natural, zero em dashes, zero `@`-mentions, zero internal IDs like `ASTRA-11`/`EXP-Q`/`SOP-`/`LPI-`, zero `/home/<user>` paths, zero model/vendor/CLI names). Include:
     * Exact rational lower bounds valid for every periodic $L \times L$ torus with $L \ge 6$ (including odd $L$) and the infinite thermodynamic limit:
       - $g = 0$: `-678873 / 1000000 = -0.678873`
       - $g = 2/5$: `-2119 / 4000 = -0.529750`
       - $g = 1/2$: `-100763 / 200000 = -0.503815`
       - $g = 3/5$: `-264036586999 / 500000000000 = -0.528073173998`
       - Continuous concavity lower-bound envelope on $[2/5, 3/5]$ and exact $6 \times 6$ transfer obstruction.
     * Exact comparison vs prior bounds (`physics0#30`, R. Patel Dec 2026 preprint `-0.678874405` at $g=0$, Wang et al. `arXiv:2604.01555` numerical $10 \times 10$ SDP at $g=2/5, 1/2$).
     * Reproducibility instructions (`verify_handoff.py` standalone + downloading `certificate/` from `https://huggingface.co/datasets/ahrazzle/j1j2-heisenberg-2d-exact-cert` to run `3x R4` `verify_j1j2_exact.py`).
4. Run `verify_handoff.py` in `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) inside the study dir, verify `sha256sum -c SHA256SUMS`, verify zero `.bin`/host-paths/secrets/internal-IDs, and run `verify_apros_gate.py --dupes --strict` on `README.md` (`0/0` required!).
5. Check `gh api repos/Foundation-0/physics0/code-scanning/default-setup --jq .state 2>/dev/null` (do not add duplicate `codeql.yml`).
6. Commit, push `feat/j1j2-2d-heisenberg-exact-bounds`, stage PR body (`verify_apros_gate.py --dupes --strict` `0/0`, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), open PR via `gh pr create -R Foundation-0/physics0`, re-fetch the LIVE PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0`)!
7. Fresh-clone verify the pushed branch in `$HOME/.cache/pr_stage/astra11_physics0_fresh/` (`sha256sum -c SHA256SUMS`, `verify_handoff.py`, `git status` clean), then delete BOTH `$HOME/.cache/pr_stage/astra11_physics0/` and `$HOME/.cache/pr_stage/astra11_physics0_fresh/`.

## Step 3: Write `b3_cascade/` & Final Receipt
1. In `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra11_j1j2_spin_liquid_sos/b3_cascade/`, write 4 concise, substantive SOP-29 `B3` files (all `apros` 0/0 clean, zero internal IDs/host paths/model names):
   - `FORENSIC_TIMELINE.md`
   - `PALOMAR_ENTRY_DRAFT.md`
   - `ALPHAXIV_DRAFT_OUTLINE.md`
   - `SELF_REFLECTION.md`
   Verify all 4 pass `verify_apros_gate.py --dupes --strict` (`0/0`).
2. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra11_j1j2_spin_liquid_sos/ASTRA11_HF_AND_PHYSICS0_SHIP_RECEIPT.md` (`<= 35` lines) recording:
   - Live HF URL + HEAD commit SHA + verified remote file count (`340/340`)
   - Live `Foundation-0/physics0` PR URL + branch + commit SHA + study size
   - `3x R4` SHA-256 + `apros 0/0` counts on HF `README.md`, PR `README.md`, staged PR body, live PR body, and all 4 `b3_cascade/` files
   - Confirmation that stage dirs were deleted cleanly.
