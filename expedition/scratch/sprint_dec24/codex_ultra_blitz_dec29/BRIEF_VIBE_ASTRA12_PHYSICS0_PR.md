# VIBE-ASTRA12-PR: Open Lightweight `Foundation-0/physics0` PR + Write `b3_cascade/` for Triangular $J_1$-$J_2$ Heisenberg

Work efficiently in **<= 15 turns** by chaining commands cleanly with `&&`.

## Live HF Dataset (Already Verified!)
- URL: `https://huggingface.co/datasets/ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert`
- HEAD commit SHA: `ff96b2184c58443225da67d65d6640b2c3161a03` (52/52 remote files verified, 318 MB `certificate/`, `apros 0/0`)
- `3x R4` byte-identical:
  * `verify_handoff.py`: `a0c80c4480537f94b36fc98d660cd6b76ed4779e7fe22620f9feaeb51773a537`
  * `verify_triangular_exact.py`: `b4eeb74288de8613d06e27bb0c51aec650d56b1fabd5bcec91f22418cc656b52`

## Step 1: Open Lightweight `Foundation-0/physics0` PR (ZERO `.bin` in git!)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first (mandatory external writing gate).
1. Clone `Foundation-0/physics0` cleanly into `$HOME/.cache/pr_stage/astra12_physics0/` (NEVER `/tmp`). Inspect `studies/j1j2-heisenberg-2d-exact-bounds/` (PR `#35`) or `studies/` conventions to match cleanly.
2. Create branch `feat/triangular-j1j2-2d-heisenberg-exact-bounds` from `origin/main`.
3. Create lightweight study directory `studies/triangular-j1j2-heisenberg-2d-exact-bounds/` (total `< 2 MB`, **ZERO `.bin` certificate files in git!**):
   - Copy exact scripts and small verified artifacts from `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra12_triangular_spin_liquid_sos/` (or `$HOME/hf-releases/triangular-j1j2-heisenberg-2d-exact-cert/`): `verify_triangular_exact.py`, `verify_handoff.py`, `triangular.py`, `geometry.py`, `claims.py`, `mutations.py`, `test_exact.py`, `check_ceilings.py`, `lean_handoff.json`, `ceilings.json`, `R4.txt`, `MUTATIONS.txt`, `EXACT_TESTS.txt`, `CEILINGS.txt`, `REBUILD.txt`, `CERTIFICATE_SHA256SUMS` (confirm zero `/home/<user>` paths in copied text files and confirm `verify_handoff.py` runs standalone cleanly inside the study dir!).
   - Write `README.md` in Raz's voice (`apros 0/0` compliant: zero em dashes, zero `@`-mentions, zero internal IDs like `ASTRA-12`/`EXP-Q`/`SOP-`/`LPI-`, zero `/home/<user>` paths, zero model/vendor/CLI names). Include:
     * Exact rational lower bounds valid for every periodic $L \times L$ triangular torus with $L \ge 4$ and the infinite 2D thermodynamic limit ($J_1 = 1, J_2 = g$, $\mathbf{S} = \boldsymbol{\sigma}/2$):
       - $g = 0$: `-287254457 / 500000000 = -0.574508914`
       - $g = 1/16$: `-276651691 / 500000000 = -0.553303382`
       - $g = 1/8$: `-535964291 / 1000000000 = -0.535964291`
       - $g = 3/16$: `-107767019 / 200000000 = -0.538835095`
     * Exact continuous piecewise-linear concavity envelope across $[0, 3/16]$:
       - $[0, 1/16]$: $e_0(g) \ge -0.574508914 + 0.339288512 g$
       - $[1/16, 1/8]$: $e_0(g) \ge -0.570642473 + 0.277425456 g$
       - $[1/8, 3/16]$: $e_0(g) \ge -0.530222683 - 0.045932864 g$
     * Honest scope qualification (one-sided energy inequalities; imply no phase identification, spectral gap, long-range order, chirality, or transition location).
     * Exact pointer to full `318 MB` certificate dataset at `https://huggingface.co/datasets/ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert` (commit `ff96b2184c58443225da67d65d6640b2c3161a03`) + reproducibility commands (`verify_handoff.py` standalone + `verify_triangular_exact.py` with HF `certificate/`, `51/51` mutations rejected).
4. Inside the staged study directory:
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_handoff.py` (confirm byte-identical SHA-256 `a0c80c44...`, 0 stderr bytes).
   - Generate `SHA256SUMS` (covering all files in the study dir except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
   - Verify zero `.bin` files, zero `/home/<user>` paths, zero secrets, and run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` (`0/0` required!).
5. Commit, push `feat/triangular-j1j2-2d-heisenberg-exact-bounds`, stage PR body (`verify_apros_gate.py --dupes --strict` `0/0`, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), open PR via `gh pr create -R Foundation-0/physics0`, re-fetch LIVE PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0`)!
6. Fresh-clone verify in `$HOME/.cache/pr_stage/astra12_physics0_fresh/` (`sha256sum -c SHA256SUMS`, `verify_handoff.py`, `git status` clean), then delete BOTH `$HOME/.cache/pr_stage/astra12_physics0/` and `$HOME/.cache/pr_stage/astra12_physics0_fresh/`.

## Step 2: Write `b3_cascade/` & Ship Receipt
1. In `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra12_triangular_spin_liquid_sos/b3_cascade/`, write 4 concise, substantive SOP-29 `B3` files (all passing `verify_apros_gate.py --dupes --strict` `0/0`, zero internal IDs/host paths/model names):
   - `FORENSIC_TIMELINE.md`
   - `PALOMAR_ENTRY_DRAFT.md`
   - `ALPHAXIV_DRAFT_OUTLINE.md`
   - `SELF_REFLECTION.md`
2. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra12_triangular_spin_liquid_sos/ASTRA12_PHYSICS0_SHIP_RECEIPT.md` (`<= 30` lines) recording:
   - Live `Foundation-0/physics0` PR URL + branch + commit SHA + study size (0 `.bin`)
   - Live HF dataset URL + commit `ff96b2184c58443225da67d65d6640b2c3161a03`
   - `3x R4` SHA-256 + `apros 0/0` counts on study `README.md`, staged PR body, live PR body, and all 4 `b3_cascade/` files
   - Confirmation both stage dirs were deleted cleanly.
