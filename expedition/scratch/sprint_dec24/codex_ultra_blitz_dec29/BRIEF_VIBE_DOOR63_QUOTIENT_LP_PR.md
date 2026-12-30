# PR Shipper Brief — Exact Equiangular Lines, Quantum Frames & Spherical t-Designs -> Foundation-0/quotient-lp-bounds

You are a meticulous, zero-slop release engineer shipping a verified pure-mathematics & exact-certificate package to `Foundation-0/quotient-lp-bounds` via a clean pull request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door63_equiangular_sic_mub_tdesigns`
- Key report: `DOOR63_EQUIANGULAR_SIC_MUB_REPORT.md`
- Lean 4.37.1 source: `EquiangularFrames.lean` (`25 KiB`, pure-`Init`)
- Exact verifiers: `run_r4_all.py`, `verify_equiangular_exact.py`, `verify_mub_exact.py`, `verify_sic_mub_exact.py`, `verify_spherical_tdesign_exact.py`
- Notes & results: `designs_notes.md`, `lines_notes.md`, `mub_notes.md`, `sic_notes.md`, `results/`

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/quotient-lp-door63/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/quotient-lp-door63` completely after verifying the live PR!
2. **NO `.zip` or `.log` files in git:** Exclude `ExactFrames.zip` and `astra_ultra_door63.log` completely! Commit only the clean text/code/JSON/markdown/Lean files and regenerate a clean `SHA256SUMS` covering every tracked file in the new package directory.
3. **Inspect repo layout first:** Clone `https://github.com/Foundation-0/quotient-lp-bounds.git` (shallow or default branch `main`), inspect existing folder structure (especially PR #40 / `CohnElkiesSOS.lean` and `certificates/`), and place:
   - Python verifiers, `results/`, notes, and clean public `README.md` under an idiomatic path matching the repo (e.g., `certificates/equiangular_sic_mub_tdesigns/`).
   - `EquiangularFrames.lean` in the repo's Lean package directory (matching `CohnElkiesSOS.lean` / `lakefile.toml` or `lakefile.lean`).
4. **Compile & Kernel-Check `EquiangularFrames.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap the Lean build + `leanchecker --fresh` in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Run `lake build` on the target module AND `"$HOME/.local/bin/leanchecker" --fresh <ModuleName>` (verify `RC=0`).
   - Audit for `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`.
   - Fix any minor Lean `4.37.1` syntax/elaboration hiccups cleanly without weakening any theorem statement. If compilation passes with `RC=0`, update the Lean status in `README.md` from `uncompiled_source` to verified Lean `4.37.1` + `leanchecker --fresh RC=0` (with exact theorem count and command).
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py` (and confirm `-I -B`, `-I -O -B`, `-I -B -W error` all pass with byte-identical receipts and `0` bare `assert`s).
   - Verify `sha256sum -c SHA256SUMS` passes `RC=0` inside the staged directory.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (`Door 63`, `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), ALL `/home/<user>` paths, ALL model/CLI/vendor names, ALL em dashes (`—`), and ALL `@`-mentions from every committed file, PR title, and PR body.
   - Run the `apros` gate checker (`verify_apros_gate.py --dupes --strict`) and confirm `0` failures on `README.md`, PR title, and PR body.
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/equiangular-sic-mub-spherical-tdesigns`) and open the PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/quotient-lp-bounds --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/quotient-lp-door63`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door63_equiangular_sic_mub_tdesigns/QUOTIENT_LP_DOOR63_PR_RECEIPT.md` containing: live PR URL, commit SHA, branch name, Lean build & `leanchecker --fresh` verdict + theorem count, R4 parity & `SHA256SUMS` verdicts, `apros` `0/0` verdict, and cleanup confirmation.
