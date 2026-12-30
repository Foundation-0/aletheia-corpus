# Mission: Ship 80 Exact-Rational Spherical Code Improvements (Dims 21-24) to `Foundation-0/quotient-lp-bounds`

You are shipping a verified study of 80 distinct exact-rational spherical code improvements clearing Henry Cohn's live 12-place table (`spherical-codes.org`, pinned 2026-12-29) across dimensions 21-24 (`2,824,408` exact rational inner-product pairs verified) from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door33_spherical_codes_dim22_23/`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before writing or editing any README, commit message, or PR description!

## Hard Rules (Non-Negotiable)
1. **External Writing Gate (`apros` / SOP-24):** EVERY README, PR title, PR body, and commit message MUST pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` errors and `0` warnings.
   - ZERO em dashes (`—`), ZERO stock AI transitions, Raz's voice, British spelling where natural.
   - ZERO internal tracking IDs (`Door 33`, `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`, `CLOUD-*`).
   - ZERO `/home/<user>` paths, ZERO secrets, ZERO model/vendor/CLI/agent names in committed files, diffs, or PR body.
2. **NO Lean builds and NO GPU usage** (`CUDA_VISIBLE_DEVICES=""` everywhere).
3. **Repository Hygiene:** Never clone into `expedition/`. Use a temporary clone/worktree in `/tmp/quotient_lp_spherical_pr` and remove it cleanly after pushing. Keep committed assets clean and reasonable in size (DO NOT commit `door33_study.tar.gz`, `review_integer_directions.zip`, `astra_ultra_door33.log`, `__pycache__/`). Inspect the exact total size of `codes/` before staging: if `codes/` raw JSONs exceed ~25 MB, check whether keeping exact rational JSONs or compact exact integer-direction JSONs / gzipped archives matches `Foundation-0/quotient-lp-bounds` conventions (`ls` existing directories in `Foundation-0/quotient-lp-bounds` first!).

## Execution Steps
1. Inspect `Foundation-0/quotient-lp-bounds` (`gh repo view Foundation-0/quotient-lp-bounds`, existing directory structure, open PRs, default branch).
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door33_spherical_codes_dim22_23/` (`DOOR33_SPHERICAL_CODES_DIM22_23_REPORT.md`, `README.md`, `comparisons.csv`, `verify_door33_spherical_codes.py`, `families.py`, `build_codes.py`, `codes/`, `prior_art/`, `receipts/`).
3. Clone `Foundation-0/quotient-lp-bounds` into `/tmp/quotient_lp_spherical_pr` and create branch `feat/spherical-codes-dim21-24-exact-improvements`.
4. Stage `studies/spherical-codes-dim21-24/` containing:
   - `README.md` (clean `apros 0/0` write-up detailing the 80 distinct sizes across dims 21-24: 1 in dim 21, 11 in dim 22 including the 79-point Witt lift `0.083333333334 -> 0.083333333327`, 62 in dim 23 including the 100-point Higman-Sims lift and 188-point refinement `0.161890033775 -> 0.161886833776`, 6 in dim 24; exact rational verification methodology; proper attribution to public prior-art coordinate sources; honest scope statement; reproduction instructions).
   - `verify_spherical_codes.py` (renamed from `verify_door33_spherical_codes.py` with zero internal IDs and zero `/home/` paths; verify zero bare `assert`s so R4 `-I -O -B` parity holds!).
   - `families.py`, `build_codes.py`, `comparisons.csv`, `prior_art/` (pinned SHA-256 receipts), `receipts/`, and `codes/` (all exact rational certificates for the verified improvements; keep individual files well under GitHub's 50 MB limit and total PR clean).
   - `SHA256SUMS` covering all committed files in `studies/spherical-codes-dim21-24/`.
5. Run full R4 3/3 verification INSIDE `/tmp/quotient_lp_spherical_pr/studies/spherical-codes-dim21-24/`:
   - `python3 -I -B verify_spherical_codes.py`
   - `python3 -I -O -B verify_spherical_codes.py`
   - `python3 -I -B -W error verify_spherical_codes.py`
   - `sha256sum -c SHA256SUMS`
   - Check `grep -rnE "/home/|Door 33|door33|LPI-|SOP-|CS-|CLOUD-" studies/spherical-codes-dim21-24/` returns zero hits!
6. Run `verify_apros_gate.py --dupes --strict` on `README.md` and the PR description file (`0/0` clean).
7. Commit, push to `Foundation-0/quotient-lp-bounds`, open PR via `gh pr create`, and remove `/tmp/quotient_lp_spherical_pr`.

## Deliverable Receipt
Write a concise receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door33_spherical_codes_dim22_23/QUOTIENT_LP_DOOR33_PR_RECEIPT.md`
Include: PR URL, branch, commit SHA, file count and total size, R4 3/3 verification results, exact count of verified improvements and rational pairs, hygiene grep result (`0` hits), `apros 0/0` confirmation, and cleanup confirmation.
