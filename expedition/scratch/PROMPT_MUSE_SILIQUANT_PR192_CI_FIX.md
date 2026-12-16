# Fix CI Failures on `Moissanite-Labs/siliquant#192` (`feat/vandermonde-curvature-compensation-lean`)

SINGLE agent; 0 workflow tools. You are in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/siliquant_pr192_ci_fix` on branch `feat/vandermonde-curvature-compensation-lean`.

## Context
PR `Moissanite-Labs/siliquant#192` passed 6 CI checks but failed 4 checks:
- `hub-check` (`.github/workflows/site-hub-check.yml`)
- `cpu-parity-and-hygiene` (Python 3.11 / 3.12 / 3.13, `.github/workflows/ci.yml`)

## Required Steps
1. Inspect `.github/workflows/site-hub-check.yml`, `.github/workflows/ci.yml`, and run `gh pr checks 192 --repo Moissanite-Labs/siliquant` (plus `gh run view <id> --log-failed --repo Moissanite-Labs/siliquant` for the two failing workflows) to find the EXACT failure reasons.
2. Fix ONLY the real root causes cleanly (e.g., if `site-hub-check.yml` expects a registry/index/docs entry or schema match, or `ci.yml` expects a specific layout/path/pytest/ruff/hygiene rule). Do NOT weaken any CI workflow or test; fix our PR files to satisfy the repo's exact CI contract!
3. Run the failing CI check commands locally and verify they ALL pass cleanly!
4. If you modify any file inside `studies/vandermonde-curvature-compensation/`, re-run:
   - 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_vandermonde_curvature.py` (or whatever the study script is named),
   - Recompute `SHA256SUMS` and confirm `sha256sum -c SHA256SUMS` PASS,
   - `$HOME/.local/bin/aletheia audit-check studies/vandermonde-curvature-compensation` -> PASS,
   - If any `.lean` file changed, rebuild under `flock /tmp/lean_build.lock` + `leanchecker --fresh RC=0`.
   - Zero internal IDs (`LPI-*`/`HWI-*`/`SOP-*`/`KG-*`), zero AI/model/CLI mentions, zero `Co-Authored-By`, zero host paths!
5. Commit cleanly on `feat/vandermonde-curvature-compensation-lean`, push `git push -q origin feat/vandermonde-curvature-compensation-lean`.
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_pr192_ci_fix_receipt.txt`:
   ```
   PR_URL=https://github.com/Moissanite-Labs/siliquant/pull/192
   FIX_COMMIT_SHA=<full 40-char sha>
   ROOT_CAUSE_HUB=<1-line cause>
   ROOT_CAUSE_CI=<1-line cause>
   LOCAL_HUB_CHECK=PASS
   LOCAL_CPU_PARITY=PASS
   AUDIT_CHECK=PASS
   ```
