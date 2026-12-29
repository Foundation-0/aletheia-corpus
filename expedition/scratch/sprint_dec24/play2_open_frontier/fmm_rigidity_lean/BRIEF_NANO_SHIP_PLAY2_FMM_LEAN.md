# Ship Verified `Init`-Only Lean 4.37.1 FMM Integrality Rigidity Proof to `Foundation-0/math0#438`

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Source & Rules
- Source deliverable (READ-ONLY — NEVER mutate!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/deliverable/`
- Blinded audit (7/7 PASS):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/BLINDED_AUDIT_PLAY2_FMM_LEAN.md`
- Target PR (OPEN): `Foundation-0/math0#438` (branch `feat/fmm-integrality-rigidity`, folder `studies/fmm-integrality-rigidity/`)
- Local clone working dir (NEVER `/tmp/`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/ship_work/`
- Author/committer: `shahid arifuddin <shahid@askaconsult.com>` — ZERO `Co-Authored-By`!
- Exact `apros` gate script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.

## Steps (fail closed on any gate failure)
1. **Verify source untouched & clone PR `#438` branch:**
   - Run `cd .../deliverable && sha256sum -c SHA256SUMS` (must be 20/20 OK).
   - `rm -rf .../ship_work && git clone https://github.com/Foundation-0/math0.git .../ship_work`
   - `cd .../ship_work && git checkout feat/fmm-integrality-rigidity`
   - Set local git `user.name "shahid arifuddin"` and `user.email "shahid@askaconsult.com"`.
   - Confirm `studies/fmm-integrality-rigidity/lean/` does NOT exist yet, and inspect `studies/fmm-integrality-rigidity/README.md` and any root `SHA256SUMS` in `studies/fmm-integrality-rigidity/`.

2. **Stage Lean package into `studies/fmm-integrality-rigidity/lean/`:**
   - Copy ALL files from `deliverable/` EXCEPT `PR_BODY.md` and `SHA256SUMS` into `ship_work/studies/fmm-integrality-rigidity/lean/` (preserving `FmmRigidity/`, `FmmRigidity.lean`, `AxiomAudit.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore`, `LICENSE.mat_mul`, `README.md`).
   - Recompute `ship_work/studies/fmm-integrality-rigidity/lean/SHA256SUMS` (`find . -type f ! -name SHA256SUMS | sed 's#^\./##' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS`), and verify `sha256sum -c SHA256SUMS` passes 100% (19/19 entries).
   - Check if `ship_work/studies/fmm-integrality-rigidity/README.md` can take a clean 2-line pointer to `lean/` (or if `studies/fmm-integrality-rigidity/SHA256SUMS` exists, update root `SHA256SUMS` for `README.md` if edited, and verify `sha256sum -c` passes 100% in BOTH `studies/fmm-integrality-rigidity/` and `studies/fmm-integrality-rigidity/lean/`!).
   - Draft an updated PR body for `#438` (or a clean update comment + PR body refresh preserving all existing `#438` content and cleanly adding the `Init`-only Lean 4.37.1 proof summary from `deliverable/PR_BODY.md`, ending once with `> Automated posting by agentic team with human oversight.`) at `.../ship_pr438_body.md`.

3. **Pre-commit Gates (ALL must pass 0/0):**
   - Verify ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `/home/`, ZERO secrets, ZERO internal IDs (`LPI-`, `SOP-`, `AUDIT-`, `Track S`, `EXP-Q`, `KG-`, `CS-`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on:
     - `ship_work/studies/fmm-integrality-rigidity/lean/README.md`
     - `ship_work/studies/fmm-integrality-rigidity/README.md`
     - `.../ship_pr438_body.md`
     ALL THREE must pass with `0` failures, `0` warnings!

4. **Commit, Archive-Verify, Push, Update PR `#438`, & Watch CI:**
   - Commit cleanly on `feat/fmm-integrality-rigidity` (do NOT rewrite or force-push commit 1; add a clean second commit: `"Add Init-only Lean 4.37.1 formalization of FMM integrality rigidity"`), author `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`.
   - Verify `git archive HEAD:studies/fmm-integrality-rigidity/lean` extracted to a scratch subdir passes `sha256sum -c SHA256SUMS` 100% OK (then remove scratch subdir).
   - `git push origin feat/fmm-integrality-rigidity`
   - Update PR `#438` body cleanly:
     `gh pr edit 438 -R Foundation-0/math0 --body-file .../ship_pr438_body.md`
   - Run `gh pr checks 438 -R Foundation-0/math0 --watch` until ALL CI + CodeQL checks finish and PASS!
   - Read back the live PR `#438` body via `gh pr view 438 -R Foundation-0/math0 --json body --jq .body`, save to `.../ship_pr438_body_live.md`, and run `verify_apros_gate.py --dupes --strict .../ship_pr438_body_live.md` -> must be `0` failures, `0` warnings!

5. **Cleanup & Compact Receipt (`<= 35` lines):**
   - Remove `.../ship_work/`, `.../ship_pr438_body.md`, `.../ship_pr438_body_live.md`.
   - Re-verify source `deliverable/` untouched (`cd .../deliverable && sha256sum -c SHA256SUMS` 20/20 OK).
   - Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/NANO_SHIP_PLAY2_FMM_LEAN_RECEIPT.md` with:
     - Live PR URL (`https://github.com/Foundation-0/math0/pull/438`), branch, new commit SHA
     - Exact path (`studies/fmm-integrality-rigidity/lean/`), `SHA256SUMS` & `git archive` verify counts
     - CI / CodeQL check results
     - `apros` gate results (staged & live read-back)
     - Confirmation source `deliverable/` untouched.
