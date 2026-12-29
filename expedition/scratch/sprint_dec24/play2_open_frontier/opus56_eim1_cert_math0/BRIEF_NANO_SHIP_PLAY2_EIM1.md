# Ship Verified Package to `Foundation-0/math0`: EIM-1 661-Theorem `Init`-Only Lean 4.37.1 Certificates & Post-05 Upgrade

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Source & Rules
- Source deliverable (READ-ONLY — NEVER mutate!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/`
- Blinded audit (already 7/7 PASS):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/BLINDED_AUDIT_PLAY2_EIM1.md`
- Clone working directory (NEVER `/tmp/`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/ship_work/`
- Author/committer: `shahid arifuddin <shahid@askaconsult.com>` — ZERO `Co-Authored-By` trailers!
- Exact `apros` gate script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.

## Steps (fail closed on any gate failure)
1. **Verify source untouched & inspect layout:**
   - Run `cd .../deliverable && sha256sum -c SHA256SUMS` (must be 39/39 OK).
   - Read `deliverable/PR_BODY.md` and `deliverable/README.md` to confirm exact intended target paths in `Foundation-0/math0` (expected: `studies/eim1-exact-certificates/` + `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`).

2. **Clone `Foundation-0/math0` into `ship_work/` & create branch:**
   - `rm -rf .../ship_work && git clone https://github.com/Foundation-0/math0.git .../ship_work`
   - `cd .../ship_work && git checkout -b feat/eim1-exact-lean-certificates`
   - Set local git `user.name "shahid arifuddin"` and `user.email "shahid@askaconsult.com"`.
   - Check `studies/README.md` (or repo index/CI workflows in `.github/workflows/`) to see if any study index entry is required by CI (just like `math0#438-#441` — check `git log -n 5` or `.github/workflows/`!).

3. **Stage files cleanly (in `ship_work/` ONLY):**
   - Copy all certificate files from `deliverable/` into `ship_work/studies/eim1-exact-certificates/` EXCEPT `PR_BODY.md` and `math0_post05_upgrade.md` (and exclude `SHA256SUMS` so we recompute it freshly for the exact files stored in `studies/eim1-exact-certificates/`).
   - Copy `deliverable/math0_post05_upgrade.md` over `ship_work/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (verify it cleanly replaces the existing post 05 file — check `git diff --stat`!).
   - Stage `PR_BODY.md` at `.../ship_work_pr_body.md` (outside git working tree).
   - **Address Gate 6 minor disclosure finding (honesty & zero internal IDs):**
     In `ship_work/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`, `ship_work/studies/eim1-exact-certificates/README.md`, and `.../ship_work_pr_body.md`, add the spread/variance bounds cleanly to the existing "What is still on paper" / unformalized list (plain English, matching surrounding voice, ZERO em dashes, ZERO internal IDs like `E24`/`E35`/`E69`!).
   - Also check `studies/README.md` / any CI-enforced index file and add the entry if required by repo CI.
   - Recompute `ship_work/studies/eim1-exact-certificates/SHA256SUMS` covering every file in `studies/eim1-exact-certificates/` (sorted with `LC_ALL=C`, excluding `SHA256SUMS`), and verify `sha256sum -c SHA256SUMS` passes 100%.

4. **Pre-commit Gates (ALL must pass 0/0):**
   - Verify ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `/home/`, ZERO secrets, ZERO internal IDs (`LPI-`, `SOP-`, `AUDIT-`, `Track S`, `EXP-Q`, `KG-`, `CS-`, `E24`, `E35`, `E69`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on:
     - `ship_work/studies/eim1-exact-certificates/README.md`
     - `ship_work/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`
     - `.../ship_work_pr_body.md`
     ALL THREE must report `0` failures and `0` warnings! Ensure `.../ship_work_pr_body.md` ends with `> Automated posting by agentic team with human oversight.` (exact once).
   - Run `math0`'s repo test suite (e.g., `PYTHONDONTWRITEBYTECODE=1 pytest` or whatever blog/index tests `.github/workflows/` runs) and verify 100% pass (delete any generated `__pycache__` or `.pytest_cache` before committing!).

5. **Commit, Archive-Verify, Push, Open PR & Watch CI:**
   - Commit on `feat/eim1-exact-lean-certificates` with clean message (`Add EIM-1 Init-only Lean 4.37.1 certificates and upgrade post 05`), author `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`.
   - Verify `git archive HEAD:studies/eim1-exact-certificates` extracted to a scratch subdir passes `sha256sum -c SHA256SUMS` 100% OK (then remove extracted scratch dir).
   - `git push -u origin feat/eim1-exact-lean-certificates`
   - Open PR against `main`:
     `gh pr create -R Foundation-0/math0 --base main --head feat/eim1-exact-lean-certificates --title "Add EIM-1 exact Lean 4.37.1 certificates and upgrade post 05" --body-file .../ship_work_pr_body.md`
   - Run `gh pr checks <PR_NUM> -R Foundation-0/math0 --watch` until ALL checks finish. If any CI check fails (e.g. an index link check), fix cleanly, amend, force-push, and re-watch until ALL checks PASS!
   - Read back the live PR body via `gh pr view <PR_NUM> -R Foundation-0/math0 --json body --jq .body`, save to `.../ship_work_pr_body_live.md`, and run `verify_apros_gate.py --dupes --strict .../ship_work_pr_body_live.md` -> must be `0` failures, `0` warnings!

6. **Cleanup & Compact Receipt (`<= 35` lines):**
   - Remove `.../ship_work/`, `.../ship_work_pr_body.md`, `.../ship_work_pr_body_live.md`.
   - Re-verify source `deliverable/` untouched (`cd .../deliverable && sha256sum -c SHA256SUMS` 39/39 OK).
   - Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/NANO_SHIP_PLAY2_EIM1_RECEIPT.md` with:
     - Live PR URL & number
     - Branch & final commit SHA
     - Exact paths added/modified & `SHA256SUMS` count (including archive verify)
     - Repo test suite result & CI/CodeQL check results
     - `apros` gate results (staged & live PR body)
     - Confirmation of Gate-6 variance-bound disclosure & source `deliverable/` untouched.
