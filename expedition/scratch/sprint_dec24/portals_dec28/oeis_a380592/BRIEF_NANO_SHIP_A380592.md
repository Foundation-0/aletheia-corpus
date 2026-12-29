# Ship Verified Package to `Foundation-0/math0`: OEIS A380592 Double Round-Robin (`a(9)..a(12)` & Prime Congruence)

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Source & Rules
- Source deliverable (READ-ONLY — NEVER mutate!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/`
- Blinded audit (`PASS_WITH_CAVEATS`, R1=0, R2=0):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/BLINDED_AUDIT_A380592.md`
- Clone working dir (NEVER `/tmp/`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/ship_work/`
- Author/committer: `shahid arifuddin <shahid@askaconsult.com>` — ZERO `Co-Authored-By`!
- Exact `apros` gate script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.

## Steps (fail closed on any gate failure)
1. **Verify source untouched & clone `Foundation-0/math0`:**
   - Run `cd .../deliverable && sha256sum -c SHA256SUMS` (must be 25/25 OK).
   - `rm -rf .../ship_work && git clone https://github.com/Foundation-0/math0.git .../ship_work`
   - `cd .../ship_work && git checkout -b feat/oeis-a380592-double-round-robin`
   - Set local git `user.name "shahid arifuddin"` and `user.email "shahid@askaconsult.com"`.
   - Check `.github/workflows/` and `studies/README.md` (if present) for any required index/CI checks.

2. **Stage files into `studies/oeis-a380592-double-round-robin/` (in `ship_work/` ONLY):**
   - Copy all files from `deliverable/` into `ship_work/studies/oeis-a380592-double-round-robin/` (excluding `SHA256SUMS` temporarily so we recompute after the tiny Gate-7 caveat polish below).
   - **Address Gate-7 Caveat 1 cleanly (honest attribution):**
     In `ship_work/studies/oeis-a380592-double-round-robin/README.md` and `RESULTS.md`, ensure the provenance of `a(9)` and `a(10)` explicitly states that these two values were independently announced externally (on X / OEIS A380592 discussion) and independently verified here by two separate C++ algorithms and 5-prime CRT reconstruction, while `a(11)` (41 digits) and `a(12)` (50 digits) are newly computed here (with `a(12)` verification scope honestly stated as deterministic multi-limb GMP C++ + 60 modular rotation checks + prime congruence and no-draw checks, not full multi-prime CRT).
   - Also mention clearly in `README.md` / `PR_BODY` that `Blocks.lean` is currently a standalone `Init`-only Lean 4.37.1 file verified by direct `lean` invocation (`0` warnings, `0` sorryAx, `0` Classical.choice), not a full Lake package with `leanchecker` oleans yet (Caveat 2).
   - Recompute `ship_work/studies/oeis-a380592-double-round-robin/SHA256SUMS` covering every file in `studies/oeis-a380592-double-round-robin/` (sorted with `LC_ALL=C`, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` passes 100%.
   - Draft PR body at `.../ship_a380592_pr_body.md` (plain Raz voice via `apros`, honest scope & caveats, exact values for `a(9)..a(12)` and prime congruence theorem, ending once with `> Automated posting by agentic team with human oversight.`).

3. **Pre-commit Gates (ALL must pass 0/0):**
   - Verify ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO compiled binaries (`.o`, executables), ZERO `/home/`, ZERO secrets, ZERO internal IDs (`LPI-`, `SOP-`, `AUDIT-`, `Track S`, `EXP-Q`, `KG-`, `CS-`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on:
     - `ship_work/studies/oeis-a380592-double-round-robin/README.md`
     - `ship_work/studies/oeis-a380592-double-round-robin/RESULTS.md`
     - `ship_work/studies/oeis-a380592-double-round-robin/BOUND.md`
     - `.../ship_a380592_pr_body.md`
     ALL FOUR must report `0` failures and `0` warnings!

4. **Commit, Archive-Verify, Push, Open PR & Watch CI:**
   - Commit on `feat/oeis-a380592-double-round-robin` (`"Add OEIS A380592 double round-robin study: a(9)-a(12) and prime congruence"`), author `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`.
   - Verify `git archive HEAD:studies/oeis-a380592-double-round-robin` extracted to a scratch subdir passes `sha256sum -c SHA256SUMS` 100% OK (then remove scratch subdir).
   - `git push -u origin feat/oeis-a380592-double-round-robin`
   - Open PR against `main`:
     `gh pr create -R Foundation-0/math0 --base main --head feat/oeis-a380592-double-round-robin --title "Add OEIS A380592 double round-robin study: a(9)-a(12) and prime congruence" --body-file .../ship_a380592_pr_body.md`
   - Run `gh pr checks <PR_NUM> -R Foundation-0/math0 --watch` until ALL checks finish. Fix cleanly if any CI check (e.g. index entry) fails, amend, force-push, and re-watch until ALL checks PASS!
   - Read back the live PR body via `gh pr view <PR_NUM> -R Foundation-0/math0 --json body --jq .body`, save to `.../ship_a380592_pr_body_live.md`, and run `verify_apros_gate.py --dupes --strict .../ship_a380592_pr_body_live.md` -> `0` failures, `0` warnings!

5. **Cleanup & Compact Receipt (`<= 35` lines):**
   - Remove `.../ship_work/`, `.../ship_a380592_pr_body.md`, `.../ship_a380592_pr_body_live.md`.
   - Re-verify source `deliverable/` untouched (`cd .../deliverable && sha256sum -c SHA256SUMS` 25/25 OK).
   - Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/NANO_SHIP_A380592_RECEIPT.md` with:
     - Live PR URL & number, branch, final commit SHA
     - Exact path, `SHA256SUMS` & `git archive` verify counts
     - CI / CodeQL check results
     - `apros` gate results (all 4 files + live PR body)
     - Confirmation both caveats disclosed & source `deliverable/` untouched.
