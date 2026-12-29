SINGLE agent; 0 workflow tools.

# Blinded Cross-Family Pre-PR Audit: Five Candidate Upstream Patches

You are an independent, adversarial code and prose auditor. Verify five candidate patch packages staged under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/pr_prep/` BEFORE any upstream fork, push, PR, or issue is created.

Target directories:
- `pr_prep/Tortoise/`
- `pr_prep/EFMW-FULL/`
- `pr_prep/RSI/`
- `pr_prep/Rotation/`
- `pr_prep/MMP/`

Reference summary (do NOT trust claims blindly — re-verify from primary files):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/PR_PREP_SUMMARY.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/cross_audit_evidence/MMP-proposed-binder.log`

## Mandatory Audit Gates (Run Independently on EVERY Repo)

Create a single isolated working directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/enuminous_prs_audit/` (and delete it completely with `rm -rf` before exiting!). Set `PYTHONDONTWRITEBYTECODE=1`.

For each of the 4 MIT repos (`Tortoise`, `EFMW-FULL`, `RSI`, `Rotation`):
1. **Clean-Clone Patch Hygiene:**
   - Check the staged working copy OR clone a fresh shallow copy of `https://github.com/enuminous/<repo>` into your audit snap dir (`git clone --depth 1`).
   - Verify `patch.diff` is minimal, touches ONLY files strictly needed for the bugfix + regression test, contains ZERO stray files, ZERO host paths (`/home/` or usernames), ZERO internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`, `CS-`, `KG-`, `#45xx`), ZERO secrets, and applies cleanly (`git apply --check` and `git apply`) and reverse-applies cleanly (`git apply -R --check`).
2. **Independent Before-FAIL / After-PASS Execution:**
   - On the UNPATCHED clean clone, reproduce the exact reported bug / failing test (record exact command + stdout/stderr + exit code).
   - Apply `patch.diff` cleanly to the clean clone and run the FULL existing test suite PLUS the new regression test(s) with `PYTHONDONTWRITEBYTECODE=1` (and for Python tests, check `-I -B` or venv pytest parity where applicable, and verify no bare `assert` issues in library code).
   - Specifically scrutinize edge cases:
     - `Tortoise`: Does the target leakage guard reject true target leakage without false-rejecting legitimate predictors? Does it mutate inputs or break existing APIs?
     - `EFMW-FULL`: Does the Linux case-sensitive import fix work both in editable install AND built wheel install, without breaking macOS/Windows case-insensitive filesystems or repo checksums?
     - `RSI`: Does updating the stale manifest hash fix ONLY the genuinely stale hash (verify by recomputing SHA-256 of the actual tracked file), and does modifying the source file still fail verification?
     - `Rotation`: Does the underflow fix in `expansion_rate_squared` preserve exact mathematical behavior (`fractions.Fraction` oracle check) for normal inputs AND near-zero/underflow inputs (`1e-200`, `0.0`, negative/edge inputs)?
3. **License, `CONTRIBUTING.md`, Duplicate PR/Issue Check:**
   - Verify LICENSE file and `CONTRIBUTING.md` (if present) on the fresh clone. Confirm every `CONTRIBUTING.md` requirement is satisfied.
   - Verify `gh pr list --repo enuminous/<repo> --state open` and `gh issue list --repo enuminous/<repo> --state open` have no duplicate open PR or issue for this exact bug.
4. **External Prose & Hygiene Gate (`pr_body.md`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/pr_prep/<repo>/pr_body.md`. Require `0` failures and `0` warnings.
   - Check EVERY number, filename, line number, function name, and test count claimed in `pr_body.md` against the actual fresh clone + patched run. Flag ANY discrepancy (even minor count or line-number drift!).
   - Verify ZERO em dashes (`—`), ZERO host paths, ZERO internal IDs, ZERO `Co-Authored-By`, ZERO AI/model/CLI self-references.

For `MMP` (5th repo):
5. **License & Issue-vs-PR Check:**
   - Confirm whether `enuminous/MMP` has a LICENSE file on `main` (and check `git log` / `README.md` / `lakefile.*` for any license notice).
   - Independently inspect `pr_prep/MMP/patch.diff`, `pr_prep/MMP/pr_body.md`, `cross_audit_evidence/MMP-proposed-binder.log`, and `MMP001A.lean` on the fresh clone (do NOT run `lake build` if Lean 4.19 toolchain is slow/heavy, just verify the exact diff against `MMP001A.lean` and the logged Lean 4.19 output).
   - Run `verify_apros_gate.py --dupes --strict` on `pr_prep/MMP/pr_body.md`.
   - Give an explicit recommendation: `OPEN_ISSUE_ONLY_NO_LICENSE` vs `READY_FOR_PR`.

## Required Output

Write a concise, machine-checkable audit report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/BLINDED_AUDIT_ENUMINOUS_PRS.md`

Start with a strict per-repo verdict table AND an overall header:
- `# VERDICT: PASS` (if all 4 MIT repos pass ALL gates with zero defects; note MMP status cleanly) OR `# VERDICT: FAIL` (listing exact blocking defects per repo with file:line and exact reproduction command).
- Include exact SHA-256 of each `patch.diff` and `pr_body.md` verified.
- Confirm `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/enuminous_prs_audit/` was deleted (`ls` absent) and ZERO pushes/PRs/issues were created.
