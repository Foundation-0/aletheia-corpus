SINGLE agent; 0 workflow tools.

# Blinded Independent Audit: Upstream PR Package for `ProjectDXAI/math`

Audit the proposed PR patch and PR body in complete isolation without modifying any source files.

Inputs (READ-ONLY — NEVER edit):
- Local clean clone of upstream repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math`
- Proposed patch: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/patch.diff`
- Proposed PR body: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/pr_body.md`

Working copy for isolated audit ONLY:
- Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/.audit_snap/repo` via `git clone --no-hardlinks [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math ...` (and verify its `HEAD` matches `606354db541ace136a7a037a8bf54792108f9d57`).
- Delete `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/.audit_snap` completely (`chmod -R u+w` then `rm -rf`) BEFORE exiting.

## Gates to Verify (all MUST PASS for `# VERDICT: PASS`)
1. **Gate 1 — Clean Apply & Scope Minimality:**
   - Verify `git apply --check patch.diff`, apply it to `.audit_snap/repo`, inspect `git diff --stat` and `git status -s`, and verify `git apply -R --check patch.diff` works cleanly.
   - Verify ONLY the expected 7 files are touched (`.github/workflows/verify.yml`, `CITATION.cff`, `README.md`, `proof-guide.md`, `verifiers/offdiagonal_matroid_4kernel_receipt.json`, `verifiers/run_all.py`, `verifiers/verify_offdiagonal_matroid_4kernel.py`) and zero unintended changes or leftover files exist.
2. **Gate 2 — Relative-Path Receipt & Verifier Execution (R4 3-Mode Parity):**
   - Inspect `verifiers/verify_offdiagonal_matroid_4kernel.py` and `verifiers/offdiagonal_matroid_4kernel_receipt.json` AFTER applying the patch:
     - Confirm NO absolute host path (`/home/`, `/Users/`, `/root/`, `/tmp/`) remains in the JSON receipt or in `verify_offdiagonal_matroid_4kernel.py` or `patch.diff`.
     - Run BOTH Paper XL verifiers inside `.audit_snap/repo` (`verifiers/verify_offdiagonal_matroid_filtration.py` and `verifiers/verify_offdiagonal_matroid_4kernel.py`, or exact script names wired in `verifiers/run_all.py`) and verify BOTH pass with exit 0 (`18/18` theorems, `axioms=[]`, `5/5` faults rejected, `0` failures).
     - Verify `verifiers/offdiagonal_matroid_4kernel_receipt.json` is freshly regenerated cleanly (relative path, valid JSON, zero host paths) and `git diff verifiers/offdiagonal_matroid_4kernel_receipt.json` after re-running matches clean repository-relative behavior.
     - Check `python3 -I -B -m py_compile`, `python3 -I -O -B -m py_compile`, and `python3 -I -B -W error -m py_compile` on `verifiers/run_all.py` and `verifiers/verify_offdiagonal_matroid_4kernel.py`. Confirm zero bare `assert`s added in the patch diff.
3. **Gate 3 — CI Workflow, `CITATION.cff`, `README.md`, `proof-guide.md` Accuracy:**
   - Parse `.github/workflows/verify.yml` and `CITATION.cff` with Python (`yaml.safe_load`) and verify valid YAML and accurate Paper XL entries (no broken filenames, no wrong counts, no stale paths).
   - Verify every claim in `README.md`, `proof-guide.md`, and `pr_body.md` matches the actual files and outputs in the repo (especially theorem counts, verifier counts, paper count, and file names).
4. **Gate 4 — Prose, Privacy & Hygiene (`apros` + Leak Scan):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/pr_body.md` -> MUST exit 0 with `0 failure(s), 0 warning(s)`.
   - Verify ZERO em dashes (`—`), ZERO internal project IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `#45xx`), ZERO `/home/` or `/Users/` paths, and ZERO secrets in `patch.diff` and `pr_body.md`.
5. **Gate 5 — License & Upstream Hygiene:**
   - Verify `LICENSE` in `.audit_snap/repo` permits standard PR contributions (MIT / CC BY 4.0) and check `CONTRIBUTING.md` if present.
6. **Gate 6 — Clean Teardown & Immutability:**
   - Remove `.audit_snap/` completely and confirm `repo_math/` has `git status --short` empty and untouched `patch.diff` / `pr_body.md` SHA-256s.

## Output
Write a concise report (`<= 25 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/BLINDED_AUDIT_PROJECTDXAI_MATH.md`
First line MUST be `# VERDICT: PASS` or `# VERDICT: FAIL`. List every gate status with exact numbers/exit codes and SHA-256s of `patch.diff` and `pr_body.md`.
