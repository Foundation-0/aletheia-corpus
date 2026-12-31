# PR Ship Task: `studies/langlands-shtuka-hodge-grothendieck/` -> `Foundation-0/math0`

You are shipping the audited, sealed pure-mathematics bundle at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi448_langlands_shtuka_x_hg/`
to **`Foundation-0/math0`** as a clean pull request (`feat/langlands-shtuka-hodge-grothendieck`).

## Prerequisites & Mandatory Rules
1. **Read the `apros` skill first:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting `README.md`, commit message, or PR description! Every piece of public prose MUST pass `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` with `0` errors / `0` warnings (both staged AND live on the GitHub PR body!).
2. **Preserve the exact 9 sealed files VERBATIM (ZERO re-sealing!):**
   - Copy ONLY these exact 9 files (`8` sealed files + `SHA256SUMS.txt`) byte-identically into `studies/langlands-shtuka-hodge-grothendieck/bundle/`:
     - `MANUSCRIPT.md`
     - `STUDY_REPORT.md`
     - `verify_langlands_hg.py`
     - `independent_checks.py`
     - `mutate_langlands_hg.py`
     - `run_r4.py`
     - `langlands_hg_certificates.json`
     - `R4_RECEIPT.json`
     - `SHA256SUMS.txt` (SHA-256 `db185304f6ec3fb433f7b270c3d610d264e89aff3a04f94ff38e87fdb027edd5`)
   - Do NOT copy `AUDIT_*.md`, `BRIEF_*.md`, `ASTRA87B_REPAIR_RECEIPT.md`, `build_snap_*.py`, or `*.log`!
   - Write a crisp, clear, Raz-voice `studies/langlands-shtuka-hodge-grothendieck/README.md` OUTSIDE `bundle/` summarizing the four verified axes (Axis A: connecting-map length loss $I_T(r)-I_T(\min(r,v(t)))$ & coupled types `(0,3,3)/(0,2,4)`; Axis B: exact 29-reading / 19-reading Albert cubic recovery with Jacobian rank 29 + 140 separating 4-subsets across 8 octonion orders + integral cone facet ranks 26/25; Axis C: minimal real-dim 8 quaternionic period counterexample `(8,0)/(4,4)` separating trace-self-dual rigidity from polarization; Axis D: symmetric two-flag ambiguity width $4+\sum_{s\in S}(s+1)$ & threshold rank refining Hajdu & Tijdeman 2001 `N0`), exact reproduction commands (including RO-directory check), and pointing to `bundle/SHA256SUMS.txt`.
   - **External Trust Anchor:** Include the **verbatim full `bundle/SHA256SUMS.txt`** AND the SHA-256 digest of `SHA256SUMS.txt` (`db185304f6ec3fb433f7b270c3d610d264e89aff3a04f94ff38e87fdb027edd5`) in the GitHub PR body so tamper-evidence against coordinated re-sealing is anchored externally!
3. **Strict Public Prose & Cleanliness:**
   - ZERO internal tracking codes (`LPI-*`, `OPUS-*`, `ASTRA-*`, `SOP-*`, `EXP-Q*`, `Track S*`, `CS-*`, `K-*`, `AUDIT-*`, `Door *`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor/CLI names, ZERO em/en dashes (`—`/`–`), ZERO `@`-mentions.
   - End the PR body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
4. **Staging Clone, Push, PR, CI Wait & Fresh Shallow Clone Verification:**
   - Create staging clones under `$HOME/.cache/ship_langlands_hg_math0` (and `/tmp` or `$HOME/.cache/ship_tmp` for `TMPDIR` if `/tmp` is tight) so disk space is guaranteed clean! Clean up ALL staging/clone directories completely before exiting!
   - Check existing open PRs/branches on `Foundation-0/math0` first so there is zero collision.
   - Create branch `feat/langlands-shtuka-hodge-grothendieck`, place the 9 files in `studies/langlands-shtuka-hodge-grothendieck/bundle/` and `README.md` in `studies/langlands-shtuka-hodge-grothendieck/README.md`.
   - Verify `sha256sum -c SHA256SUMS.txt` (8/8 OK) AND `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` inside `bundle/` (exit 0, `108/108` mutations, `PYCACHE=0`).
   - Run `verify_apros_gate.py --dupes --strict` on `studies/langlands-shtuka-hodge-grothendieck/README.md` AND the drafted PR body file (MUST be `0/0`).
   - Commit cleanly, push `feat/langlands-shtuka-hodge-grothendieck`, open PR on `Foundation-0/math0`.
   - Fetch the LIVE PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body` and run `verify_apros_gate.py --dupes --strict` on it (`0/0`)!
   - Wait for ALL GitHub Actions CI checks to finish GREEN (fail if any fail).
   - Do a **fresh shallow clone** into `$HOME/.cache/verify_langlands_hg_clone`, verify `sha256sum -c SHA256SUMS.txt` (8/8 OK), `run_r4.py --check --jobs 2` (exit 0, `PYCACHE=0`), and byte-identity of all 9 files against the original bundle!
   - Delete BOTH `$HOME/.cache/ship_langlands_hg_math0` and `$HOME/.cache/verify_langlands_hg_clone` (`test ! -e ...`).

## Deliverable
Write a concise (`<= 35 lines`) ship receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi448_langlands_shtuka_x_hg/SHIP_ASTRA87B_MATH0_RECEIPT.md`
containing the live PR URL, branch name, full commit SHA, CI check table (all GREEN), `apros 0/0` staged & live proof, fresh shallow clone R4 PASS output, verbatim `SHA256SUMS.txt` digest (`db185304f6ec...`), and `STAGING_ASTRA87B_ABSENT_OK`.
