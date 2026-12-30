# Task: Finish Stacked I3 PR on Foundation-0/aletheia (Resume from 0dfc1cc)

You are resuming a nearly-finished stacked PR job on `Foundation-0/aletheia`.
Branch `feat/i3-satisfiable-hypothesis-witness-guard` (commit `0dfc1cc9445fb32d843266478467434fd8d12ad6`, stacked cleanly on `origin/feat/claims-lock-and-planted-faults` `ebd17eb`) has ALREADY been committed and pushed to `origin` inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ship_work_i3_stacked`

Do NOT redo the porting work unless a check fails. Execute these exact steps quickly and cleanly:

1. **Verify `0dfc1cc` inside `ship_work_i3_stacked/`:**
   - Confirm `git log -n 1 --format='%H %an <%ae> %s'` has author `shahid arifuddin <shahid@askaconsult.com>` and zero `Co-Authored-By` lines.
   - Confirm `git diff --name-only ebd17eb..0dfc1cc` contains ONLY the 6 I3 files:
     `aletheia/audit_check.py`, `aletheia/claims_lock.py`, `aletheia/cli.py`, `aletheia/hypothesis_witness.py`, `tests/test_claims_lock_r5.py`, `tests/test_hypothesis_witness_i3.py`.
   - Scan `git diff ebd17eb..0dfc1cc` for zero host paths (`/home/`), zero secrets, zero internal IDs (`LPI-`, `SOP-`, `EXP-`, `CS-`, `KG-`, `AUDIT-`, `Track S`).
   - Run R4 3/3 pure-Python parity on the I3 & claims-lock test suites (with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=.`):
     - `python3 -I -B -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py`
     - `python3 -I -O -B -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py`
     - `python3 -I -B -W error -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py`
     (If `pytest` is not in system python3, use `unittest` or `$HOME/.venvs/aletheia-gpu/bin/python3` / `python3 -m unittest` — record the exact commands and pass counts.)
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` (`git status -s` + `sha256sum` on the 6 files) to confirm zero modifications were made there.

2. **Open (or verify) the Stacked PR via `gh`:**
   - First check: `gh pr list --repo Foundation-0/aletheia --head feat/i3-satisfiable-hypothesis-witness-guard --state all --json number,url,baseRefName,headRefOid,state,title`
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Draft the PR description in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/i3_stacked_pr_body.md` in Raz's voice (plain, technically crisp, British spelling, zero em dashes, zero stock AI phrasing, zero internal IDs, zero host paths). State clearly:
     - Stacked on PR `#171` (`feat/claims-lock-and-planted-faults`), isolating only the macro-closed I3 satisfiable-hypothesis witness guard (`6` files, `+2705/-35`).
     - What I3 checks (detecting vacuously satisfied Lean hypotheses across macro-expanded declarations, with witness checks and planted-fault regression coverage).
     - Exact R4 3/3 test counts and `0` host-path/secret leaks.
   - Gate the PR body with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/i3_stacked_pr_body.md`
     Fix until exit code is `0` (`0/0` violations).
   - If no open PR exists, create it with:
     `gh pr create --repo Foundation-0/aletheia --base feat/claims-lock-and-planted-faults --head feat/i3-satisfiable-hypothesis-witness-guard --title "Enforce macro-closed I3 satisfiable-hypothesis witness checks in claims lock" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/i3_stacked_pr_body.md`
   - If an open PR already exists, verify `baseRefName == feat/claims-lock-and-planted-faults` and update its body if needed so it matches the `apros`-verified file.

3. **Disk Cleanup (IMPORTANT: `/home` is 98% full):**
   - Remove the temporary working clones:
     `rm -rf [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ship_work_i3_stacked [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/pub_head26f3c71`
   - Confirm both directories are gone.

4. **Write Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/I3_STACKED_PR_RECEIPT.md` containing:
     - PR URL, PR number, base branch, head branch, commit SHA `0dfc1cc9445fb32d843266478467434fd8d12ad6`
     - Exact 6-file diff stat & hygiene scan results (`0` leaks)
     - R4 3/3 test results
     - `verify_apros_gate.py --dupes --strict` result (`0/0`)
     - Read-only verification of `publish/aletheia-s168-velocity-engine`
     - Cleanup confirmation (`ship_work_i3_stacked` and `pub_head26f3c71` deleted)
     - Final line: `# VERDICT: I3_STACKED_PR_SHIPPED_CLEANLY`
