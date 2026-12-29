# Finalize `enuminous` Outbound PR Bodies & Summary (NO Lean Rebuilds!)

ALL FIVE `patch.diff` files ALREADY exist under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/pr_prep/{Tortoise,EFMW-FULL,RSI,Rotation,MMP}/patch.diff`, AND `test_output.log` exists for all 4 Python repos while `cross_audit_evidence/MMP-proposed-binder.log` ALREADY contains the verified Lean 4.19 `exit=0` replay for `MMP`!

**HARD RULE:** Do NOT run `lake build` or `elan` on `MMP`! Simply copy/reference `cross_audit_evidence/MMP-proposed-binder.log` into `pr_prep/MMP/test_output.log` if needed.

## Exact Steps (~2 minutes total; DO NOT PUSH OR OPEN PRs YET!)
1. Inspect each of the 5 `patch.diff` files and `test_output.log` files (`Tortoise`, `EFMW-FULL`, `RSI`, `Rotation`, `MMP`) to confirm every diff is clean, minimal, free of strays/host paths, and backed by before-FAIL / after-PASS logs.
2. Check `LICENSE`, `CONTRIBUTING.md` (in `clones/<repo>/`), and live open PRs/issues (`gh pr list -R enuminous/<repo> --json number,title,state` and `gh issue list -R enuminous/<repo> --json number,title,state`) for all 5 repos to confirm 0 overlapping/duplicate PRs.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and draft crisp `pr_prep/<repo>/pr_body.md` for ALL 5 repos (line 1 = PR title, concise problem/repro/fix/verification in Raz's voice; 0 em dashes, 0 host paths, 0 usernames, 0 internal IDs).
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on EVERY `pr_body.md` — MUST exit `0` with `0` failures and `0` warnings!
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/PR_PREP_SUMMARY.md` (`<= 35 lines`) with a table: Repo | License / CONTRIBUTING | Open PR/Issue Check | `patch.diff` SHA-256 (12 hex) | Before -> After Test Result | `apros 0/0` | Status (`READY_FOR_BLINDED_AUDIT` for MIT repos vs `READY_PENDING_LICENSE_CHECK` for `MMP`).
