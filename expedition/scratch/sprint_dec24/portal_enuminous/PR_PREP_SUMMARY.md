# enuminous PR Prep Summary

All 5 `patch.diff` files are minimal, free of strays and host paths, and reverse-apply cleanly to their staged working copies. No Lean rebuild was run on MMP; its after-PASS evidence is copied from `cross_audit_evidence/MMP-proposed-binder.log`. No PRs were opened and nothing was pushed.

| Repo | License / CONTRIBUTING | Open PR/Issue Check | `patch.diff` SHA-256 (12 hex) | Before -> After Test Result | `apros 0/0` | Status |
| --- | --- | --- | --- | --- | --- | --- |
| Tortoise | MIT / absent | 0 PRs, 0 issues | `fe20082b0f57` | FAIL: 2/2 pytest, target leak accepted -> PASS: 4/4 pytest, leak rejected | 0 failures, 0 warnings | READY_FOR_BLINDED_AUDIT |
| EFMW-FULL | MIT / present | 0 PRs, 0 issues | `80aece4bd466` | FAIL: `ModuleNotFoundError`, pytest exit 2 -> PASS: 4/4 editable and wheel, checksums OK | 0 failures, 0 warnings | READY_FOR_BLINDED_AUDIT |
| RSI | MIT / present | 0 PRs, 0 issues | `9220530f4c51` | FAIL: 35/36, stale manifest hash -> PASS: 36/36, verify and replay PASS, changed-source rejected | 0 failures, 0 warnings | READY_FOR_BLINDED_AUDIT |
| Rotation | MIT / absent | 0 PRs, 0 issues | `a58279ec762b` | FAIL: `ZeroDivisionError` at 1e-200, 34/34 suite -> PASS: 35/35, exact Fraction oracle | 0 failures, 0 warnings | READY_FOR_BLINDED_AUDIT |
| MMP | none / absent | 0 PRs, 0 issues | `562acff1a54d` | FAIL: unknown identifier `f`, missing theorem -> PASS: Lean 4.19.0 `exit=0`, 11148 finite cases | 0 failures, 0 warnings | READY_PENDING_LICENSE_CHECK |

Gate command: `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict pr_prep/<repo>/pr_body.md` exited 0 on all 5 bodies.
