# Nano Ship Receipt: V6 + M2 Studies

Date: 2025-12-27. Worker: vibe / mistral-5-0-nano. CPU only, CUDA_VISIBLE_DEVICES="".

## PR 1: Universal Exact-Rational Certificate Compiler + Lean 4 Proof Suite

- Repo: [REDACTED_SECRET:private_org_ref]
- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/41
- Branch: study/universal-rational-certificates
- Commit: a44e4e03e64483ee20f6040ba8bd1821ab95f8de
- Study dir: studies/universal-rational-certificates/
- Renames applied: R2_AUDIT_FINDINGS.md -> AUDIT_FINDINGS.md, r2_independent_audit.py -> independent_audit.py (references updated in run_all.py, theorem_checks.py; SHA256SUMS regenerated)
- run_all.py under -I -B, -I -O -B, -I -B -W error: ALL 14 CHECKS PASS, RC=0 (all three)
- sha256sum -c SHA256SUMS: RC=0 (23 files)
- Sweeps: zero /home/ paths, zero bare asserts, zero internal IDs, zero em-dashes
- apros gate 0/0: README.md, FINDINGS.md, AUDIT_FINDINGS.md, THEOREM_AND_LEAN_BLUEPRINT.md, PR body (local and live read-back)
- Automated posting line present in live body (count 1)
- CI: verify PASS (6s)

## PR 2: Audit of Kintali's Counting Argument + Scaled Kannan Bound

- Repo: Foundation-0/math0
- PR: https://github.com/Foundation-0/math0/pull/368
- Branch: study/kintali-counting-and-scaled-kannan-audit
- Commit: 1f702c996010d88787e11235eb7ba258ab8d9038
- Study dir: studies/kintali-counting-and-scaled-kannan-audit/
- run_all.py under -I -B, -I -O -B, -I -B -W error: PASS, RC=0 (all three)
- sha256sum -c SHA256SUMS: RC=0 (7 files)
- Sweeps: zero /home/ paths, zero bare asserts, zero internal IDs, zero em-dashes
- apros gate 0/0: FINDINGS.md, AUDIT_REPORT.md, THEOREM_AND_LEAN_BLUEPRINT.md, PR body (local and live read-back)
- Automated posting line present in live body (count 1)
- CI: Analyze (actions) PASS, Analyze (python) PASS, CodeQL PASS

## Cleanup

- /tmp/ship_v6_def removed
- /tmp/ship_m2_math0 removed
