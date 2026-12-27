# Nano ship receipt: anti-prior sub-34 study

## PR

- URL: https://github.com/Foundation-0/math0/pull/374
- Number: 374
- Repo: Foundation-0/math0
- Branch: study/problem51-anti-prior-obstructions (from origin/main f194310)
- Commit SHA: 9b5fa6fe327cac76ad271c146eab0a3f9ab074a3
- Target path: studies/problem51-anti-prior-obstructions/ (35 files, nothing outside this directory touched)

## Pre-ship deviations from the brief (fixed in scope, documented)

1. SHA256SUMS contains 34 entries, not 36 as the brief and audit verdict stated. The deliverable holds 35 files; SHA256SUMS covers all 34 files other than itself. All 34 verify OK. After the edits below the manifest was re-sealed: 34/34 OK.
2. The exact required wording "in every direction, an even number of parallel lines meet S" and the Kalmanovich-Nivasch attribution were absent from README.md and ANTI_PRIOR_SUB34_REPORT.md. Added one sentence to each file.
3. ANTI_PRIOR_SUB34_REPORT.md linked to ../../deliverable/upstream/LineAllEvenSets.lean.txt and ../../deliverable/LineEven34.lean, which do not exist in the target repo (dead links). Converted both to plain text.
4. The repo root .gitignore ignores *.log (LaTeX rule), which would have dropped all 20 logs/ files. Force-added logs/ via git add -f; the root .gitignore was not modified (out of scope).
5. The apros gate script is not at $HOME/.agents/skills/apros/scripts/verify_apros_gate.py (path does not exist). Used [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py instead.

## Verification results

- sha256sum -c SHA256SUMS inside studies/problem51-anti-prior-obstructions/: 34/34 OK, 0 failures (after re-seal).
- Hygiene scans: zero matches for /home/, shahid, LPI-, SOP-, Track S, CS-, EXP-Q, AUDIT-, vendor/CLI names, U+2014 em-dashes; zero bare assert in .py files; zero dead relative links.
- Exact wording present once in each of README.md and ANTI_PRIOR_SUB34_REPORT.md; Kalmanovich attribution present in both.
- Python 3-mode parity (verify.py): control34.txt exit 0 and near12.txt exit 1 in all three modes (-I -B, -I -O -B, -I -B -W error), identical output.
- apros gate (verify_apros_gate.py --dupes --strict), local staged files: FINDINGS.md, README.md, ANTI_PRIOR_SUB34_REPORT.md all exit 0, 0 failures (A8 paragraph-length warnings only: 1, 2, 24 respectively, same as the audit).
- PR body /tmp/pr_body_sub34.md: gate exit 0, 0 failures, 2 A8 warnings, 0 em-dashes.
- Live PR body read back via gh pr view 374 --json body: gate exit 0, 0 failures, 2 A8 warnings; footer "Automated posting by agentic team with human oversight." present exactly once; body identical to staged file apart from GitHub's trailing newline.

## CI checks (gh pr checks 374, all settled)

| Check | State | Duration |
|---|---|---|
| Analyze (actions) | pass | 43s |
| Analyze (python) | pass | 1m21s |
| CodeQL | pass | 2s |

## Cleanup

- /tmp/ship_anti_prior_sub34 deleted after push and verification.
- /tmp/pr_body_sub34.md and /tmp/live_pr_body_sub34.md deleted.
