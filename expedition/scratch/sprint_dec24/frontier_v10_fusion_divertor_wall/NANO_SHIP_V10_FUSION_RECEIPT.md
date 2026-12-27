# NANO SHIP RECEIPT: frontier_v10_fusion (PR #48)

## PR
- URL: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/48
- Number: 48
- Repo: [REDACTED_SECRET:private_org_ref]
- Base: main
- Head branch: study/fusion-divertor-stability-wall
- Commit SHA: ed47f0576ef736e32d78a3e3f01ff4d01a23bdba
- Title: Add tokamak fusion divertor detachment stability wall and two-species blend obstruction study
- Target path: studies/fusion-divertor-stability-wall/ (11 files, no .lake/ or *.olean caches)

## Pre-ship verification (in clean temp clone /tmp/ship_v10_fusion)
- SHA256SUMS: 10/10 OK, `sha256sum -c` exit 0
- Bare `assert` scan (.py): 0 hits
- Forbidden strings (/home/, shahid, LPI-, SOP-, Track S, CS-, EXP-Q, AUDIT-, model/vendor/CLI names): 0 hits
- Em-dashes (U+2014): 0 hits
- Apros gate `--dupes --strict` on deliverable markdown: README.md exit 0 (0 failures), FINDINGS.md exit 0 (0 failures, 1 A8 warning), FUSION_DIVERTOR_STABILITY_REPORT.md exit 0 (0 failures, 8 A8 warnings). Warnings match the audit's non-blocking A8 notes.

## PR body gate
- Staged /tmp/pr_body_v10_fusion.md: PASS, 0 failures (1 A8 paragraph-length warning on the results bullet list), exit 0
- Live read-back (/tmp/live_pr_body_v10_fusion.md via `gh pr view 48 --json body`): PASS, 0 failures, exit 0; byte-identical to staged body except one trailing newline added by GitHub
- Footer `> Automated posting by agentic team with human oversight.` present exactly once

## CI checks (gh pr checks 48)
- verify: pass (6s), run https://github.com/[REDACTED_SECRET:private_org_ref]/actions/runs/52102634354/job/161106918108

## Cleanup
- /tmp/ship_v10_fusion deleted
- /tmp/pr_body_v10_fusion.md, /tmp/live_pr_body_v10_fusion.md, /tmp/gate_out.txt deleted
- No /tmp/*v10_fusion* paths remain
