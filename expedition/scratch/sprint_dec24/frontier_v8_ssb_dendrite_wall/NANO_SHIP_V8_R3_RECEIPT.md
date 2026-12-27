# NANO SHIP RECEIPT: V8 R3

## Pull request

- URL: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/47
- PR number: 47
- State: OPEN
- Repo: [REDACTED_SECRET:private_org_ref]
- Base: main
- Branch: study/ssb-dendrite-finite-thickness-r3
- Commit SHA: a8bbbc258255bcee294a32c10ff5d5113ad7b13e
- Target path: studies/ssb-dendrite-finite-thickness-r3/ (11 files, no .lake/ or *.olean)

## Pre-ship verification (in clean temp clone)

- SHA256SUMS: 10/10 OK, sha256sum -c exit 0
- Bare assert in .py: 0 matches
- Forbidden strings (/home/, shahid, LPI-, SOP-, Track S, CS-, EXP-Q, AUDIT-, model/vendor/CLI names, U+2014 em-dash): 0 matches
- Apros gate (verify_apros_gate.py --dupes --strict):
  - README.md: PASS, 0 failures, 0 warnings
  - FINDINGS.md: PASS, 0 failures, 1 warning (A8 paragraph length, non-fatal, same as audit)
  - R3_SSB_FINITE_THICKNESS_REPORT.md: PASS, 0 failures, 2 warnings (A8 paragraph length, non-fatal, same as audit)

## PR body gate

- Staged /tmp/pr_body_v8_r3.md: PASS, 0 failures, 0 warnings
- Live read-back (/tmp/live_pr_body_v8_r3.md via gh pr view --json body): PASS, 0 failures, 0 warnings
- Live body identical to staged body except one trailing newline added by GitHub
- Footer present exactly once: > Automated posting by agentic team with human oversight.

## CI checks (gh pr checks 47)

- verify: pass (6s), run https://github.com/[REDACTED_SECRET:private_org_ref]/actions/runs/52102167317/job/161105426200
- No other checks configured; status settled.

## Cleanup

- /tmp/ship_v8_r3 deleted
- /tmp/pr_body_v8_r3.md and /tmp/live_pr_body_v8_r3.md deleted
