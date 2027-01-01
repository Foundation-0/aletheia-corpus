# MATH0 Trophy PR Receipt

## PR

- URL: https://github.com/Foundation-0/math0/pull/632
- Repo: Foundation-0/math0
- Base: main
- Branch: feat/complete-multipartite-global-rigidity
- Title: Complete multipartite generic global rigidity in all dimensions
- Commit SHA: 4b6ae0344dc6e8dea35b8aefdc142283c2e971af
- Commit message: Add complete multipartite generic global rigidity proof and formalization

## Committed files (6, under studies/complete-multipartite-global-rigidity/)

- CompleteMultipartiteGlobalRigidity.lean
- PROOF.md
- README.md
- verify_rigidity_formula.py
- verify_gale_duality.py
- SHA256SUMS.txt

PR_BODY.md was used only as --body-file and was NOT committed. No .olean, .log, or STAGE_RECEIPT.md files were committed.

## Checksum audit (sha256sum -c SHA256SUMS.txt)

Staged directory (math0_pr_stage): exit 0, 5/5 OK
- CompleteMultipartiteGlobalRigidity.lean: OK
- PROOF.md: OK
- README.md: OK
- verify_rigidity_formula.py: OK
- verify_gale_duality.py: OK

Post-copy in clean clone (math0_ship_clone): exit 0, 5/5 OK (identical results)

## Leak scan (all 6 files + PR_BODY.md)

- /home/ paths: 0 hits
- Internal IDs (LPI-*, SOP-*, K-*): 0 hits
- N0/N1/N2 tokens: 0 hits
- AI vendor/model/CLI names: 0 hits
- Secret patterns (api key, token, password, ghp_, github_pat_): 0 hits

## apros gate receipts (verify_apros_gate.py --dupes --strict)

Staged files:
- README.md: PASS, 0 failures, 0 warnings (exit 0)
- PROOF.md: PASS, 0 failures, 0 warnings (exit 0)
- PR_BODY.md: PASS, 0 failures, 0 warnings (exit 0)

Live read-back (MATH0_TROPHY_PR_LIVE_READBACK.md, fetched via gh pr view --json body):
- PASS, 0 failures, 0 warnings (exit 0)
- Live body matches staged PR_BODY.md content (diff shows only a trailing newline added by the gh read-back)
