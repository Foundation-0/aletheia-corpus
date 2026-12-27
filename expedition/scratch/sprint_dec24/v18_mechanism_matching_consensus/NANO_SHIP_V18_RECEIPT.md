# NANO SHIP V18 RECEIPT

- Status: SHIPPED (PR open, CI green)
- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/58 (#58)
- Repo: [REDACTED_SECRET:private_org_ref], base main
- Branch: studies/mechanism-matching-consensus
- Commit SHA: 215abe059edddeeea86e45939b4ece7b3009fe5b
- Commit message: Add exact social choice, VCG payment, stable matching, and Byzantine consensus study
- Target dir: studies/mechanism-matching-consensus/ (36 files: 35 in SHA256SUMS + SHA256SUMS itself)
- SHA256SUMS check in clone: 35/35 OK, RC=0
- Committed SHA256SUMS vs source deliverable: byte-identical (cmp clean)
- Content gates on shipped files: 0 /home/ paths, 0 em-dashes (U+2014), 0 internal IDs, 0 .html, 0 .lake/, 0 __pycache__/
- apros gate on FINDINGS.md, MECHANISM_MATCHING_CONSENSUS_REPORT.md, README.md: 0 failures, 0 warnings each (--dupes --strict)
- PR body: drafted per apros skill, pre-post gate 0 failures / 0 warnings (after splitting bullet blocks to clear paragraph-length warnings)
- PR opened via gh pr create with --body-file; PR #58
- Live read-back: gh pr view 58 body fetched, gate 0 failures / 0 warnings, footer "Automated posting by agentic team with human oversight." present exactly once; body identical to staged file except GitHub-added trailing blank line
- CI: check "verify" pass (5s), run https://github.com/[REDACTED_SECRET:private_org_ref]/actions/runs/52134816607/job/161209792332
- Isolated clone used: [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18 (never /tmp)
- Cleanup: chmod -R u+w then rm -rf of the isolate dir confirmed (path no longer exists)
- Tooling: PYTHONDONTWRITEBYTECODE=1, python3 -I -B throughout; no pkill/killall/leanchecker --help used
