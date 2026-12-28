# NANO SHIP RECEIPT: local16 qldpc w6 gross breaker

- PR: https://github.com/Foundation-0/math0/pull/420
- Repo: Foundation-0/math0, base main, head study/qldpc-weight6-and-high-efficiency-records
- Target path: studies/qldpc-weight6-and-high-efficiency-records/ (confirmed 404 on main before push)
- Commit: b239152a6a27729e69c492b2e1c66001257af4bf
- Commit message: Add 48 zero-axiom CSS qLDPC codes across weights 5 to 8
- Author/committer: shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By trailer

## Checksums

- Checksummed files N = 92 (wc -l SHA256SUMS)
- Source verify: 92/92 OK, exit 0 (before and after shipping; source tree unmodified)
- Copied tree verify: 92/92 OK, exit 0
- git archive HEAD:path extract verify: 92/92 OK, exit 0

## Staging

- git add -f staged exactly 93 files (92 checksummed + SHA256SUMS), all under target path, zero junk, zero extras

## Prose gate (verify_apros_gate.py --dupes --strict)

- Staged body /tmp/pr82_qldpc48_body.md: 0 failures, 0 warnings, exit 0
- Live body /tmp/pr82_qldpc48_live.md (read back via gh pr view): 0 failures, 0 warnings, exit 0
- Footer "Automated posting by agentic team with human oversight." present exactly once

## CI (gh pr checks 420 --watch)

- Analyze (python): SUCCESS
- Analyze (actions): SUCCESS
- CodeQL: SUCCESS
- PR mergeable state: MERGEABLE

## Cleanup

- Removed [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr82_math0_qldpc48 and /tmp/pr82_* (body, live body, tree check, logs)
- Source deliverable re-verified after cleanup: 92/92 OK, exit 0
