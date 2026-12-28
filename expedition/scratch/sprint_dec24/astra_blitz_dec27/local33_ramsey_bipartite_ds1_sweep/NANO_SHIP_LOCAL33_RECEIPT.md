# NANO_SHIP_LOCAL33_RECEIPT

Date: 2026-12-27
Target: Foundation-0/math0, branch study/ramsey-seven-lower-bounds
PR: https://github.com/Foundation-0/math0/pull/407
Title: Add seven zero-axiom Ramsey lower bounds and two three-colour biclique bounds

## Source verification
- sha256sum -c SHA256SUMS: 47/47 OK, exit 0 (before copy and after cleanup)
- Zero junk (.lake/, __pycache__/, .pyc, .o, .html)
- Source directory untouched (read-only throughout)

## Target verification
- studies/ramsey-seven-lower-bounds/ absent on main (404), proceeded
- Clone --depth 1 into [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr68_math0_ramsey7/
- Copied tree: 47/47 OK inside target, 48 files total
- git add -f: exactly 48 staged files, zero missing, zero extra, zero junk
- Commit bd0ab25, author shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By
- git archive HEAD:studies/ramsey-seven-lower-bounds extracted to /tmp/pr68_tree_check: 47/47 OK, exit 0; dir deleted

## Publication
- Branch pushed to origin
- PR body gate (staged): 0 failures, 0 warnings (--dupes --strict)
- PR #407 created, live body read back: 0 failures, 0 warnings, footer once
- CI checks all pass: CodeQL, Analyze (actions), Analyze (python)

## Cleanup
- Clone dir deleted (chmod -R u+w first), /tmp/pr68_* removed
- Final source re-verify: 47/47 OK, exit 0
