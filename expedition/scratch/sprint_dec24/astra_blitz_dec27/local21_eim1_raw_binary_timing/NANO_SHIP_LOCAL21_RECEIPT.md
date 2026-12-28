# NANO SHIP RECEIPT: PR #71 pulse timing codes to Foundation-0/math0

- PR: https://github.com/Foundation-0/math0/pull/406 (opened, not merged)
- Branch: study/binary-pulse-timing-codes -> main
- Commit: 50ecf13, author shahid arifuddin <shahid@askaconsult.com>, no co-author trailers
- Path: studies/binary-pulse-timing-codes/ (absent on main before push, confirmed)

## Verification chain
- Source sha256sum -c SHA256SUMS: 13/13 OK, exit 0, zero junk (.lake, __pycache__, .pyc, .o, .html)
- Target copy sha256sum -c: 13/13 OK
- Staged: exactly 14 files (13 checksummed + SHA256SUMS), zero missing/extra/junk
- git archive HEAD:studies/binary-pulse-timing-codes extracted to /tmp/pr71_tree_check: 13/13 OK, dir deleted

## Gates
- PR body staged gate (--dupes --strict): 0 failures, 0 warnings
- Live PR body read back to /tmp/pr71_pulse_live.md, gate: 0 failures, 0 warnings
- Footer "Automated posting by agentic team with human oversight." present exactly once
- Zero /home/ paths, zero internal IDs, zero em-dashes in PR body

## CI (all green)
- CodeQL: pass
- Analyze (actions): pass
- Analyze (python): pass

## Cleanup
- Clone dir [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr71_math0_pulse_timing/ deleted (chmod -R u+w first)
- /tmp/pr71_pulse_body.md, /tmp/pr71_pulse_live.md, /tmp/pr71_tree_check deleted
- Source re-verified after cleanup: 13/13 OK, exit 0
- Source directory never modified (read-only throughout)
