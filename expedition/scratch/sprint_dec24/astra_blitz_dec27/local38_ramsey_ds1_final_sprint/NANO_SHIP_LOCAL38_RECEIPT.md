# NANO SHIP RECEIPT: local38 ramsey five checked bounds

- PR: https://github.com/Foundation-0/math0/pull/418
- Repo: Foundation-0/math0, base `main`, head `study/ramsey-five-checked-bounds`
- Target path: `studies/ramsey-five-checked-bounds/` (confirmed 404 on main before push)
- Commit: 62817cc55ee0c6cd2d616fc3040b937f5e4221ef
- Commit author/committer: shahid arifuddin <shahid@askaconsult.com>
- Commit message: "Add five zero-axiom checked Ramsey lower bounds" (no co-author trailer, no vendor/CLI names)

## Checksums
- Source `deliverable/`: `sha256sum -c SHA256SUMS` -> 19/19 OK, exit 0 (verified before copy and again after cleanup)
- Copied tree: 19/19 OK, exit 0
- `git archive HEAD:studies/ramsey-five-checked-bounds` extracted and checked: 19/19 OK, exit 0
- Staged files: exactly 20 (19 checksummed + SHA256SUMS), zero junk, zero extras

## Apros gate (verify_apros_gate.py --dupes --strict)
- Staged body `/tmp/pr79_ramsey5_body.md`: PASS, 0 failures, 0 warnings, exit 0
- Live PR body read back via `gh pr view 418 --json body`: PASS, 0 failures, 0 warnings, exit 0
- Footer `> Automated posting by agentic team with human oversight.` appears exactly once

## CI (gh pr checks 418 --watch)
- Analyze (actions): pass
- Analyze (python): pass
- CodeQL: pass
- All checks complete, all pass

## Cleanup
- Removed `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr79_math0_ramsey5` (after `chmod -R u+w`)
- Removed `/tmp/pr79_ramsey5_body.md`, `/tmp/pr79_ramsey5_live.md`, `/tmp/pr79_tree_check`
- Source `deliverable/` untouched (read-only throughout); final re-verify 19/19 OK, exit 0
