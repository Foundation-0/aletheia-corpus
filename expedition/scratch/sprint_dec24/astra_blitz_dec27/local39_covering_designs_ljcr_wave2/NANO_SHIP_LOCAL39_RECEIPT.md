# NANO_SHIP_LOCAL39_RECEIPT

## PR
- URL: https://github.com/Foundation-0/math0/pull/417
- Repo: Foundation-0/math0, base main, head study/covering-designs-ljcr-wave2
- Title: Add 14 zero-axiom covering design upper bounds below LJCR 1.2.1
- Target path: studies/covering-designs-ljcr-wave2/ (confirmed 404 on main before push)

## Commit
- SHA: 8e7c79507d149f5d4f2ed4b109129cba475bcee4
- Author + Committer: shahid arifuddin <shahid@askaconsult.com>
- No Co-Authored-By trailer, no model/vendor/CLI names, no internal IDs

## Checksums
- Source deliverable: sha256sum -c SHA256SUMS = 48/48 OK, exit 0 (verified before copy and again after all steps)
- Staged copy: 48/48 OK, exit 0
- git archive HEAD:studies/covering-designs-ljcr-wave2 extracted to /tmp/pr80_tree_check: 48/48 OK, exit 0, then removed
- Source junk scan: zero .lake/, __pycache__/, .pyc, .o, .html

## Staging
- git add -f studies/covering-designs-ljcr-wave2/ -> exactly 49 staged files (48 checksummed + SHA256SUMS), zero junk, zero extras

## Apros gate
- Staged body /tmp/pr80_ljcr14_body.md: PASS, 0 failures, 0 warnings (--dupes --strict, exit 0)
- Live body /tmp/pr80_ljcr14_live.md (fetched via gh pr view 417): PASS, 0 failures, 0 warnings, footer line present exactly once

## CI (gh pr checks 417 --watch)
- CodeQL: pass
- Analyze (actions): pass (41s)
- Analyze (python): pass (1m13s)
- All checks complete, all pass, exit 0

## Cleanup
- [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr80_math0_ljcr14 removed (after chmod -R u+w)
- /tmp/pr80_* removed (body, live body; tree check dir already removed)
- Source re-verified after cleanup: 48/48 OK, exit 0, source tree unmodified
