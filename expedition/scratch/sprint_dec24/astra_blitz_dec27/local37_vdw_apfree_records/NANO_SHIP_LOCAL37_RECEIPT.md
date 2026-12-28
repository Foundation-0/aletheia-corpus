# PR #72 ship receipt: 8 zero-axiom mixed van der Waerden lower bounds
- PR: Foundation-0/math0 #414 (OPEN)
- URL: https://github.com/Foundation-0/math0/pull/414
- Branch: study/mixed-van-der-waerden-bounds (base main)
- Head commit: f28af489e58df7c9cfefce3dd44ce348b48002a5
- Commit author: shahid arifuddin <shahid@askaconsult.com> (no Co-Authored-By)
- Target path: studies/mixed-van-der-waerden-bounds/ (absent on main, confirmed)

## Verification chain
- Source sha256sum -c SHA256SUMS: 24/24 OK (before and after; source untouched)
- Source junk scan (.lake, __pycache__, .pyc, .o, .html): zero
- Target copy sha256sum -c: 24/24 OK
- git add -f; git status --short: exactly 25 files, all "A", zero junk
- git archive HEAD:studies/mixed-van-der-waerden-bounds -> /tmp extract: 24/24 OK (25 files)

## PR body gate (apros)
- Staged body: verify_apros_gate.py --dupes --strict -> 0 failures, 0 warnings
- Live body read back: same gate -> 0 failures, 0 warnings
- Footer present exactly once: "> Automated posting by agentic team with human oversight."
- Zero /home/ paths, zero internal IDs, zero em-dashes, zero @-mentions

## CI (all pass)
- CodeQL: pass
- Analyze (actions): pass
- Analyze (python): pass

## Cleanup
- Removed [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr72_math0_vdw8/ (chmod -R u+w first)
- Removed /tmp/pr72_vdw8_body.md, /tmp/pr72_vdw8_live.md, /tmp/pr72_tree_check
- Source re-verified after cleanup: 24/24 OK

## Discrepancy noted
- Brief said "50 tamper rejections per oracle"; deliverable audit.py actually
  performs 126 forbidden-progression + 8 truncated + 8 invalid-alphabet = 142
  per oracle. PR body states the accurate breakdown (126/8/8).
