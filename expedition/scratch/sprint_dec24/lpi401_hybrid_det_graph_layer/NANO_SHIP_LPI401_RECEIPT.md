# Ship receipt: embedded deterministic graph layer study

## Target
- PR: https://github.com/Moissanite-Labs/weft-loom/pull/68
- Branch: study/embedded-deterministic-graph-layer (from origin/main)
- Path in repo: studies/embedded-deterministic-graph-layer/
- Commit: 6921e13 "Add certified split-stream deterministic graph layer study for sequence models"
- Title: Add certified split-stream deterministic graph layer study for sequence models

## Pre-flight
- Source checksums: 24/24 OK (before and after shipping)
- No .lake/, __pycache__/, or .pyc files in deliverable/
- Deliverable directory never modified (read-only copy source)

## Staging
- Temp clone: [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401_hybrid_graph (deleted after use)
- Copied with cp -a, preserving lean/check.sh executable bit (git mode 100755)
- Staged copy checksums: 24/24 OK

## Gates
- Apros gate on staged README.md, FINDINGS.md, HYBRID_DETERMINISTIC_GRAPH_LAYER_REPORT.md: 0 failures, 0 warnings
- Apros gate on drafted PR body (--dupes --strict): 0 failures, 0 warnings
- Live PR body read back via gh, gate re-run: 0 failures, 0 warnings
- Live body matches drafted body (only trailing newline added by GitHub)
- Automated-posting blockquote present exactly once, as final line
- Manual sweeps: zero em-dashes, zero internal IDs, zero /home/ paths, zero usernames
- PR body references issue #66 once (dupes rule satisfied)

## CI status (all 8 checks pass)
- Analyze (actions): pass, 38s
- Analyze (c-cpp): pass, 1m2s
- Analyze (javascript-typescript): pass, 46s
- Analyze (python): pass, 1m4s
- CodeQL: pass, 2s
- audit-ledger-tooling: pass, 8s
- indexes: pass, 7s
- siliconcordat-cut-bundle: pass, 19s

## Cleanup
- Temp clone deleted: [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401_hybrid_graph
- Temp PR body files deleted: ship_lpi401_pr_body.md, ship_lpi401_live_body.md
- Source deliverable re-verified after cleanup: 24/24 OK
