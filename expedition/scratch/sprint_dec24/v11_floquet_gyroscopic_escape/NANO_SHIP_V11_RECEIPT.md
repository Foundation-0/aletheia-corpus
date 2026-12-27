# Ship receipt: floquet-gyroscopic-escape study

- PR: [REDACTED_SECRET:private_org_ref]#51 (open)
- URL: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/51
- Branch: study/floquet-gyroscopic-escape -> main
- Path in repo: studies/floquet-gyroscopic-escape/
- Commit message: Add periodic switching, Floquet escape, and gyroscopic stabilization study

## Pre-flight

- Source checksums: 24/24 OK (before and after shipping)
- No .lake/, __pycache__/ or .pyc files in source
- Banned token scan of source: zero hits (internal IDs, /home/ paths, dashes, vendor names)

## Staging

- Temp clone created, branch cut from origin/main
- Deliverable copied with structure and executable bits preserved (check.sh = 100755)
- Clone checksums: 24/24 OK

## Gates

- verify_apros_gate.py on 3 staged .md files: 0 failures, 0 warnings
- PR body draft: 0 failures, 0 warnings (--dupes --strict)
- Live PR body read back: 0 failures, 0 warnings; blockquote present exactly once
- Live body identical to draft except one trailing newline added by GitHub

## CI

- verify: pass (6s), run 52112889711

## Cleanup

- Temp clone and both PR body temp files deleted
- Source deliverable untouched (24/24 OK after cleanup)
