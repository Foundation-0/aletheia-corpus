# NANO SHIP RECEIPT: PR #380 — [[126, 42, 8]] weight-8 CSS qLDPC code

## Result
- PR: https://github.com/Foundation-0/math0/pull/380 (OPEN)
- Title: `Add exact-certified [[126, 42, 8]] weight-8 CSS qLDPC code study`
- Branch: `study/qldpc-126-42-8-weight8` -> `main`
- Commit SHA: `bb05f8fa430745406bfb4f238afaac6be0e7653b`
- Files in PR: 22 (21 payload + SHA256SUMS), all under `studies/qldpc-126-42-8-weight8/`

## Verification chain
- Source deliverable: `sha256sum -c SHA256SUMS` = 21/21 OK (22 files), read-only, untouched.
- Temp clone: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr42_math0_qldpc126/` (deleted after PR creation).
- Duplicate check: no open PR for this branch/path before creation.
- Forbidden-file scan in clone: 0 hits (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
- Clone copy: `sha256sum -c SHA256SUMS` = 21/21 OK.
- Leak scan of deliverable: 0 hits for host paths (`[REDACTED_SECRET:unix_home_path]`) and internal IDs.

## Apros gate
- Staged body: `verify_apros_gate.py pr42_body.md --dupes --strict` -> PASS, 0 failures, 0 warnings, exit 0.
- Live read-back: `gh pr view 380 --json body` saved, gate re-run -> PASS, 0 failures, 0 warnings, exit 0.
- Live body byte-identical to staged body (GitHub adds one trailing newline).
- Footer `> Automated posting by agentic team with human oversight.` present exactly once.
- Body includes honest qualification vs `[[128, 20, 12]]` (`kd^2/n = 22.5`, this code 21.33) and an honest decoder note (no decoder implemented or benchmarked).

## CI status (all pass)
- Analyze (actions): pass, 39s
- Analyze (python): pass, 1m10s
- CodeQL: pass, 3s
- Run: https://github.com/Foundation-0/math0/actions/runs/52161549835

## Cleanup
- Temp clone, `pr42_body.md`, `pr42_live_body.md` all deleted. No existing repo checkout touched.
