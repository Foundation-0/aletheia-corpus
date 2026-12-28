# NANO SHIP RECEIPT: PR #381 Sadhu Conjecture 9.1 disproof to Foundation-0/math0

Date: 2026-12-27

## Result

SHIPPED. PR #381 opened against `main`.

- PR URL: https://github.com/Foundation-0/math0/pull/381
- PR number: 381
- Branch: `study/zarankiewicz-sadhu-conj91-disproof`
- Base: `main`
- Commit SHA: 4543f70636ae44a5847d1bc80205afe641f3c599
- Files changed: 9 (all under `studies/zarankiewicz-sadhu-conj91-disproof/`)
- SHA256SUMS entries: 8, `sha256sum -c SHA256SUMS` = 8/8 OK (verified in source and in target clone)

## Verification chain

1. Source manifest: `sha256sum -c SHA256SUMS` in source `deliverable/` = 8/8 OK, exit 0.
2. Junk scan in target copy: zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` files.
3. Target copy manifest: `sha256sum -c SHA256SUMS` = 8/8 OK, exit 0.
4. Duplicate PR check: `gh pr list --repo Foundation-0/math0 --state open` showed no existing Sadhu/Conjecture 9.1/Zarankiewicz disproof PR before opening.
5. apros gate on staged PR body: `verify_apros_gate.py pr45_body.md --dupes --strict` = PASS, 0 failures, 0 warnings, exit 0.
6. Live read-back: `gh pr view 381 --json body` fetched to `pr45_live_body.md`; gate on live body = PASS, 0 failures, 0 warnings, exit 0. Footer `> Automated posting by agentic team with human oversight.` present exactly once. Live body identical to staged body except one trailing newline added by GitHub.
7. CI: `gh pr checks 381` after wait = all pass:
   - Analyze (actions): pass (37s)
   - Analyze (python): pass (1m23s)
   - CodeQL: pass (3s)

## PR title and body hygiene

- Title: "Add Sadhu Conjecture 9.1 disproof study: exact infinite family z(10, 61+36j; 3, 6+3j) = 301+180j"
- Zero em dashes, zero host paths, zero internal IDs, zero model/vendor/CLI names in title, body, and commit message.
- Commit message written clean per repo convention (no agent trailer), matching prior commits in Foundation-0/math0.

## Cleanup

- Deleted temp clone `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr45_math0_sadhu_conj91/`.
- Deleted `pr45_body.md` and `pr45_live_body.md`.
- Source deliverable untouched (read-only throughout).
