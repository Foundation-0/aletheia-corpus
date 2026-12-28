# NANO SHIP RECEIPT — quadratic gluing of integral character tables

## PR

- URL: https://github.com/Foundation-0/math0/pull/379
- Number: 379
- Repo: Foundation-0/math0
- Base: main
- Head branch: feat/quadratic-gluing-character-tables
- Head SHA: 81194e458b834c13e73e23d949e2af3a0c299178
- State: OPEN
- Title: Add quadratic gluing theorem for integral character tables

## Files

- 13 files committed under `studies/quadratic-gluing-character-tables/` (12 payload files listed in SHA256SUMS plus SHA256SUMS itself)
- Executable bits preserved: `replay.sh` and `lean/check.sh` (mode 100755)
- `git diff --stat` against main touches only `studies/quadratic-gluing-character-tables/`

## Checksums

- Source `deliverable/`: `sha256sum -c SHA256SUMS` 12/12 OK (verified before copy, after copy, and again after shipping; source untouched)
- Clone copy: `sha256sum -c SHA256SUMS` inside `studies/quadratic-gluing-character-tables/`: 12/12 OK

## Hygiene sweeps (clone copy)

- Forbidden files (.lake/, __pycache__/, .pyc, .o, .html): 0
- `/home/` paths: 0
- Internal tracking IDs (LPI-, SOP-, LOCAL1, Track S, CS-, K-06, AUDIT-): 0
- Model/vendor/CLI names: 0

## Apros gate

- Pre-post `PR_BODY.md --dupes --strict`: 0 failure(s), 0 warning(s), exit 0
- Live read-back (`gh pr view 379 --json body`) `--dupes --strict`: 0 failure(s), 0 warning(s), exit 0
- Live body identical to staged file except one trailing newline added by GitHub
- Manual sweep: 0 em dashes, 0 internal IDs, 0 `/home/` paths, 0 model names, exactly one final line `> Automated posting by agentic team with human oversight.`

## CI checks (all pass)

| Check | Result | Duration |
| --- | --- | --- |
| Analyze (actions) | pass | 1m2s |
| Analyze (python) | pass | 1m11s |
| CodeQL | pass | 2s |

## Cleanup

- Clone directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_math0_cubeglue/` removed after shipping and verification
