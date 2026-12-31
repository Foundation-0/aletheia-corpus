# SHIP_OPUS69 RECEIPT

## Live artifacts
- PR: https://github.com/Foundation-0/math0/pull/530 (Refs #523, cross-links #519/#521/#528)
- Branch: `study/j3o-f4-reduction-g8-vector`; commit `85f98a77041ee307c1dc52e04c0ad5fabb2f6795`
- CI (`gh pr checks 530`, RC=0): Analyze (actions) pass 41s; Analyze (python) pass 4m16s; CodeQL pass 2s
- #523 comment: https://github.com/Foundation-0/math0/issues/523#issuecomment-8247838383
- #54 comment: https://github.com/Foundation-0/math0/issues/54#issuecomment-8247839762

## apros gate (`verify_apros_gate.py --dupes --strict`, all 0 failures / 0 warnings)
- `README.md`: PASS 0/0 (staged, pre-push)
- `MANUSCRIPT.md`: PASS 0/0 (staged, pre-push)
- Live PR body (fetched via `gh pr view 530 --json body`): PASS 0/0; ends with the required line
- Live #523 comment (fetched via API): PASS 0/0
- Live #54 comment (fetched via API): PASS 0/0
- Live bodies byte-match staged files except GitHub's trailing newline

## Pre-push gates (in `studies/j3o-f4-reduction-g8-vector/`)
- `run_r4.py --write --jobs 4`: RC=0; `run_r4.py --check --jobs 4`: RC=0
- Output (both): `ALL PASS: 83 of 83 checks, 2682 items; full certificate` /
  `mutants 162 (mathematics 144, workload 11, guard 7): killed 162, survived 0, misattributed 0, killed only by an exception 0; checks with a mutant 83` /
  `R4 write|check: 3 modes, identical output, empty stderr; gate passed`
- `sha256sum -c SHA256SUMS.txt`: 6/6 OK; `PYCACHE=0`

## Fresh shallow clone (branch, depth 1; since deleted)
- `sha256sum -c SHA256SUMS.txt`: 6/6 OK
- `run_r4.py --check --jobs 4`: RC=0, exact output identical to the lines above; `PYCACHE=0`

## Scrub record (zero mathematical logic edits)
- `verify`/`mutate` copied byte-identical (digests match source); verifier/mutator stdout
  SHA-256 in the new receipt are byte-identical to the pre-ship source receipt
  (`ede14ede...`, `cd848f92...`), proving unchanged behavior
- `run_r4.py`: one authorized inventory edit only (report slot `REPORT.md` -> `README.md`)
- `MANUSCRIPT.md`: 16 dash replacements (U+2013/U+2014 -> ASCII `-`) plus whitespace-only
  sentence-boundary paragraph splits; whitespace-stripped content invariant verified

## Hygiene
- Leak scan (host paths, usernames, internal IDs, vendor/CLI names, secrets, em/en dashes,
  @-mentions in markdown): 0 leaks on directory, PR body, both comments (staged and live)
- Staging `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus69_ship` deleted: **STAGING_OPUS69_DELETED_OK**
