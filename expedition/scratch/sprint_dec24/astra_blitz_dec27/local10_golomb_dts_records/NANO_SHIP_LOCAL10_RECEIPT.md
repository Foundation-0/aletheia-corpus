# NANO SHIP RECEIPT: Twelve Generalized Golomb Ruler Diameter Records

## PR

- Number: #385
- URL: https://github.com/Foundation-0/math0/pull/385
- Title: Add twelve generalised Golomb ruler diameter records with Lean proofs
- Branch: `study/generalized-golomb-diameter-records` -> `main`
- Commit SHA: `a5b40ab4f9dd17dc6d22589caa2c6bfa4024428e`

## Deliverable

- Target path: `studies/generalized-golomb-diameter-records/`
- Files committed: 17 (16 payload + SHA256SUMS)
- SHA256SUMS verification: 16/16 OK (in target location, pre-commit)
- No `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` artifacts found

## Gates

- Source manifest: 16/16 OK
- Apros gate on staged PR body (`--dupes --strict`): exit 0, 0 failures, 0 warnings
- Apros gate on live PR body read-back (`--dupes --strict`): exit 0, 0 failures, 0 warnings

## CI Status (all pass)

- Analyze (actions): pass (39s)
- Analyze (python): pass (1m34s)
- CodeQL: pass (2s)

## Content Summary

Twelve diameter improvements for generalized Golomb rulers:

- g=2: n=20 (148 vs 162), n=21 (166 vs 174)
- g=3: n=19..28 (83, 94, 105, 117, 130, 145, 159, 177, 191, 209)
- Largest drop: 116 -> 94 at (g=3, n=20), saving of 22
- 26 zero-axiom Init-only Lean 4.37.1 theorems
- Insertion maximality across 1,460 vacant positions

## Cleanup

- Temp clone `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr48_math0_golomb12/`: deleted
- Body files `pr48_body.md`, `pr48_live_body.md`: deleted
- Source deliverable: untouched (read-only respected)
