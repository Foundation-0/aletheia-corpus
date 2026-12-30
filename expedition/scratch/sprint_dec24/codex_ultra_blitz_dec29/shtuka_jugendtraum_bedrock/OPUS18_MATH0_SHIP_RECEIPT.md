# OPUS18 MATH0 SHIP RECEIPT

Date: 2026-12-30

## PR
- URL: https://github.com/Foundation-0/math0/pull/501
- Branch: feat/shtuka-jugendtraum-bedrock-comparison
- Commit: c011b14eb003ac6f5dc281973d02312e2077c85a
- Files: 11 (incl. .gitignore, SHA256SUMS)

## R4 parity (Python verifier)
- 3/3 byte-identical across modes; sha256: 87c519f046e778da583a5b3c25de875576a6f6b72c56ab05f3ec5db33b03bd8f
- checks: 156/156 pass, 0 fail; mutations: 36/36 rejected

## Lean receipt
- 34 theorems, import Init only; lake build rc=0; strict elaboration rc=0; leanchecker --fresh rc=0
- Axiom audit: subset of {propext, Classical.choice, Quot.sound}

## apros gate (--dupes --strict)
- README.md: 0/0; staged PR body: 0/0; live PR body (re-fetched): 0/0

## Hygiene
- Zero .lake/, __pycache__/, /home/ paths, secrets, internal IDs (OPUS-18, SOP-, LPI-, Door 5)
- SHA256SUMS verified on fresh clone: all OK

## Cleanup
- Both stage dirs (opus18_math0, opus18_math0_fresh) removed