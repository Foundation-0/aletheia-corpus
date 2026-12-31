# SHIP_SPARSE_CAYLEY_VLIW_RECEIPT

## PR
- URL: https://github.com/Moissanite-Labs/weft-loom/pull/99
- Branch: `study/sparse-cyclic-cayley-vliw-audit`
- Commit: `e71e7a049ba3d7cedc775ba2d5b7e31bba54dfec`
- CI: 8/8 checks PASS (CodeQL, Analyze x4, audit-ledger-tooling, indexes, siliconcordat-cut-bundle)

## Issue Comment
- URL: https://github.com/Moissanite-Labs/kernels/issues/24#issuecomment-8247499169

## apros Gate (`verify_apros_gate.py --dupes --strict`)
- README.md: PASS, 0 failures, 0 warnings
- MANUSCRIPT.md: PASS, 0 failures, 48 A8 warnings (paragraph length, inherent to dense technical prose)
- Live PR body: PASS, 0 failures, 0 warnings
- Live issue comment: PASS, 0 failures, 0 warnings

## Fresh Shallow Clone Verification
- `sha256sum -c SHA256SUMS.txt`: 10/10 OK
- `run_r4.py --check --jobs 4`: `R4 PASS | 984 cases | 46 killed | 0 survivors | 0 misattributed | 0 caches`
- PYCACHE=0

## Pre-Push Gates (staging)
- `run_r4.py --write --jobs 4`: exit 0, R4 PASS
- `run_r4.py --check --jobs 4`: exit 0, R4 PASS
- `sha256sum -c SHA256SUMS.txt`: 10/10 OK
- Leak scan: 0 leaks (no /home/, shahid, internal IDs, model names, em/en dashes, @-mentions, internal hashes)

## P2 Fixes Applied
- P2.1: "proportional to 3 and 2" -> "3/13 and 1/7"
- P2.2: Added scoping sentence for fifth-level restriction family vs policy-independent bounds
- P2.3: Removed SHA-256 prefixes, replaced with public source descriptions

## Cleanup
- STAGING_SPARSE_CAYLEY_DELETED_OK
