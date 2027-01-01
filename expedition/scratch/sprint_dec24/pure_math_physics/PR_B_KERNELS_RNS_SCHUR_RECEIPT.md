# Kernels RNS and Schur PR receipt

- PR: https://github.com/Moissanite-Labs/kernels/pull/123
- State at read-back: OPEN
- Title: Add certified RNS and Schur kernels for Ampere+
- Branch: `feat/certified-rns-schur-sm8x-kernels`
- Base: `main` at `1fd7ac2bdc690b5178ea3b5a35ea93e41c670649`
- Head: `3a83bb543e541a14b7db7640551e06fc44653539`
- Diff: 8 files under `certified_rns_schur_sm8x/`; the PR body file was not committed.
- Completed: 2027-01-01T02:49:19Z

## Verification

- Both verifiers returned RC=0 in `-I -B`, `-I -O -B` and `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""`. Each produced byte-identical stdout across modes and 0 B stderr.
- Default runs passed without an upstream clone and reported `SKIPPED_NO_UPSTREAM_DIR`. Optional `--upstream-dir` runs also passed all three modes and matched all 153 source files.
- Repository-root runs matched folder runs. A fresh clone of the pushed branch repeated all six default runs with byte-identical output and passed the manifest.
- `py_compile` returned RC=0 with empty stderr. AST scans found 0 bare asserts in all three Python files and 0 float literals in both verifiers.
- `SHA256SUMS.txt` passed all 7 entries in staging and in the fresh clone.
- The prose gate reported 0 errors and 0 warnings on README, TOMOGRAPHY, TRANSCENDENTAL_ULP_GATE and the PR body. The live PR body was byte-identical to the local body and independently passed at 0 errors and 0 warnings.
- Required, expanded, dash and commit-message hygiene scans returned 0 hits. No bytecode cache remained in the packet.
- Final independent kernel and ULP reviews reported no blockers or value errors.

## Evidence boundary

The RTX 3080 Laptop GPU benchmark was not rerun during packaging. Its recorded `UNCONTROLLED_LAPTOP_NOT_CLAIMED` telemetry and benchmark claims remain labelled as receipt evidence. The CPU verifiers do not rederive benchmark timings, the 512-front result or the 65,536-cell batch, and the receipt has no residue channels for replaying GPU encoding.

The transcendental gate uses corrected fixed-width Table 3 column assignments confirmed by detailed Tables 8 and 11. Its numeric bands are empirical screening labels because the paper's binary64 values are lower bounds, not safety proofs.

Temporary staging, fresh-clone and verification-log directories were removed.
