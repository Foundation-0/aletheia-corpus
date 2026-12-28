# NANO SHIP RECEIPT: GPU Strike 8 to Moissanite-Labs/kernels

## PR
- URL: https://github.com/Moissanite-Labs/kernels/pull/74
- Number: #74 (DRAFT)
- Branch: experiments/ssclv-b1-equilibrium-v5-native -> main

## Commit
- SHA: 0566f939abc47c8863d25b001df39f3000ee96e5
- Author: shahid arifuddin <shahid@askaconsult.com>, 0 Co-Authored-By
- Msg: "Add single-stream equilibrium dispatch, chunked loop verification and v5 fusion benchmarks"

## Files
- 102 staged (101 hashed + SHA256SUMS) at experiments/ssclv_b1_equilibrium_and_v5_native/

## R3 fix
- README.md: added NVML disclaimer (uncontrolled laptop GPU board only, excludes CPU incl. polling and system memory)
- New README SHA-256: 58dcfaf13dd1fc760d7d64d7930480bddac8e8faf53236f872ee7521ac3e92c8
- SHA256SUMS updated (README.md line only), sha256sum -c: 101/101 OK

## Gates
- apros README.md --dupes --strict: 0/0
- apros RESULTS.md --dupes --strict: 0/0
- apros PR body (staged + live): 0/0
- reproduce_cpu.sh (3-mode CPU): exit 0, byte-identical, 0 __pycache__
- Em dashes in README.md: 0

## CI + CodeQL
- 25/25 pass, 0 fail, 0 pending. CodeQL: pass. cpu-build-and-hygiene: pass.
- All verify-* (3.11/3.12/3.13), Analyze (actions/python): pass.

## Cleanup
- /tmp/ship_g8_kernels_pr, /tmp/pr_body_g8_kernels.md, /tmp/pr_live_g8_kernels.md: deleted
