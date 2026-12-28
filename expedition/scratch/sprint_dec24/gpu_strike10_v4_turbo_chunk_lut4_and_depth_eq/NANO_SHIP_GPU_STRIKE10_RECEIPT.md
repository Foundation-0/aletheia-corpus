# NANO SHIP RECEIPT: GPU_STRIKE10 v4-Turbo LUT4 + chunk lookup + depth eq

- PR: https://github.com/Moissanite-Labs/kernels/pull/76 (DRAFT, base main)
- PR number: #76
- Branch: experiments/v4-turbo-chunk-lut4-and-depth-eq
- Commit SHA: a6cb587a3d4599da22df871d8bdae943c0aec73d
- Author: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By trailers
- Destination: experiments/v4_turbo_chunk_lut4_and_depth_eq/
- File count: 77 staged (76 hashed + SHA256SUMS), all committed cleanly
- SHA256SUMS: 76/76 OK (sha256sum -c --status, verified pre-commit)
- Package size: 1.88 MiB, 0 model weights, 0 ELF/shared objects, 0 __pycache__/*.pyc/.lake
- Hygiene: 0 /home/ paths, 0 internal IDs, 0 em dashes in README.md/RESULTS.md
- apros gate (staged README.md): 0 errors, 0 warnings
- apros gate (staged RESULTS.md): 0 errors, 0 warnings
- apros gate (staged PR body, --dupes --strict): 0 errors, 0 warnings
- apros gate (LIVE PR body read-back via gh pr view, --dupes --strict): 0 errors, 0 warnings
- Live body matches staged body (only GitHub-added trailing newline)
- CI + CodeQL: 25/25 checks PASS (24 CI jobs + CodeQL), gh pr checks exit 0
- Checks: Analyze (actions), Analyze (python), CodeQL, cpu-build-and-hygiene,
  verify-exact16-freivalds-secded (3.11/3.12/3.13), verify-had16-avx512-rht (3.11/3.12/3.13),
  verify-holosphere-receipts-and-abi (3.11/3.12/3.13), verify-monarch2-fwht-head (3.11/3.12/3.13),
  verify-sm120-nvfp4-fwht-sass (3.11/3.12/3.13), verify-smem-canary-folded-fwht (3.11/3.12/3.13),
  verify-v720-packet-lut (3.11/3.12/3.13)
- Cleanup: /tmp/ship_g10_kernels_pr, /tmp/pr_body_g10_kernels.md, /tmp/pr_live_g10_kernels.md deleted
- GPU untouched: CPU-only throughout (CUDA_VISIBLE_DEVICES="" for all replay checks)
