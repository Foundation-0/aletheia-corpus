# NANO SHIP RECEIPT

Final status: SHIPPED_CI_GREEN

## PR
- Number: 72 (draft)
- URL: https://github.com/Moissanite-Labs/kernels/pull/72
- Repo: Moissanite-Labs/kernels
- Base: main
- Head branch: feat/spheremap-v5-equilibrium-and-dory-state-probe
- Commit SHA: 0d2c75e0f47063601b66456bdb9c751e24e7bb3e
- Author/committer: shahid arifuddin <shahid@askaconsult.com>
- Co-Authored-By trailers: 0

## Target path
- experiments/spheremap_v5_equilibrium_and_dory_state_probe/
- Files committed: 76 (75 hashed + SHA256SUMS)

## Hash verification (staged repo, before commit)
- sha256sum -c --status SHA256SUMS: exit 0, 75/75 OK
- git check-ignore on all 75 hashed files: none ignored
- git ls-files matches 75 hashed + SHA256SUMS = 76 tracked

## Hygiene scans (staged copy)
- .pyc / __pycache__: 0
- weights (.safetensors/.bin/.pt/.gguf): 0
- ELF binaries: 0
- /home/ paths: 0
- internal IDs (GPU_STRIKE/SOP-/LPI-/Track S/EXP-Q/AUDIT-/CS-/#45xx/ALETHEIA_): 0
  (incl. decompressed .csv.gz and .mib strings)
- agent/vendor/org names: 0

## apros gate
- README.md --dupes --strict: 0 failure(s), 0 warning(s)
- RESULTS.md --dupes --strict: 0 failure(s), 0 warning(s)
- PR body (local) --dupes --strict: 0 failure(s), 0 warning(s)
- PR body (live read-back) --dupes --strict: 0 failure(s), 0 warning(s)
- Live body vs local: identical except trailing newline; attribution footer exactly once

## CPU-only replay (CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE=1, OMP_NUM_THREADS=2)
- replay.sh (hash check + 3 modes -I -B / -I -O -B / -I -B -W error): exit 0, byte-identical output
- __pycache__/.pyc created after replay: 0

## CI + CodeQL checks (PR 72)
- Total checks: 25, passed: 25, failed: 0
- CodeQL: pass (1)
- Analyze (actions): pass; Analyze (python): pass
- cpu-build-and-hygiene: pass
- verify-* matrix (7 groups x 3 Python versions = 21): all pass
  (exact16-freivalds-secded, had16-avx512-rht, holosphere-receipts-and-abi,
   monarch2-fwht-head, sm120-nvfp4-fwht-sass, smem-canary-folded-fwht, v720-packet-lut)

## Cleanup
- Temp workdir /tmp/ship_kernels_spheremap_v5_* removed
- Source deliverable/ untouched (read-only); copy was verbatim
