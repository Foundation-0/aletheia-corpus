# WEFT PR Ship Receipt: signed-precond-alignment-gpu

- **PR**: https://github.com/Moissanite-Labs/weft-loom/pull/92
- **Branch**: `feat/signed-precond-alignment-gpu` from `main`
- **Directory**: `studies/signed-precond-alignment-gpu/` (42 files)
- **Date**: 2026-12-30

## Verification (CPU-only, CUDA_VISIBLE_DEVICES="")

- `sha256sum -c SHA256SUMS`: RC=0 (staged + fresh clone)
- `run_r4.py`: 3 modes byte-identical stdout (491 bytes), 0 stderr, 16/16 source mutations rejected
- `verify_astra09_signed_spinor.py` under `-I -B`, `-I -O -B`, `-I -B -W error`: all RC=0, 44 semantic mutations rejected
- Total: 60/60 mutations rejected
- `analyze.py`: RC=0 (regenerates LINEAR.csv, SPIN.csv, BOOTSTRAP.csv)
- `audit_inputs.py`: RC=0 (64/64 input hashes, 65536/65536 labels, 256/256 permutations)
- Fresh-clone replay in `$HOME/.cache/pr_stage/weft_signed_precond_gpu_verify`: all pass

## Apros gate (0/0 required)

- `README.md`: 0 failure(s), 0 warning(s)
- `REPORT.md`: 0 failure(s), 0 warning(s)
- PR body (staged): 0 failure(s), 0 warning(s)
- PR body (live, re-fetched): 0 failure(s), 0 warning(s)

## Results shipped

- PASS: gamma=-2 signed preconditioning, 6/6 held-out gates, 66% worst-case tick reduction, 27.8%-77.3% setup-inclusive wall-clock reduction, 1.05e-10 FP64 adjoint gradient check
- PARTIAL: smooth alignment eliminates wrong-hemisphere trapping (16/16 plateau contrasts) and reduces synthetic NLL, but fails preregistered 8x depth-drift gate at K=128; literal FP32 conformal boost peak norm defects >1e8
- 256 NVML windows, 2.087 Wh total metered energy

## Hash-locked files with internal IDs (documented in README)

PREREGISTRATION.json, INPUT_SHA256SUMS, guard.sh, common.py, linear.py, spin.py, and files under receipts/ retain original workflow identifiers. These are cryptographically hash-locked; modifying them breaks the receipt chain that the verifier checks. Documented honestly in README.md "Evidence boundary" section.

## Cross-references

- weft-loom#91 (spinor LLG operator audit)
- kernels#91
- holosphere#37

## Cleanup

Both `$HOME/.cache/pr_stage/weft_signed_precond_gpu` and `$HOME/.cache/pr_stage/weft_signed_precond_gpu_verify` deleted.
