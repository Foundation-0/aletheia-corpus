Fixes three bugs confirmed on main (d564988): a NameError in the local FP8 decode path, mismatched FP8 scale key lookup between the remote and local paths, and BBP spike metrics computed from singular values rounded to 5 decimals. Each bug has a regression test that fails on main and passes with this patch.

## Root cause

1. Local FP8 decode without a scale tensor crashes. `src/tensor_xray/safetensors_xray.py:1328` calls `E4M3FN_LUT[...]`, but the module defines the table as `_E4M3FN_LUT` (line 51). Any local F8_E4M3 tensor with no paired scale tensor raised `NameError: name 'E4M3FN_LUT' is not defined`.

Through `inspect_safetensors_source` the exception is caught per anchor and stored as an `error` field, so the tensor silently decodes to nothing.

2. The remote and local FP8 paths look up different scale keys. Remote (`decode_safetensors_tensor`, line 265 on main) tries only `<stem>.scale` for names ending in `.weight`. Local (`_decode_local_safetensors_tensor`, line 1318 on main) tries only `<name>_scale_inv`.

A checkpoint using the other convention decodes without its scale on one path. Repro with E4M3FN code 1.0 and UE8M0 scale 2.0: the remote path returned 1.0 instead of 2.0, and the local path hit the NameError above.

3. BBP spike metrics are computed from rounded singular values. `svd_spectrum_summary` (line 318 on main) and `svd_subspace_summary` (line 908 on main) round `top_svals` to 5 decimals, and `compute_bbp_spike_metrics` (line 339) reads those rounded values.

A singular value below 5e-6 rounds to 0.0 and is dropped by the `> 0` filter. For a clean rank-1 delta with sigma_1 = 0.01 the detector returned `spike_detected=False` and `s1_over_s2=0.0`; the exact spectrum gives s1/s2 = 6.4e7 with top1 energy 1.0, which should detect.

## Changes

- `src/tensor_xray/safetensors_xray.py`: use `_E4M3FN_LUT` in the local decode else-branch; add a private helper `_fp8_scale_key_candidates` returning both conventions (`<stem>.scale`, then `<name>_scale_inv`), tried in order by both FP8 paths.

- `src/tensor_xray/safetensors_xray.py`: return `top_svals` unrounded in `svd_spectrum_summary` (2D and 1D returns) and `svd_subspace_summary`.

- `tests/test_fp8_bbp_regressions.py` (new): three tests, one per bug, on synthetic in-memory safetensors files with a stubbed transport. No network, no weight files.

## Validation

New tests on unfixed main (d564988):

```
3 failed in 0.18s
FAILED test_local_fp8_decode_without_scale_uses_e4m3fn_lut
  NameError: name 'E4M3FN_LUT' is not defined (safetensors_xray.py:1328)
FAILED test_fp8_scale_key_conventions_decode_identically
  NameError on the local .scale path; unscaled decode on the remote _scale_inv path
FAILED test_bbp_spike_metrics_use_unrounded_singular_values
  assert 0.0 > 0.0 (rounded top_svals zeroed sigma_2)
```

Full suite after the patch, Python 3.12.16, numpy 2.5.5, PYTHONDONTWRITEBYTECODE=1:

| interpreter flags | result |
| --- | --- |
| `-I -B` | 31 passed |
| `-I -O -B` | 31 passed, 1 pre-existing pytest warning (asserts stripped under -O) |
| `-I -B -W error` | 31 passed |

28 of the 31 tests are the pre-existing suite, unchanged. Under `-I` the suite needs the repo root on `sys.path` because `tests/test_cli_and_receipts.py` imports `tests.test_gguf_xray`; the runs above used `-o pythonpath="src ."` instead of changing that import.

Not addressed in this PR: the Gram matmul in `svd_spectrum_summary` runs in float32 (the `.astype(np.float64)` cast happens after `x @ x.T`), so small singular values carry float32 matmul noise and reported ratios are not float64-exact.

No detection flips in the new tests (ratios stay in the thousands against thresholds of 2.2 and 2.5), but changing matmul precision would alter the memory profile and every SVD output value, so it needs a separate decision.

> Automated posting by agentic team with human oversight.

