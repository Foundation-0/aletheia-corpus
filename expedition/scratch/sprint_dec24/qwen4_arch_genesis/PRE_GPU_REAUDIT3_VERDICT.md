**VERDICT:** `BLOCK_PRE_GPU`

**STATUS TABLE**

| Item | Status | Evidence |
|---|---|---|
| B6 | FIXED | `train_and_falsify_stage1.py:1145–1155,1202–1208,1225` — crossing step excluded from checkpoint and accounting. |
| B7 | STILL_OPEN | `architecture.py:162–164,1180–1182,1591` — Qwen GDN recurrence overcharged. |
| B8 | FIXED | `train_and_falsify_stage1.py:477–537,578,637–642,1251` — trained integrity and activity across six arms. |
| B10 | FIXED | `run_stage1_gpu.sh:35–49`, `train_and_falsify_stage1.py:1344–1354` — fail-closed exit measurement and scoped teardown. |
| N1 | FIXED | `architecture.py:27–38`, `train_and_falsify_stage1.py:506–526` — TF32 disabled during integrity checks. |
| N2 | STILL_OPEN | `architecture.py:394–403,467,473–485,496–502` — FP64 pruning certificate does not bound FP32 score rounding. |
| N3 | FIXED | `train_and_falsify_stage1.py:1226–1232,1257–1273` — separate 6,144 MiB peak checks. |
| N4 | FIXED | `train_and_falsify_stage1.py:619–633` — missing sparse benchmark or agreement fields rejected. |

**REMAINING BLOCKERS**

- **B7** — Three state matmuls cost `3×8×16² = 6,144` MACs/token/layer, charged `12,288`. Excess is **4,718,592 MACs/sequence** at T=256. Both ledgers are affected.
- **N2** — Exact counterexample with four retained 16-token blocks, keys `(2³⁰,0)`, zero values, and one dropped block with keys `(2³⁰,−16)`, unit values. For `q=(1,1)` and zero null entry, FP32 scores tie while FP64 permits pruning at δ=0.001. Dense error is approximately 0.2 versus the claimed BF16 bound below 0.034.
- **Additional numerical gap** — `train_and_falsify_stage1.py:427,624–625` — `max(previous, NaN)` can conceal nonfinite decode errors and pass sparse validation.

No additional definite AMP mismatch, causal leak, swallowed exception or bare `assert` identified. Actual 8 GiB GPU safety remains unverified by static inspection.
