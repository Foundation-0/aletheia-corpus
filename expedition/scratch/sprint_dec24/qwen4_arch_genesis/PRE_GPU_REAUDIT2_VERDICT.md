**VERDICT: `BLOCK_PRE_GPU`**

**STATUS TABLE**

| Item | Status | Evidence |
|---|---|---|
| B6 | STILL_OPEN | `train_and_falsify_stage1.py:1125–1129,1175–1193,1210` |
| B7 | STILL_OPEN | `architecture.py:144–149,162–164,1538–1544,1569` |
| B8 | FIXED | `train_and_falsify_stage1.py:477–537,632–638,1231–1236` |
| B10 | FIXED | `run_stage1_gpu.sh:35–49`, `train_and_falsify_stage1.py:1323–1333` |
| N1 | FIXED | `architecture.py:27–38`, `train_and_falsify_stage1.py:506–526` |
| N2 | STILL_OPEN | `architecture.py:391–400,418–423` |
| N3 | FIXED | `train_and_falsify_stage1.py:1215–1217,1242–1248,609–614` |
| N4 | FIXED | `train_and_falsify_stage1.py:615–629,1049–1053` |

**REMAINING BLOCKERS**

- **B6** — Rollback exists only during the final five seconds. A 134 s + 7 s crossing captures an over-budget checkpoint and aborts at line 1210. Actual training can still exceed 140 s.
- **B7** — Observed releases and Qwen indexer are repaired. Executed FC fast attention still charges 3,158,016 versus 6,316,032 dense MACs at T=256. Chunk recurrence also omits 1,572,864 explicit matmul MACs before triangular solves.
- **N2** — TF32 and BF16 cast allowances repaired, but enclosure remains unsound. For dk=32, q=(1,1,0,…), identical keys=(4096,2⁻¹²,0,…), FP32 rounds the exact dot down to 4096. Added slack 2⁻¹³√2 rounds away, leaving an underestimated upper bound.
- **Residual VRAM gap** — `train_and_falsify_stage1.py:609–629,1247–1253` enforces decode peak only for FC-Net. Actual 8 GiB safety remains unverified.
- No additional definite AMP mismatch, causal leak beyond declared tolerance, teardown leak, swallowed exception, or bare `assert` identified. Static inspection only.
