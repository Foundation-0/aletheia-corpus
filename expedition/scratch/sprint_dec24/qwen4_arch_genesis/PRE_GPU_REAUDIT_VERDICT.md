**VERDICT: `BLOCK_PRE_GPU`**

**B1–B12 STATUS TABLE**

| Blocker | Status | Evidence |
|---|---|---|
| B1 | FIXED | `architecture.py:764,786` — explicit AMP dtype alignment. |
| B2 | FIXED | `train_and_falsify_stage1.py:286–320,1062` — microbatch 8 reduces original 6,176 MiB floor to 772 MiB. |
| B3 | FIXED | `architecture.py:815–818` — connected BCE. Nonzero gradients in `cpu_selftest_receipt.json:76–77`. |
| B4 | FIXED | `architecture.py:565–572,804–818` — exclusively past, valid-only EMA baseline. |
| B5 | FIXED | `architecture.py:1062–1076` — causal fresh and offset-aware cached prefill. |
| B6 | STILL_OPEN | `train_and_falsify_stage1.py:1015–1022,1039–1044` — snapshot includes the first step crossing 140 seconds. Training can continue to 161 seconds. |
| B7 | STILL_OPEN | `architecture.py:1522,1546–1552` — assumes frame-end releases. Executed Qwen indexer charges 780,288 MACs versus actual 1,572,864. |
| B8 | STILL_OPEN | `train_and_falsify_stage1.py:569–572,1036–1039,1070–1108` — KG1 repaired. KG6 lacks trained tensor-activity checks and complete parameter-integrity enforcement across arms. |
| B9 | FIXED | `train_and_falsify_stage1.py:542–548,1071–1085` — same FP32 equal-work checkpoint, finite K8 metrics, independent BF16 copy. |
| B10 | STILL_OPEN | `train_and_falsify_stage1.py:1156–1166` — scoped teardown and persistence repaired. `run_stage1_gpu.sh:36–43` silently skips unavailable exit-VRAM measurement. |
| B11 | FIXED | `architecture.py:432–467,870–959`, `run_stage1_gpu.sh:24` — vectorized pruning/prefill and 2,400-second guard. |
| B12 | FIXED | `train_and_falsify_stage1.py:388–429,446,561–567` — five complete decode windows and dense-reference argmax validation. |

**NEW BLOCKERS**

- **N1 — TF32 integrity regression.** `train_and_falsify_stage1.py:472,485,1115` — TF32-enabled orthogonality multiplication can falsely fail the FP32 `1e-5` threshold.
- **N2 — Unsound numerical certificate.** `architecture.py:391–396,466–467` — FP32 epsilon allowance does not cover TF32 multiplication or final BF16 rounding.
- **N3 — Incomplete VRAM enforcement.** `train_and_falsify_stage1.py:348,1053–1066` — decode resets peak statistics before evaluation peak is checked. Actual 8 GiB safety remains unverified.
- **N4 — Fail-open sparse gate.** `train_and_falsify_stage1.py:558,566` — missing sparse benchmark or agreement metric can pass through defaults.

**DIAGNOSTICS**

- **EIM-1 — VERIFIED.** `architecture.py:238–245`, `cpu_selftest_receipt.json:109–128` — 37 releases, B2/L4 slack 0 and B2/L8 slack −4.
- **PTE — VERIFIED.** `train_and_falsify_stage1.py:707–727`, `cpu_selftest_receipt.json:66–69` — bounds separate 2 versus 3, one block actually pruned, error 0.000671 < 0.02.
- No additional definite AMP mismatch, forward causality leak, swallowed Python exception or bare `assert` identified. Static inspection only.
