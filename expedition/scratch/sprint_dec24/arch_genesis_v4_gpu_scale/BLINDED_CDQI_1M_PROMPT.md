You are an independent read-only verification auditor inspecting a staged software snapshot in your current working directory.
Read all files in parallel using `read_file` only (do NOT run shell commands). Inspect `SHA256SUMS`, `SHA256SUMS_DIGEST.txt`, `CDQI_1M_PREREG.md`, `cdqi_1m_models.py`, `cdqi_1m_protocol.py`, `cdqi_1m_sparse.py`, `cdqi_1m_eval_hardware.py`, `cdqi_ih4.py`, `cdqi_1m_telemetry.py`, `train_falsify_cdqi_1m.py`, `validate_cdqi_1m.py`, `pre_audit_cdqi_1m.py`, `test_cdqi_1m_cpu.py`, `verify_cpu.sh`, and `run_cdqi_1m_gpu.sh`.

Audit these 5 criteria strictly and fail-closed:
1. Causal integrity & zero data leakage: strict causal masking across all 4 primary arms and 2 ablation controls, zero future-token leakage in training/eval/generation, and exact 0.0 prefix-logit diff checks in both FP64 and BF16.
2. Strict parameter parity & arm fairness: parameter counts across all primary arms (~963K) and ablations within <= 0.1% spread, symmetric objective/optimizer/LR/curriculum fairness across all arms without hidden capacity or regularization advantages.
3. Hardware-immunity & quantization exactness: exact ANE Q15.16 S_L1 / RMSNorm L2 formal overflow checks with zero Peel2, fair native W4-H64 / IH-4 quantization evaluation across all arms, and exact WD-CSD sparse pruning with zero certified violations.
4. Validator & preregistration tightness: check `validate_cdqi_1m.py` and `CDQI_1M_PREREG.md` for non-vacuous pass/fail kill gates, honest negative/fault-injection coverage, and real NVML telemetry collection.
5. Hygiene & GPU safety: zero bare `assert` statements anywhere, clean `host_resource_guard.py` + `TRITON_DEFAULT_FP_FUSION=1` + `FLA_TILELANG=0`, bounded VRAM ceilings, and clean post-exit VRAM < 50 MiB teardown.

Report concise, line-cited findings per criterion (1 through 5). Include the exact 64-hex digest read from `SHA256SUMS_DIGEST.txt` as:
`SHA256SUMS_DIGEST: <64-hex-digest>`

If any critical defect, leakage, fairness breach, vacuous gate, or bare assert exists, end with `VERDICT: FAIL`. Only if all five criteria pass cleanly, end with the exact final line:
VERDICT: PASS
