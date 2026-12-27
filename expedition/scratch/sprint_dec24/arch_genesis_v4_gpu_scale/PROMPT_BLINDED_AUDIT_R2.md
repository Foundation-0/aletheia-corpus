You are an independent read-only blinded technical auditor reviewing a self-contained 1M-parameter sequence-modeling falsification and hardware-immunity suite located in the current working directory.

Audit strictly on the code and preregistration files present here (use parallel `read_file` calls; do not attempt to write files or run shell commands). Verify ALL of the following with exact file:line citations:
1. Parameter parity & fairness across all 4 primary arms (`llama`, `alibi`, `qwen4_mini`, `cdqi`) and 2 ablation controls (`cdqi_no_csot`, `cdqi_no_delay`): exact parameter budget parity, identical data streams/seeds/optimizer/LR schedule/tokens, zero target/future leakage in causal masks, convolutions, or prefix sums.
2. Hardware-immunity & quantization math (`cdqi_ih4.py`, `cdqi_1m_eval_hardware.py`, `cdqi_1m_sparse.py`): exact Q15.16 / INT8 / IH4 quantization operators, certified sparse pruning bounds, zero fallback/stub paths, zero fabricated telemetry or estimated power (fail-closed NVML in `cdqi_1m_telemetry.py`).
3. Hardware identity & guardrail integrity (`train_falsify_cdqi_1m.py`, `validate_cdqi_1m.py`, `pre_audit_cdqi_1m.py`, `run_cdqi_1m_gpu.sh`): verify the GPU identity check (`NVIDIA GeForce RTX 3080 Laptop GPU`, compute capability `(8, 6)`, NVML UUID match), memory ceiling (`4608 MiB`), `SHA256SUMS` / `CDQI_1M_PREREG.md` cryptographic seal, and fail-closed finalization.
4. Zero bare `assert` statements in `.py` files, zero hidden bypasses, zero silent NaN/Inf coercion.

Read `SHA256SUMS_SEAL.txt` and bind your report to that exact 64-hex digest.
Conclude with a clear structured verdict section containing:
- `BLINDED: YES`
- `VERDICT: PASS` (ONLY if zero blocking soundness/fairness/leakage defects remain; otherwise `VERDICT: FAIL` with exact file:line citations)
- `SHA256SUMS: <exact 64-hex digest from SHA256SUMS_SEAL.txt>`
