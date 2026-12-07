# Blinded H4 Read-Only Pre-Spend Audit Request: `EXP-CONTSPH-V2` (`Caelis-v1`)

You are an independent, strict, adversarial read-only pre-spend auditor. Do NOT modify any files.
Inspect the files in `$PWD` (`prereg_caelis_v1.json`, `train_caelis_modal.py`, `caelis/configuration_caelis.py`, `caelis/modeling_caelis.py`, `caelis/benchmarks.py`, `caelis/caelis_interpose.py`, `tests/test_caelis_v1.py`) and audit for ANY P0 (crash/correctness/spend-safety/leakage blocker) or P1 (significant scientific/protocol/telemetry flaw) issues BEFORE real GPU spend on Modal.

## Mandatory Audit Checklist
1. **Modal Profile & Budget Safety (`train_caelis_modal.py`):**
   - Strictly pinned to `--profile ahraz-arifuddin` (refuses `mlabs` via CLI, `MODAL_PROFILE`, and live `modal profile current` on `--execute-live`).
   - Fail-closed `modal --profile ahraz-arifuddin app list --json` and `container list --json` check pre-run and post-run in `try/finally`.
   - Analytical worst-case spend `<= $2.50` USD and timeout `<= 900s`; Modal 1.7.0 `Image`, `App`, `serialized=True`, `pip_install` versions compatible with `google/gemma-4-E2B-it`.
   - Crash-proof `try/finally` `MODAL_SPEND_RECEIPT.json` flush and strict `WEIGHTS=0` outside `expedition/`.
   - Strict 2026 frontier allowlist (`google/gemma-4-E2B-it` only; blocks `Qwen2.5`, `SmolLM2`, `Llama`, `Claude`) and non-Claude H4 clearance receipt binding.
2. **GPU Runtime & Gemma-4-E2B-it Execution Correctness (`_run_gpu_experiment_impl`):**
   - Check for ANY runtime crashes on CUDA (dtype mismatch, device mismatch, `transformers 5.24.0` `AutoModelForCausalLM.from_pretrained` for `google/gemma-4-E2B-it`, tokenizer `digit_ids`, `pynvml` init/shutdown safety, OOM risk on 24 GiB L4, `evaluate_kill_gates` key parity with `eval_report` and `prereg_caelis_v1.json`).
   - Check NVML telemetry: real `<= 0.1s` polling over `>= 2.0s` sustained compute window after warm-up + `torch.cuda.synchronize()`, real `J/query` and `J/tok`, zero fabricated numbers, verbatim calibration disclaimer.
3. **Architecture & Benchmark Scientific Integrity (`modeling_caelis.py`, `benchmarks.py`, `caelis_interpose.py`):**
   - Verify the factored 3-body Cayley-Menger determinant contraction algebra: `det G_ijk = (1 - g_ij^2) + 2 g_ij (g_ik g_kj) - g_ik^2 - g_kj^2` matches exact 3x3 Gram determinant.
   - Verify exact $SO(d)$ + positive-scale invariance, zero positional embeddings, zero OOD leakage in `E1`/`E2`/`E3`/`E4a`, honest baseline comparison (`B0`, `B1`, `B2`, `Caelis-v1`).
   - Verify `tests/test_caelis_v1.py` has zero bare `assert`s and tests real failure paths.

## Required Output Format
Be concise and exact. List findings grouped by severity (`P0`, `P1`, `P2`, `P3`) with exact `file:line` references.
End with ONE exact verdict line:
`VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0)`
or
`VERDICT: HOLD (P0: <n> | P1: <m>)`
