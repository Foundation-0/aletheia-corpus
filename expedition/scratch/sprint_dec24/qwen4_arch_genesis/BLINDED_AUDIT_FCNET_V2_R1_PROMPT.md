# Independent Pre-GPU Technical Verification & Code Review (Read-Only)

You are conducting a strict, independent, read-only mathematical and code-correctness review of a neural sequence architecture and GPU benchmark harness in the current directory:
- `FC_NET_V2_DESIGN_AND_PREREG.md`
- `architecture_v2.py`
- `train_and_falsify_stage2.py`
- `run_stage2_gpu.sh`
- `cpu_selftest_receipt.json`
- `SHA256SUMS`

Do NOT modify any files (the directory is read-only) and do NOT run GPU workloads. You may inspect all files and run pure-CPU verification checks (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).

## Review Scope — Verify Every Mathematical & Engineering Claim
Inspect `architecture_v2.py`, `train_and_falsify_stage2.py`, and `run_stage2_gpu.sh` thoroughly across all 5 dimensions:
1. **Causal Integrity & Streaming Parity:**
   - Across all 5 arms (`llama`, `qwen4_mini`, `fc_static_deep`, `fc_v2_no_comp`, `fc_net_v2`), verify whether ANY future token can influence the loss, compiler state, attention weights, causal entropy regularization (`0.005`), or `ClusteredCertifiedArchive` spherical K-means clustering during training, evaluation, or decode.
   - Verify whether `ClusteredCertifiedArchive` fits centroids strictly over prefix tokens (`<= t`) and whether streaming decode matches parallel forward across all `fc_*` arms.
2. **Certified Pruning Bound & Accounting Soundness (`ClusteredCertifiedArchive`):**
   - Check the exact algebra and IEEE-754 floating-point error analysis (FP64 Higham bound, `nextafter(+inf)`, BF16 subnormal floor, variable cluster sizes, `log_temp`, `RMSNorm`, empty/singleton clusters, extreme logits). Check whether ANY valid input can violate the claimed logit-error bound or invalidate `certified_bound_ok`.
   - Check whether `token_prune_ratio >= 0.50` is computed accurately over ALL valid causal tokens (including live decode tokens, not just archived prefix tokens!) and whether the denominator or pruning gate has any discrepancy.
3. **CUDA-Graph Static Decode Fairness & Correctness (`StaticDecodeRunner`):**
   - Inspect CUDA-Graph capture, warmup, static KV/state buffer updates, step-index mutation, stream synchronization, validation coverage (e.g., how many decode steps are validated vs timed), and timing for BOTH `llama` and `fc_*` arms.
   - Check whether CUDA Graphs could silently reuse stale state, drift across decode steps beyond the validated prefix, fail on `sm_86` (8 GiB VRAM) with `torch.cuda.CUDAGraph()`, or unfairly measure one arm against another.
4. **Equal-Work / Equal-Time / Parameter / MAC Parity & Baseline Fairness:**
   - Verify that `llama` and `qwen4_mini` are strong, bug-free baselines (no unintended disadvantage in initialization, LR, RoPE, KV cache, MoE routing, or throughput timing).
   - Verify that `alg_macs` and `exec_macs` are counted consistently across all 5 arms.
   - Verify that the `equal_time` pre-step rollback is clean (no partial optimizer step, RNG drift, or stale gradients).
   - Verify that all 4 preregistered kill gates (`KG-V2-1..4`) fail closed on NaN, OOM, broken graph parity, `<50%` prune ratio, or dead tensors.
5. **Host Safety, Hygiene & Determinism (`run_stage2_gpu.sh`):**
   - Verify that `run_stage2_gpu.sh` enforces host resource guards, clean Python invocation (`-I -B`), `PYTHONDONTWRITEBYTECODE=1`, bounded VRAM (`<=6144 MiB`), zero bare `assert` statements in Python code, and zero post-teardown VRAM.

## Required Output Format
Begin your final response with a single clear line:
`VERDICT: PASS` (ONLY if there are ZERO blocking bugs) OR `VERDICT: FAIL` (if ANY blocking bug exists).

Then list:
1. **Blocking Bugs (`B1`, `B2`, ...):** Exact `file:line`, root cause, concrete counterexample or failure mode, and exact minimal fix. (Write `None` if `PASS`.)
2. **Non-Blocking Findings / Tightening Notes (`N1`, `N2`, ...):** Exact `file:line` and concise note.
3. **Summary Checklist:** 1-line PASS/FAIL for each of the 5 review dimensions above.
