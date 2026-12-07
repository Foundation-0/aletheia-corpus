# Blinded Pre-Spend Technical & Scientific Audit Request (`EXP-SGQ4-V2` — Zero-SFT Base-RLVR Dr. GRPO)

You are performing an independent, adversarial, read-only pre-spend technical and scientific audit on a self-contained study snapshot in the current working directory.
Do NOT modify any files. Inspect the files directly in the current working directory.

## Files To Audit
- `PREREG_SGQ4_V2_BASE_RLVR.json` (preregistered hypothesis, formulas, prompt pool, hyperparameters, kill gates `KG-V2-1/2/3`, budget cap, separated NVML)
- `sgq4_v2_base_rlvr.py` (Lean 4 `norm_ast_lean_proof`, exact $1/\sqrt{c}$ AST-dedup `Dr. GRPO` group advantages, zero-leak permissive 256-prompt RL pool + online curriculum, checkpointed FP32 PPO-clip + Schulman $k_3$ KL loss, LoRA-toggle base recovery, multi-iter NVML aggregation, 4-arm paired stats + `1/8` tail survival + `KG-V2-1/2/3`)
- `modal_sgq4_v2_base_rlvr.py` (OOM-proof zero-colocation `spawn` subprocess orchestrator on 1x H200: Step A vLLM Rollout + persistent `.olean` umbrella `leanchecker --fresh` verify -> Step B PyTorch BF16 CPU-PLE Dr. GRPO -> Step C 8-shard delta-merge + held-out `test_pure_init` `n=200` eval; budget guard, H4 clearance binding, volume isolation)
- `test_sgq4_v2_base_rlvr.py` & `artifacts/v2_test_report.json` & `artifacts/v2_dry_run_plan.json`
- `reverify_v2_local.py` (Phase-4 independent 1-worker local `leanchecker --fresh` re-verification)
- Reference parent modules: `sgq4_common.py`, `sgq4_lean_verifier.py`, `sgq4_stage1.py`, `modal_sgq4_stage01.py`, `PROPOSAL_V2_BASE_RLVR.md`

## Specific Adversarial Checks (Fail-Closed)
1. **Mathematical & RLVR Correctness (`Dr. GRPO` + $1/\sqrt{c}$ AST-Dedup + LoRA-Toggle $k_3$ KL):**
   - Check `norm_ast_lean_proof`: does it cleanly collapse indentation/comment/nested-comment/header-echo clones without collapsing genuinely distinct proof tactics or corrupting string literals / `<;>`?
   - Check `compute_dedup_dr_grpo_group_advantages`: exact zero-mean per group, degenerate `0/8` & `8/8` skipping, strict valid-over-invalid dominance, strict diversity preference, zero std-division difficulty bias?
   - Check `compute_chunked_dr_grpo_loss` & `run_v2_dr_grpo_macro_iter_torch`: exact shift alignment (`logits[:, :-1, :][active_mask]` vs `old_logp`, `ref_logp`, `token_advantages`), Dr. GRPO constant `length_norm_constant` (no per-sequence `1/|y|` length bias), PPO-clip sign & gradient flow, unbiased Schulman $k_3$ KL sign ($\exp(\log \pi_0 - \log \pi_\theta) - (\log \pi_0 - \log \pi_\theta) - 1 \ge 0$), zero-init `lora_b == 0` exact $\pi_{\theta_0} \equiv \pi_0$ at `iter 0`, exact reload of `adapter_lora.safetensors` at `iter k >= 1`, and CPU-PLE bit-exact unchanged check?
2. **OOM-Proof Zero-Colocation & Subprocess Teardown (`1x H200`, `141 GiB` VRAM):**
   - Verify `vLLM` and PyTorch NEVER co-locate in GPU VRAM simultaneously (parent never initializes CUDA; every GPU phase runs in a fresh `spawn` subprocess; `wait_for_gpu_vram_teardown` checks VRAM <= `2.0 GiB` between phases; `Commit` happens in parent process after `proc.join()`).
   - Check for any crash, IPC bug, resume bug, tokenization mismatch, or volume/cache path hazard across all 6 macro-iterations and Step C held-out eval.
3. **Zero-Leak, License, Isolation & Governance Guards:**
   - Verify 256-prompt RL pool enforces `0/0` overlap with `test_pure_init` and `val.jsonl` across all 5 dedup keys, permissive `Apache-2.0`/`MIT` only, and `static_audit_context_prefix`.
   - Verify hard all-in settled budget cap `<= $15.00` (`timeout_seconds=7680 * $6.90/hr = $14.72 <= $15.00`), profile isolation (`ahraz-arifuddin` ONLY), isolated `/checkpoints/v2_base_rlvr/` (refuses touching `stage1_sft_lora`/`stage1b_sop25_lora`), cryptographic H4 clearance binding, and separated NVML aggregation (`rollout`, `train`, `eval`).
   - Verify `KG-V2-1/2/3` kill gates match `PREREG_SGQ4_V2_BASE_RLVR.json` & `PROPOSAL_V2_BASE_RLVR.md` and fail closed on incomplete protocol or accepted axiom/tamper violations.

## Required Output Format
Provide:
- Severity-graded findings list (`P0` critical/spend-blocking, `P1` high/bug-or-bias, `P2` medium/hardening, `P3` minor/note) with exact `file:line` citations.
- Exact summary counts line: `P0: <n> | P1: <n> | P2: <n> | P3: <n>`.
- Final explicit verdict line: EITHER `VERDICT: CLEAR_FOR_LIVE_SPEND` (ONLY if `P0 == 0` AND `P1 == 0`) OR `VERDICT: HOLD`.
