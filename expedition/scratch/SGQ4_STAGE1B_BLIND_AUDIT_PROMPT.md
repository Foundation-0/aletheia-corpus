# Blinded Pre-Spend Technical & Scientific Audit Request (`EXP-SGQ4-V1B` / `PREREG-AMEND-003`)

You are performing an independent, adversarial, read-only pre-spend audit of a staged snapshot before any live cloud GPU expenditure is authorized.
Do NOT modify any files. Inspect the files directly in the current working directory.

## Scope of Audit (Files in Snapshot)
1. `PREREG_AMENDMENT_003_STAGE1B_SOP25.json` (and parent bindings `prereg_sgq4_v1.json`, `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json`, `PREREG_AMENDMENT_002_STAGE1.json`)
2. `modal_sgq4_stage01.py` (focus on `normalize_dual_gram_scale_invariant`, `compute_dimensionless_dual_gram_module_penalty`, `compute_chunked_ce_and_kl`, `run_stage1_rejection_sft_torch`, `_disable_lora_adapters`, `build_modal_h200_app_spec`, `execute_live_modal_stage`, `run_dry_run_plan`, `main`)
3. `sgq4_stage1.py` (focus on `compute_pass8_diversity_metrics`, `evaluate_stage1b_kill_gates`, `_stage1_train_subprocess_worker`, `execute_stage1_remote_h200`, `execute_stage1_eval_with_checkpoints`)
4. `test_sgq4_stage1b_sop25.py` and `artifacts/stage1b_test_report.json` and `artifacts/stage1b_dry_run_plan.json`

## Required Checks (Fail-Closed Adversarial Review)
Check for any **P0 (critical / silent corruption / budget / leak / crash)** or **P1 (major scientific / mathematical / implementation defect)** issues across:
1. **Dimensionless `G_dual` Mathematical Correctness & Scale/Padding Invariance:**
   - Verify `normalize_dual_gram_scale_invariant` and `compute_dimensionless_dual_gram_module_penalty` correctly eliminate the prior `1/(d_out*d_in)` vanishing bug, preserve the exact low-rank trace identity `(s^2/r) * tr((B^T B)(A G_tilde A^T))`, remain invariant to positive rescaling `G -> c*G` and embedding padding, avoid NaN/division-by-zero, and log the exact final saved adapter penalty even when `best_val` restores an earlier checkpoint.
2. **Zero-Extra-VRAM LoRA-Toggle Forward KL Anchor:**
   - Verify `_disable_lora_adapters()` cleanly toggles BOTH `_RouterAwareMoELoRALinear` and `_RouterAwareMoELoRAGate` AND restores `model.training` state in `finally:`, runs under `torch.no_grad()` + `model.eval()` (avoiding gradient-checkpointing/CPU-PLE interference), slices ONLY completion tokens (`shift_labels != -100`), computes exact FP32 Forward KL `D_KL(pi_0 || pi_theta)` + Reverse KL monitoring via checkpointed 128-token chunks (`< 1 GiB` peak extra VRAM on 248,320 vocab), and preserves exact analytical gradients without clamping inside the autograd graph.
3. **De-Collapsed Corpus Weighting & Zero-Leak / License Compliance:**
   - Verify `adaptive_1_to_6_of_8_on_policy_weight=3`, `hard_0_of_8_ground_truth_weight=2`, `clean_train_ground_truth_weight=1`, `trivial_7_to_8_of_8_weight=0`, zero overlap with `test_pure_init.jsonl` or `val.jsonl`, Apache-2.0/MIT only, zero Meta/private/AGPL taint.
4. **Modal Isolation, Hard `$8.00` Budget Cap, and Artifact Non-Destruction:**
   - Verify profile strictly pinned to `ahraz-arifuddin` (never `mlabs`), `hard_budget_usd <= 8.0` fail-closed (`ERR_STAGE1B_BUDGET_CAP`), container mounts `PREREG_AMENDMENT_003_STAGE1B_SOP25.json` and verifies SHA-256, remote Volume writes exclusively to `/checkpoints/stage1b_sop25_lora/` and `stage1b_*` files WITHOUT overwriting `/checkpoints/stage1_sft_lora/` or `stage1_*`, local writes go exclusively to `stage1b_*` and `MODAL_SPEND_RECEIPT_STAGE1B.json`, and `finally:` cleanly polls teardown to `active_apps=0`.
5. **Apples-to-Apples Eval & Kill-Gate Honesty:**
   - Verify eval uses identical `T=0.7, top_p=0.8, top_k=20, max_tokens=512, seed=20261206`, `n=200/200` `test_pure_init`, `leanchecker --fresh`, and honest `KG-1B-1`/`KG-1B-2`/`KG-1B-3` evaluation.

## Required Output Format
Provide:
- Severity-graded findings list (`P0`, `P1`, `P2`, `P3`) with exact `file:line` citations.
- Exact summary counts: `P0: <n> | P1: <n> | P2: <n> | P3: <n>`.
- Final explicit verdict line: EITHER `VERDICT: CLEAR_FOR_LIVE_SPEND` (ONLY if `P0 == 0` AND `P1 == 0`) OR `VERDICT: HOLD`.
