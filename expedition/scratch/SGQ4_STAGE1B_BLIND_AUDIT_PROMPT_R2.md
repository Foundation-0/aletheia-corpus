# Blinded Pre-Spend Technical & Scientific Audit Request — Round 2 (`EXP-SGQ4-V1B` / `PREREG-AMEND-003`)

You are performing an independent, adversarial, read-only pre-spend audit of a COMPLETE, self-contained staged snapshot before any live cloud GPU expenditure is authorized.
Do NOT modify any files. Inspect the files directly in the current working directory.

## Scope (Complete Self-Contained Study Snapshot)
All study Python modules, preregistration JSONs, datasets (`data/`), sealed Stage-0/Stage-1 baseline artifacts (`artifacts/`), and verification suites (`test_sgq4_stage1b_sop25.py`, `test_sgq4_stage1.py`) are present in this directory.

## Specific Round-2 Verification Checklist (Fail-Closed Adversarial Review)
1. **Sealed Stage-1 Non-Destruction & Non-Default Variant Guard:**
   - Verify `--stage1-variant` has empty default in `main()` and FAILS CLOSED (`ERR_STAGE1_VARIANT_REQUIRED`) if omitted on `--stage stage1_sft --execute-live`.
   - Verify `execute_live_modal_stage` FAILS CLOSED (`ERR_STAGE1_SEALED_OVERWRITE`) if `stage1_a3` attempts live execution when `artifacts/stage1_lift_receipt.json` exists, AND `execute_stage1_remote_h200` FAILS CLOSED (`ERR_STAGE1_SEALED_OVERWRITE`) if `stage1_a3` attempts to overwrite an existing `/checkpoints/stage1_sft_lora/adapter_lora.safetensors`.
   - Verify `stage1b_sop25` enforces `hard_budget_usd <= 8.0` (`ERR_STAGE1B_BUDGET_CAP`) in both dry-run and live execution, binds `amendment_003_sha256` inside `verify_h4_clearance_receipt`, and writes exclusively to `/checkpoints/stage1b_sop25_lora/` and `stage1b_*` / `MODAL_SPEND_RECEIPT_STAGE1B.json`.
2. **Fail-Closed SOP-25 Config Enforcement (Zero Silent Fallback):**
   - Verify BOTH `execute_stage1_remote_h200` AND `_stage1_train_subprocess_worker` enforce via `require_ok`: `dual_gram_norm_mode == "dimensionless_rank_trace"`, `dual_gram_weight > 0`, `active_kl_mode == "forward_kl"`, `kl_beta > 0`, `adaptive_weight == 3`, `hard_zero_weight == 2`, `lora_dirname == "stage1b_sop25_lora"`, and unconditional `PREREG_AMENDMENT_003` SHA-256 verification inside the container.
3. **Dimensionless `G_dual` Through Shrinkage + Exact Saved-Adapter Telemetry:**
   - Verify `shrink_gram_support_preserving` + `normalize_dual_gram_scale_invariant` + `compute_dimensionless_dual_gram_module_penalty` preserve exact scale invariance (`G -> c*G`), output zero-padding invariance, and input zero-padding invariance THROUGH `ledoit_wolf_shrinkage = 0.15`!
   - Verify `_RouterAwareMoELoRAGate.forward` dispatches directly to `self.base(hidden_states)` when `lora_enabled=False` (bit-exact base router policy) and reads `norm_topk_prob` safely.
   - Verify `dual_gram_penalty_last` AND `kl_to_base_last` / `kl_forward_to_base_last` / `kl_reverse_to_base_last` are recomputed directly on the final saved adapter (both restore and non-restore paths), and `KG-1B-1` requires strictly positive `0.0 < kl_val <= 10.0`.
4. **Non-Contradictory Gate Separation (`KG-1B-1/2/3` vs Parent `KG-SGQ4-3`):**
   - Verify `PREREG_AMENDMENT_003_STAGE1B_SOP25.json` and `evaluate_stage1b_kill_gates` explicitly state `supersedes_parent_kg_sgq4_3_for_stage2_grpo: False` (parent `>= +10pp` over A0 & `>= +5pp` over A1 remains strictly enforced on `stage1b_lift_receipt.json` for any Stage-2 GRPO `$65` unlock), and `KG-1B-3` evaluates against dynamic paired `a0_base_pass8_pp` from `tb["a0_pass8_solved"]`.
5. **End-to-End Test Reproducibility & Zero-Leak / Budget Arithmetic:**
   - Verify `test_sgq4_stage1b_sop25.py` (including `_RouterAwareMoELoRAGate` bit-exact toggle, shrunk zero-pad invariance, `ERR_STAGE1_SEALED_OVERWRITE`, `ERR_STAGE1B_BUDGET_CAP`, and Stage-0/1 diversity reproduction) and `PREREG_AMENDMENT_003` SHA-256 chain.

## Required Output Format
Provide:
- Severity-graded findings list (`P0`, `P1`, `P2`, `P3`) with exact `file:line` citations.
- Exact summary counts: `P0: <n> | P1: <n> | P2: <n> | P3: <n>`.
- Final explicit verdict line: EITHER `VERDICT: CLEAR_FOR_LIVE_SPEND` (ONLY if `P0 == 0` AND `P1 == 0`) OR `VERDICT: HOLD`.
