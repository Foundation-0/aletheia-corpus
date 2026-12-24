# Task: Wire Full GPU Transfer Execution Path into `whitebox_specializer_transfer.py`

**STRICT `H4` COMPLIANCE:** Zero Claude. **Do NOT allocate GPU in this wiring step** (`CUDA_VISIBLE_DEVICES=""` — test everything on CPU via `--self-test`, `--dry-run-plan`, and a new `--smoke-e2e` tiny synthetic CPU end-to-end run!).

## Context
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/whitebox_specializer_transfer.py` (982 lines) already implements and 3×-R4 verifies `LinearLoRA`, exact `0.000%` parameter-matched rank allocation, GSM8K group-disjoint splits, and statistical tests — ONLY lines 976–978 currently exit instead of executing the real GPU transfer run.

## Required Implementation (`run_transfer(...)` invoked when neither `--self-test` nor `--dry-run-plan` is passed)
1. **CLI additions:**
   - `--model-path` (default `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987`)
   - `--device` (default `auto` -> `cuda:0` if available else `cpu`)
   - `--max-new-tokens` (default `160`)
   - `--eval-batch-size` (default `16`)
   - `--smoke-e2e` (runs the EXACT `run_transfer` codepath end-to-end on CPU using a tiny 6-layer HuggingFace `Qwen2Config`/`Qwen2ForCausalLM` synthetic model + synthetic 20-item train/val/test GSM8K-formatted dataset, 2 seeds, 4 steps, proving zero runtime bugs across tokenization, LoRA wrap/unwrap, `enable_input_require_grads()`, `gradient_checkpointing`, masked answer-token NLL, batched left-padded greedy generation, paired stats, and JSON/MD output!).
2. **Exact Execution Protocol inside `run_transfer(...)`:**
   - **Zero bare `assert`s** everywhere!
   - If using CUDA: call `torch.cuda.set_device(0)` BEFORE `torch.cuda.reset_peak_memory_stats()`.
   - Load tokenizer (`local_files_only=True`) and base `AutoModelForCausalLM.from_pretrained(..., torch_dtype=torch.bfloat16 if cuda else torch.float32, local_files_only=True)`. Freeze all base parameters (`requires_grad_(False)`).
   - Compute a quick base-weight integrity checksum (e.g., SHA-256 of first & last layer `q_proj.weight` + `lm_head.weight` bytes) to verify base weights are 100% untouched before EVERY arm/seed!
   - **Prompt format (GSM8K):**
     * Prompt: `"Question: " + q + "\nLet's solve this step by step.\nAnswer:"`
     * Target completion: `" " + a + tokenizer.eos_token`
     * During SFT training AND held-out answer-token NLL evaluation: mask ALL prompt tokens with `-100` so loss/NLL is computed STRICTLY on the answer tokens! Verify every retained example has `>= 1` unmasked answer token.
   - **Arm 0 (`ZeroShot_Base`):** Evaluate once on `I_val` and `I_test` for:
     * `val_answer_nll`, `val_ppl`, `test_answer_nll`, `test_ppl`, plus `test_per_example_nll` list!
     * `test_exact_match_strict` (`#### <num>`) and `test_exact_match_numeric` (fallback last number), plus `test_per_example_correct` (0/1 list) using batched greedy decoding (`do_sample=False`, `padding_side="left"`, `use_cache=True`, `pad_token_id=eos_token_id`, `max_new_tokens=args.max_new_tokens`).
   - **Arms 1–3 × Seeds (`Uniform_MS_LoRA`, `Inkling_Blueprint_WhiteBox`, `Inverted_Prior_Null`):**
     * For each seed in `args.seeds` and each arm:
       1. Seed Python, NumPy, and PyTorch (`torch.manual_seed`, `torch.cuda.manual_seed_all`).
       2. Verify base-weight integrity checksum unchanged.
       3. Wrap base attention projections `{q_proj, k_proj, v_proj, o_proj}` with `LinearLoRA` using that arm's exact parameter-matched rank map (`FP32` LoRA `A`/`B` over frozen `BF16` base weight; cast input/output cleanly in `LinearLoRA.forward` so BF16 base + FP32 LoRA never triggers dtype mismatch!). Verify actual `sum(p.numel() for p in model.parameters() if p.requires_grad)` matches the planned budget to `0` params!
       4. If `args.grad_ckpt`: call `model.config.use_cache = False`, `model.gradient_checkpointing_enable()`, and **`model.enable_input_require_grads()`** so gradients flow cleanly through frozen-base checkpointed layers!
       5. Train for `args.steps` optimizer steps (`AdamW`, `lr=args.lr`, `weight_decay=0.01`, cosine LR schedule with 10% linear warmup, `grad_clip=1.0`, gradient accumulation `args.grad_accum`, deterministic batch shuffling per seed). Track `train_loss_start`, `train_loss_end`, `val_answer_nll`.
       6. Disable grad checkpointing (`model.gradient_checkpointing_disable()`, `model.config.use_cache = True`, `model.eval()`) and evaluate on `I_val` and `I_test` (exact per-example NLL + exact batched greedy accuracy!).
       7. **Cleanly unwrap** all `LinearLoRA` modules back to their original frozen `nn.Linear` base modules, delete optimizer & LoRA adapters, `gc.collect()`, `torch.cuda.empty_cache()`.
   - **Unfloored Honesty & Paired Statistics:**
     * Compute per-arm mean & std across seeds for `test_answer_nll`, `test_ppl`, `val_answer_nll`, `test_exact_match_strict`, `test_exact_match_numeric`.
     * Report BOTH **UNFLOORED** deltas (`delta_em = M_arm - M_base`, `delta_nll_gain = nll_base - nll_arm`) AND Model Specializer's floored `max(0, delta)`.
     * Run exact paired Wilcoxon signed-rank + 10,000-resample paired bootstrap CI (seed=42) on per-example NLL differences (pooled/seed-averaged per example across `I_test`) and exact McNemar test on per-example exact-match correctness for:
       1. `Inkling_Blueprint_WhiteBox` vs `Uniform_MS_LoRA`
       2. `Inkling_Blueprint_WhiteBox` vs `Inverted_Prior_Null`
       3. `Uniform_MS_LoRA` vs `Inverted_Prior_Null`
     * Emit honest Law-4 verdict (`PASS_TRANSFER` / `PARTIAL_TRANSFER` / `NULL_NO_DIFFERENCE` / `FALSIFIED_REVERSED`) based strictly on paired significance & direction!
   - **Strict Flush-Before-Teardown & CUDA Memory Verification:**
     * Record `peak_vram_mib = torch.cuda.max_memory_allocated() / (1024**2)` (0.0 on CPU).
     * Delete model + `gc.collect()` + `torch.cuda.empty_cache()`.
     * Record `post_teardown_allocated_bytes = torch.cuda.memory_allocated()` (verify `== 0` on CUDA!).
     * Write `<out_dir>/TRANSFER_VERDICT.json` (canonical sorted JSON with blueprint SHA-256, script SHA-256, split hashes, exact param counts, all seed/arm metrics, paired tests, unfloored + floored deltas, peak VRAM, teardown bytes) AND `<out_dir>/FINDINGS_DIR2_TRANSFER.md` (`<=35L`).

## Verification Required Before Finishing
1. Verify **0 bare `assert`s** via AST check.
2. Run `--self-test` under **3× R4 flags** (`-I -B`, `-I -O -B`, `-I -B -W error`) via `CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` and verify **byte-identical SHA-256**.
3. Run `--smoke-e2e --out-dir [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/smoke_e2e_check` (CPU-only, `<30s`) and verify `TRANSFER_VERDICT.json` and `FINDINGS_DIR2_TRANSFER.md` emit cleanly with `0` errors, `0` base-weight drift, and exact parameter parity!
4. Run `--dry-run-plan` on real `Qwen2.5-0.5B` + GSM8K to verify nothing broke (`0.000%` param parity).
5. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/TRANSFER_HARNESS_RECEIPT.md` (`<=30L`) with the new script SHA-256, 3× R4 SHA-256, `--smoke-e2e` PASS receipt, and exact ready-to-run GPU command!
