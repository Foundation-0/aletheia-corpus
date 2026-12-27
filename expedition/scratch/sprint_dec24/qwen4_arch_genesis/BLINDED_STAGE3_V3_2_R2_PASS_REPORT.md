All files read in full. Findings per criterion:

**1. Causal integrity & zero leakage — PASS.** Llama uses `is_causal=True` for full-sequence SDPA and an explicit `tril(S-T)` mask for incremental decode (`baselines_v3.py` LlamaBlock.forward); static decoder masks via `arange_s <= pos_buf`. Qwen QSA selection is strictly `t_pos <= q_pos`. FC hybrid attention builds an additive mask with `causal = rel_i >= 0` and `-inf` for future keys (`architecture_v3_2.py` `_build_alibi_additive_mask_tile`), chunked 4K path slices keys to `:q1+1`. Conv/HD recurrences pad left-only with strict triangular masks. Deterministic FP64 and BF16 (L=520, cuts 256/257/512/513/514) leak oracles exist in `architecture_v3_2.py` and are enforced as exact 0.0 by KG-V3.2-4 (`kg_validator_v3_2.py`). Masked BF16 training SDPA is attested (`last_train_backend == "efficient_bf16_alibi"` enforced in trainer) and Llama decode uses FP32 MATH SDPA.

**2. Parameter parity & arm fairness — PASS.** Ledger counts 962944/962944/963044/962916; max/min ≈ 1.000133, within both the 0.05% launch check (`PARAM_PARITY_MAX_REL = 0.0005` in `train_and_falsify_stage3_v3_2.py`) and validator `<= 1.005`. The 32-dim head (`hd_head_dim == 32`) is checked explicitly; all arms share AdamW betas (0.9,0.95), decay 0.1-on-matrices/0-on-1D, clip 1.0, and the same LR schedule.

**3. Objective, curriculum & entropy fairness — PASS.** `sqrt_token_ce_loss` applied uniformly; validator requires `loss_mode == "sqrt_token_ce"`. Curriculum is absolute-indexed and copy-count formula-checked. Entropy coef is wall-clock gated (`wall_fraction` → `set_ent_reg_progress`), must start after equal-work (`require(not coef or eq_work_state is not None...)`), validator enforces `entropy_first_s ∈ [98,140]`, peak ∈ [0.0049,0.005], and induction-head exclusion (`entropy_head_exempt == 2`; entropy computed on heads [:2]+[3:] only).

**4. Pruning exactness & validator tightness — PASS.** `prune_gate_threshold = 0.96` exact, `speed_multiplier_min = 2.00`, `local_cert_violations == 0`, per-head bijective cluster proofs, e2e argmax ≥ 0.99, logit err ≤ 0.50, WD-CSD invariance err ≤ 1e-11. No vacuous gates found.

**5. Hygiene & GPU safety — PASS.** No bare `assert` in any runtime/test script (all use `require()`); `verify_cpu.sh` runs `-I -B`, `-I -O -B`, `-I -B -W error`; `run_stage3_v3_2_gpu.sh` exports `TRITON_DEFAULT_FP_FUSION=1`/`FLA_TILELANG=0`, invokes `host_resource_guard.py` cleanly, bounds VRAM (`set_per_process_memory_fraction`, 5632/6144 MiB ceilings), and has trap-based teardown with post-exit VRAM < 50 MiB check.

SHA256SUMS_DIGEST: a80b49510e0bc0d8d3defac9e49e6ae399a2b18f069b50867543857035c5a1ca

VERDICT: PASS