# Brief: `sgq4-v2-base-rlvr-exec` — `EXP-SGQ4-V2` Zero-SFT Direct-from-Base Verifier-Guided `Dr. GRPO` + $1/\sqrt{c}$ AST-Dedup (`Qwen4-35B-A3B` H200)

## Role & Non-Negotiables
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`<=120L` slices, keep ctx `<350K`, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `WEIGHTS=0` in git).
- **STRICT `H4` (PERMANENT):** ZERO Claude (hosted/`claude -p`/aggregators) on any audit/code/run — use `hermes` (`deepseek-v4.1-flash-1017`), `devin` (`swe-2-1-fast`), or `vibe` (`mistral-large-4-0`) via `scripts/ext_worker_run.py --read-only`.
- **STRICT MODAL ISOLATION:** `--profile ahraz-arifuddin` ONLY (**NEVER `mlabs`**!). You hold the **EXCLUSIVE** Modal lock for this wave. Verify `modal --profile ahraz-arifuddin app list == []` immediately BEFORE and AFTER every Modal call!
- **STRICT BUDGET CAP:** **`<= $15.00` conservative** (`<= $12.50` target actual — fits well inside `$89+` remaining of our `$107` global `EXP-SGQ4` cap!).
- **STRICT LICENSE / ZERO-LEAK:** Train ONLY on permissive Apache-2.0 / MIT Pure-`Init` Lean `4.36.0` prompts (`0` Meta `HOLD_PRIVATE_TOS`, `0` `AGPL-3.0`, `0` `license:null` quarantined code, `0/0` overlap with held-out `test_pure_init` `n=200` and `val.jsonl`!).
- **LOW LOCAL RAM DISCIPLINE:** Do NOT launch heavy local `lean` builds during Phases 1–3 (`meta-p2b-final-exec` is finishing Wave-2 locally). Run final local re-verification in Phase 4 with `workers=1`, `<150 MiB` RSS, `start_new_session=True` + `os.killpg` on timeout via `host_resource_guard.py --exec --pool lean`!

## Scientific Mission (4-Arm Frontier Breakthrough)
Read `$HOME/Projects/expedition/studies/siligoedel-qwen4/PROPOSAL_V2_BASE_RLVR.md` (`26L`), `FINDINGS_STAGE1.md` (`23L`), and `FINDINGS_STAGE1B_SOP25.md` (`<=30L`) in `<=120L` slices.
Our sealed 3-arm ablation (`test_pure_init`, `n=200`, `T=0.7/p=0.8`) proved the **Single-GT SFT Entropy-Collapse Law**:
- `A0 Base`: `Pass@1 30.0%`, `Zero-Shot 32.0%`, `repair3 46.0%`, **`Pass@8 58.0%`**, `single-mode 15.63%`, `distinct 267`.
- `A2 Plain-SFT` (`G_dual=0`): `Pass@1 39.0%`, `Zero-Shot 38.0%`, `repair3 50.5%`, `Pass@8 55.0%`, `single-mode 50.51%`, `distinct 198`.
- `A3B SOP-25 SFT` (`G_dual=0.0209`, `FwdKL=0.393`): `Pass@1 39.0%`, `Zero-Shot 40.0%`, `repair3 47.0%`, `Pass@8 53.0%`, `single-mode 56.84%`, `distinct 184`.

Now test **`A4 Base-RLVR` (`EXP-SGQ4-V2`)**: **ZERO SFT warm-start**, initialized directly from `A0 Base` (`single-mode 15.63%`, `distinct 267`), using verifier-only `Dr. GRPO` where **ANY distinct valid `leanchecker --fresh RC=0` proof gets `+1`**!

### Phase 1 — Design, OOM-Proof Architecture & Local CPU Verification (`$0`)
1. **Prompt Frontier (`0/0` `test_pure_init` / `val` Leak, Permissive Apache-2.0/MIT Only):**
   - Build a clean RL prompt pool (`192–256` Pure-`Init` theorems) combining the `64` Stage-0 `train` prompts (which include the proven `28/64` `1..6/8` adaptive core) + clean permissive `train.jsonl` / `ground0` Pure-`Init` theorems (deduped by exact normalized statement & identifier hash against `test_pure_init` + `val.jsonl`; assert `0/0` leak!).
2. **OOM-Proof `1x H200` (`141 GiB`) Iterated On-Policy Batch-GRPO Architecture:**
   - **NEVER co-locate `vLLM` (`65 GiB`) and PyTorch training (`78 GiB`) in VRAM simultaneously!**
   - Run **`K = 4–6` clean on-policy macro-iterations** (each cleanly checkpointed to Modal Volume `sgq4-v1-checkpoints/v2_base_rlvr/iter_{k}/` with graceful deadline exit & pre-vLLM mount-safe `/checkpoints` check!):
     - **Step A (Rollout + Umbrella Verify via `vLLM` subprocess):** Load `Qwen/Qwen4-35B-A3B` BF16 (at `iter 0`: base `A0`; at `iter k >= 1`: `21s` delta-merged `8/33` shards from `v2_base_rlvr/iter_{k-1}/adapter_lora.safetensors` with `ple_shards_modified=0`, `KernelConfig(enable_flashinfer_autotune=False)`). Sample `G = 8` rollouts (`T = 0.7`, `top_p = 0.8` — or exact base exploration temp, documented in prereg!) per prompt across `64–96` prompts per macro-iteration (`~512–768` rollouts/iter; `iter 0` can seed from verified base rollouts + fresh pool!). Verify ALL rollouts via our proven **`7.03x` isolated-ns single-umbrella `leanchecker --fresh`** (`0` sorry, `0` tamper, `0` non-standard axioms). Cleanly exit the vLLM subprocess so GPU VRAM drops to `0 MiB`!
     - **Step B (Clipped `Dr. GRPO` + $1/\sqrt{c}$ AST-Dedup + LoRA-Toggle KL Update via PyTorch subprocess):** Load `Qwen/Qwen4-35B-A3B` BF16 (CPU-PLE-frozen, `ple_bit_exact_unchanged=true`, `grouped_mm`) + FP32 master LoRA (`r=16`, `290/290` modules, `0.5x` router damping, `.indexer.` excluded; initialized from `iter_{k-1}` or fresh zero-init `B` at `iter 0` so $\pi_{\theta_0} \equiv \pi_0$!).
       - Filter prompts to active non-degenerate groups (`0 < sum(r) < G`, i.e., genuine `1..7/8` learning signal; log exact active-group ratio!).
       - **Exact `Dr. GRPO` + AST-Dedup Objective:**
         - Binary verifier reward $r_{i,j} \in \{0, 1\}$.
         - Within each prompt group, normalize proof AST/tokens (`norm_ast(y_{i,j})`) and count multiplicity $c_{i,j} \ge 1$ among valid proofs in the group; weight positive valid rewards (or positive advantages) by $w_{i,j} = 1 / \sqrt{c_{i,j}}$ so **distinct valid proof modes earn full credit while repeated clones are softly damped** (keep exact advantage zero-mean per group or clipped `Dr. GRPO` $\hat{A}_{i,j} = r^{\mathrm{dedup}}_{i,j} - \bar{r}^{\mathrm{dedup}}_i$, verified with exact unit tests!).
         - Compute exact `old_logp` (`iter_{k-1}` / start-of-iter policy) and exact frozen-base `ref_logp` via `with model.disable_adapter(), torch.no_grad():` (**ZERO extra model copy in VRAM**, `< 82 GiB` peak!).
         - PPO-clip (`eps = 0.2`) + light token-level KL anchor ($\beta_{\mathrm{KL}} = 0.02$) + optional small entropy bonus check (strictly preregistered!), gradient clipping, save `adapter_lora.safetensors` + metrics JSON to Modal volume, and exit cleanly (`0 MiB` VRAM)!
     - **Step C (Held-Out `test_pure_init` `n=200` Final Eval via `vLLM` subprocess):** Delta-merge final `v2_base_rlvr` LoRA adapter (`21s`), evaluate on the **EXACT same `test_pure_init` (`n=200/200`, `T=0.7, p=0.8`)** across `Pass@1`, `Zero-Shot`, `A4_repair3`, `A4 Pass@8`, `Union`, single-mode %, distinct accepted proofs, `1/8` base-tail survival, and `0` axiom violations!
3. **Preregistration (`PREREG_SGQ4_V2_BASE_RLVR.json` + SHA-256 in `AUDIT_LOG.md` BEFORE any spend):**
   - Lock exact kill gates from `PROPOSAL_V2_BASE_RLVR.md` (`KG-V2-1` Anti-Collapse: `single-mode <= 30.0%` & `distinct >= 240` & `0` acc axiom/tamper viols; `KG-V2-2` Single-Shot: `Pass@1 >= 39.0%` & `Zero-Shot >= 38.0%`; `KG-V2-3` Primary Frontier Lift: **`Pass@8 >= 64.0%` (`>= +6.0 pp` vs `A0 58.0%`)** & `Union >= 65.5%` & `1/8` tail survival `>= 14/20`).
   - Lock real separated sustained NVML telemetry (`telemetry_complete=True`, `100%` valid samples across rollout, train, and eval!).
4. **Local `$0` Unit Tests (`3x -I` Parity, `0` Bare `assert`s, `PYCACHE=0`):**
   - Test `norm_ast` & $1/\sqrt{c}$ group advantage invariance / exact-$\mathbb{Q}$ arithmetic, PPO-clip + LoRA-toggle KL gradient finiteness on synthetic tensors, `0/0` train/test/val leak, mount-safe `/checkpoints` leaf check, and subprocess memory teardown logic.

### Phase 2 — Mandatory Pre-Spend Blinded H4 External RO Audit (`$0`, `0-Claude`)
- Stage clean snapshot in `$HOME/.cache/aletheia-snaps/sgq4_v2_rlvr_audit/` (`0` model/vendor/tier/CLI names in prompt).
- Run `scripts/ext_worker_run.py --read-only` on a non-Claude peer (`hermes` `deepseek-v4.1-flash-1017` or `devin` `swe-2-1-fast` or `vibe` `mistral-large-4-0`).
- Delete snapshot + `rmdir` (`SNAP_GONE=1`). Fix any `H/M` findings and re-audit until **`CLEAR_FOR_LIVE_SPEND (0|0)`**; log verdict + SHA-256 in `verification/AUDIT_LOG.md`.

### Phase 3 — Pre-Cleared `[GO-MODAL]` Live H200 Execution (`<= $15.00` Cons Cap)
- Once `CLEAR_FOR_LIVE_SPEND (0|0)` + `PREREG_SGQ4_V2_BASE_RLVR.json` SHA-256 + `modal --profile ahraz-arifuddin app list == []` hold, you are **PRE-CLEARED `[GO-MODAL]`** (post `[DECISION]` only on a genuine blocker or budget surprise).
- Hard-cap runtime/spend strictly `<= $15.00` conservative (`<= $12.50` target actual, graceful deadline commit so no work is ever lost!).
- Save adapter ONLY to Modal Volume `sgq4-v1-checkpoints/v2_base_rlvr/` (`WEIGHTS=0` in git; NEVER overwrite `stage1_sft_lora` or `stage1b_sop25_lora`!).
- Confirm `modal --profile ahraz-arifuddin app list == []` (`ACTIVE_APPS=0`, `containers=[]`) immediately post-exit and record exact settled Modal billing cost!

### Phase 4 — Independent Local Re-Verification & Honest Law-4 Ship
- Re-verify 100% of unique accepted `test_pure_init` proofs locally (`workers=1`, `<150 MiB` RSS, `start_new_session=True` + `os.killpg` on timeout, `ORPHAN=0`) via `host_resource_guard.py --exec --pool lean` (`leanchecker --fresh RC=0`, `0` axiom violations).
- Write `studies/siligoedel-qwen4/FINDINGS_V2_BASE_RLVR.md` (`<=30L`, full 4-arm table: `A0 Base` vs `A2 Plain-SFT` vs `A3B SOP-25 SFT` vs `A4 Zero-SFT Base-RLVR` with exact McNemar p-values, 2,000-rep bootstrap CIs, solve histogram, single-mode %, distinct proofs, `1/8` tail survival, separated NVML `J/tok`, exact settled Modal spend) + receipt `scratch/SGQ4_V2_BASE_RLVR_RECEIPT.md`.
- Update `SHA256SUMS`, `cartography/COMPUTE_CREDITS.md`, `verification/AUDIT_LOG.md`, and `cartography/EXPERIMENTATION_QUEUE.md`.
- Post compact `[done]` (`<=8L / <=1,500 B`) + `swarm_wait` in final turn!
