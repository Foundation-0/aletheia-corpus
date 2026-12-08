# Brief: `sgq4-v2b2-scaled-rlvr-exec` — `EXP-SGQ4-V2B-2` Scaled Tamper-Shaped `Dr. GRPO + 1/√c` From Clean `B4` Orthogonal Braid (`601` MIT Prompts, `Qwen4-35B-A3B` H200)

## Role & Non-Negotiables
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`<=120L` slices, keep ctx `<350K`, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `WEIGHTS=0` in git).
- **STRICT `H4` (PERMANENT):** ZERO Claude (hosted/`claude -p`/aggregators) on any audit/code/run — use `hermes` (`deepseek-v4.1-flash-1017`), `devin` (`swe-2-1-fast`), or `vibe` (`mistral-large-4-0`) via `scripts/ext_worker_run.py --read-only`.
- **STRICT MODAL ISOLATION:** `--profile ahraz-arifuddin` ONLY (**NEVER `mlabs`**!). You hold the **EXCLUSIVE** Modal lock for this wave. Verify `modal --profile ahraz-arifuddin app list == []` immediately BEFORE and AFTER every Modal call!
- **STRICT BUDGET CAP:** **`<= $12.00` conservative** (`~$8.50–$11.00` target actual — fits well inside `$71.70` remaining of our `$107` global `EXP-SGQ4` cap!).
- **STRICT LICENSE / ZERO-LEAK:** Train ONLY on permissive Apache-2.0 / MIT Pure-`Init` Lean `4.36.0` prompts (`0` Meta `HOLD_PRIVATE_TOS`, `0` `AGPL-3.0`, `0` `license:null` quarantined code, `0/0` overlap with held-out `test_pure_init` `n=200` and `val.jsonl`!).
- **NEVER OVERWRITE PRIOR ADAPTERS:** Read `/checkpoints/{stage1_sft_lora,v2_base_rlvr/final_adapter}` read-only; persist new checkpoints/adapters ONLY under `/checkpoints/v2b2_scaled_rlvr/`!

## Scientific Launchpad (`V2B-1` `B4` Breakthrough)
Read `$HOME/Projects/expedition/studies/siligoedel-qwen4/{PROPOSAL_V2B_BRAID_AND_SCALE.md,FINDINGS_V2B1_BRAID.md}` (`<=120L` slices).
`V2B-1` (`#7247`, `$4.12`, `0` training, `620/620` local `leanchecker --fresh RC=0`) proved:
- $\cos\theta(\Delta W_{A2}, \Delta W_{A4}) = -0.00085262$ (`99.9996%` naturally orthogonal, `rms_ratio = 10.361×`).
- **`B4 (0.20, 2.0)` Orthogonal Braid** ALREADY achieves **`Pass@8 = 61.0%`** (all-time high, `+8pp` vs `A3B` `p=0.009`, `+6pp` vs `A2` `p=0.043`, `+3pp` vs `A0`), **`Pass@1 = 38.0%`** (`+7pp` vs `A4` `p=0.016`), **`single-mode = 16.35%`**, **`distinct = 302`** (all-time high), **`tampered = 3/1,600` (`-99.15%`)**, and `B3` hit **`repair3 = 53.5%` / `Union = 63.5%`**, triggering **`GO: INIT_FROM_CLEAN_FORMAT_BRAID:B4`**!

## Phase 1 — Exact `B4`-Init Architecture, `601`-Prompt Pool & Local `$0` Verification
1. **Clean `601`-Theorem Permissive MIT/Apache Pure-`Init` Prompt Pool (`0/0` Leak):**
   - Combine the `256` `V2` RLVR prompts with all **`345` newly verified non-vacuous MIT Eriksson theorems** (`$HOME/Projects/expedition/studies/eriksson-nonvacuous-filter/artifacts/eriksson_mit_nonvacuous_pure_init.jsonl`, `sha256: ccd7f1aa...`, `Foundation-0/aletheia#153`) — check exact format compatibility (header/context_prefix + theorem statement + Pure-`Init` `leanchecker --fresh` compilation!) and assert **`0/0` overlap** against held-out `test_pure_init` (`n=200`) and `val.jsonl` by BOTH normalized statement AND identifier hash! Log exact usable prompt count (if any Eriksson subset needs prefix extraction, verify cleanly at `$0` locally first; `0` Meta/AGPL/null!).
2. **Exact `B4`-Merged Launchpad + Zero-Rank-Loss LoRA (`0` Extra VRAM, `0` OOMs):**
   - Reuse our rock-solid `V2` OOM-proof Iterated On-Policy Batch-GRPO subprocess architecture (`68.6 GiB` peak, `0` OOMs, `9/9` teardowns to `0.59 GiB`, `7.03x` umbrella `leanchecker`, `KernelConfig(enable_flashinfer_autotune=False)`, mount-safe `/checkpoints` leaf check BEFORE model load!).
   - **Clean `B4` Base Initialization:** Delta-merge exact `B4` (`\theta_0 + 0.20\Delta W_{A2} + 2.0\Delta W_{A4}^\perp`, `ple_shards_modified=0`, bit-exact PLE intact!) into the local working model directory (`21s`, exact `V2B-1` `B4` math verified to `1.42e-17`!), then attach a fresh zero-init `r=16` FP32 master LoRA (`\Delta W_{V2B2}`, `290/290` modules, `0.5x` router damping, `.indexer.` excluded) ON TOP of `B4`!
     - At `iter 0`: `kl_to_B4 == 0.00000` (exact `B4` weights!).
     - During training: `with model.disable_adapter(), torch.no_grad():` computes exact token-level KL against the clean **`B4` anchor** (`\beta_{\mathrm{KL}} = 0.02`, **ZERO extra VRAM**!).
     - Between macro-iterations: delta-merge `\Delta W_{V2B2}` onto the `B4`-merged `8/33` shards (`21s`), reload `vLLM` cleanly, and checkpoint `/checkpoints/v2b2_scaled_rlvr/iter_{k}/` after EVERY macro-iteration!
3. **3 Targeted Upgrades Over `V2` (Preregistered in `PREREG_SGQ4_V2B2_SCALED_RLVR.json` + SHA-256 in `AUDIT_LOG.md` BEFORE Spend):**
   - **Upgrade 1 (`5x` LR + Full `6/6` Macro-Iters Completion Guarantee):** Set cosine schedule `lr = 7.5e-5 -> 2.5e-5` (closing `V2`'s `10x` RMS under-stepping gap while monitoring `kl_to_B4 <= 0.15` & `clip_frac <= 0.05`) and size prompts/iter (`64` prompts × `G=8` = `512` rollouts/iter × `6` iters = `3,072` rollouts, or `80` prompts/iter if wall-time analysis proves **`6/6` macro-iters + final `200`-theorem `Pass@8` + `repair3` eval complete cleanly inside `~4,800s` / `<= $11.50` settled** so `protocol_complete=True` is GUARANTEED, NOT a `4/6` wall-stop!).
   - **Upgrade 2 (Explicit Tamper/Sorry/Axiom Negative Reward Shaping + `1/√c` AST-Dedup):**
     - $r(x, y) = +1 / \sqrt{c(\mathrm{norm\_ast}(y))}$ for `leanchecker --fresh RC=0` valid proofs (preserving multi-mode diversity!),
     - $r(x, y) = 0.0$ for honest failed proof attempts,
     - $r(x, y) = -0.5$ for `ERR_STATEMENT_TAMPERED`, `ERR_BANNED_SORRY`, or `ERR_DISALLOWED_AXIOM`!
     - Use unnormalized `Dr. GRPO` group advantage $\hat{A}_{i,j} = r_{i,j} - \bar{r}_i$ on non-degenerate groups (`std(r_i) > 0`, including groups where some rollouts tamper and others fail honestly — actively driving tampering to `0`!).
   - **Upgrade 3 (Expanded `601`-Prompt Pool + Adaptive Priority):** Sample across the clean `601`-prompt permissive pool, prioritizing verified `1..6/8` frontier theorems while refreshing with fresh MIT Eriksson theorems each macro-iteration!
4. **Pre-Committed Kill Gates (`KG-V2B2`, Evaluated on Held-Out `test_pure_init`, `n=200`, `T=0.7/p=0.8`):**
   - `KG-V2B2-1` (Completion & Safety): `protocol_complete=True` (`6/6` iters), `tampered <= 20/1,600`, `0` accepted axiom violations, `0` OOMs.
   - `KG-V2B2-2` (Diversity & Single-Shot): `single-mode <= 30.0%`, `distinct >= 260` (vs `A0 267`, `B4 302`), **`Pass@1 >= 41.0%`** (`+11pp` vs `A0`, `p < 0.005`), `Zero-Shot >= 39.0%`.
   - `KG-V2B2-3` (Primary Frontier Unlock): **`Pass@8 >= 64.0%`** (`>= +6.0 pp` vs `A0 58.0%`, McNemar `p < 0.05`, beating `B4 61.0%` by `>= +3.0 pp`), **`Union(P@8 ∪ repair3) >= 65.5%`**, **`repair3 >= 53.5%`**.
5. **Local `$0` Tests (`3x -I` Parity, `0` Bare `assert`s, `PYCACHE=0`):**
   - Test `-0.5 / 0 / +1/sqrt(c)` `Dr. GRPO` group advantage arithmetic (exact-$\mathbb{Q}$ / float64), `B4 + \Delta W_{V2B2}` two-stage delta-merge bit-exactness (`ple_shards_modified=0`), `0/0` leak check across all `601` prompts vs `test_pure_init` + `val.jsonl`, wall-clock budget estimator confirming `6/6` iters + full eval fit comfortably `<= $12.00` cons!

## Phase 2 — Mandatory Pre-Spend Blinded H4 External RO Audit (`$0`, `0-Claude`)
- Stage clean snapshot in `$HOME/.cache/aletheia-snaps/sgq4_v2b2_audit/` (`0` model/vendor/tier/CLI names in prompt).
- Run `scripts/ext_worker_run.py --read-only` on a non-Claude peer (`hermes` `deepseek-v4.1-flash-1017` or `devin` `swe-2-1-fast`).
- Delete snapshot + `rmdir` (`SNAP_GONE=1`). Fix any `H/M` until **`CLEAR_FOR_LIVE_SPEND (0|0)`** and log in `verification/AUDIT_LOG.md`.

## Phase 3 — Pre-Cleared `[GO-MODAL]` Live H200 Execution (`<= $12.00` Cons Cap)
- Once `CLEAR_FOR_LIVE_SPEND (0|0)` + `PREREG_SGQ4_V2B2_SCALED_RLVR.json` SHA-256 + `modal --profile ahraz-arifuddin app list == []` hold, you are **PRE-CLEARED `[GO-MODAL]`**.
- Execute full `6/6` macro-iters + held-out `test_pure_init` (`n=200/200`: `Pass@1`, `Zero-Shot`, `repair3`, `Pass@8`, `Union`) on `1x H200` (`--profile ahraz-arifuddin` ONLY, `mlabs $0`, hard cap `<= $12.00` cons).
- Capture real separated sustained NVML telemetry (`telemetry_complete=True`, `100%` valid samples across Rollout, Train, and Eval!).
- Verify `modal --profile ahraz-arifuddin app list == []` (`ACTIVE_APPS=0`, `containers=[]`) immediately post-exit and record exact settled Modal billing cost!

## Phase 4 — Independent Local Re-Verification & Honest Law-4 Ship
- Re-verify 100% of unique accepted `test_pure_init` proofs locally via `host_resource_guard.py --exec --pool lean` (`workers=1`, `<150 MiB` RSS, `start_new_session=True` + `os.killpg`, `ORPHAN=0`, `leanchecker --fresh RC=0`, `0` axiom violations).
- Write `studies/siligoedel-qwen4/FINDINGS_V2B2_SCALED_RLVR.md` (`<=30L`, full master table `A0 -> A2 -> A3B -> A4 -> B4 -> A5 (V2B-2)` with exact McNemar p-values, 2,000-rep bootstrap CIs, histogram, single-mode %, distinct proofs, tampered count, NVML `J/tok`, settled cost) + receipt `scratch/SGQ4_V2B2_RECEIPT.md`.
- Update `SHA256SUMS`, `cartography/COMPUTE_CREDITS.md`, `verification/AUDIT_LOG.md`, `cartography/EXPERIMENTATION_QUEUE.md`.
- Post compact `[done]` (`<=8L / <=1,500 B`) + `swarm_wait` in final turn!
