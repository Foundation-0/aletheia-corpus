# Task: Build & 3x-R4 CPU-Self-Test `whitebox_specializer_transfer.py` (Direction-2 Fusion Harness)

**STRICT `H4` COMPLIANCE:** Zero Claude anywhere. **CPU self-test ONLY in this build step** (`CUDA_VISIBLE_DEVICES=""` — do NOT allocate GPU yet!).

## Exact Local Paths Already Verified (Zero Exploration Needed!)
- Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer`
- Blueprint schema example (already on disk): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/INKLING2_SPECIALIZATION_BLUEPRINT.json`
  - Keys: `blueprint_version`, `source_report_sha256`, `certified_laws`, `projection_rank_weights` (`{"q", "k", "o", "v", "mlp"}`), `depth_curve_weights` (may be empty `{}` or map layer indices `"0".."23"` / depth bands to floats; handle BOTH cleanly!), `mixed_precision_protection_mask`, `orthogonality_constraint_target`.
- Target base model (`HF_HUB_OFFLINE=1`, 943M BF16, **24 layers `L0..L23`**, exact 1-to-1 depth parity with `Inkling-2-Mini`):
  `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987`
- Real offline benchmark dataset (GSM8K parquet, 7,473 train / 1,319 test):
  - Train: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--openai--gsm8k/snapshots/740312add88f781978c0658806c59bc2815b9866/main/train-00000-of-00001.parquet`
  - Test: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--openai--gsm8k/snapshots/740312add88f781978c0658806c59bc2815b9866/main/test-00000-of-00001.parquet`
- Python env: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (has `torch`, `transformers`, `pyarrow`/`datasets`, `numpy`, `scipy`).

## File to Build
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/whitebox_specializer_transfer.py` with:
1. **ZERO bare `assert` statements** (use explicit `if not ...: raise RuntimeError(...)` so `-O` parity holds cleanly!).
2. **Custom `LinearLoRA(nn.Module)`** wrapping `nn.Linear` (`q_proj`, `k_proj`, `v_proj`, `o_proj`) with arbitrary per-module integer rank `r >= 0` (when `r == 0`, frozen pass-through with 0 trainable params; when `r > 0`, `A` Kaiming-uniform init, `B` zero init, scaling `alpha / r` with `alpha = 16.0`, FP32 LoRA adapters over BF16 frozen base weights so VRAM stays `<3.5 GiB` on 8 GiB RTX 3080!).
3. **Exact Parameter-Budget Rank Allocator (`allocate_parameter_matched_ranks`):**
   - Given target attention modules `[(layer_idx, proj_key, in_features, out_features), ...]`, target uniform rank `r_uniform` (default `8`), and `INKLING2_SPECIALIZATION_BLUEPRINT.json`:
   - Computes target parameter budget `B_target = sum(r_uniform * (in_f + out_f))`.
   - Builds 3 exact parameter-matched rank maps:
     * `Uniform_MS_LoRA`: `r = r_uniform` on every `(layer, proj)`.
     * `Inkling_Blueprint_WhiteBox`: weight `w(layer, proj) = proj_weight[proj] * depth_weight(layer)` (if `depth_curve_weights` is empty or missing a layer, default `depth_weight = 1.0`; if `depth_curve_weights` maps `0..L_src-1` or named bands `early/mid/late` or `pre_loop/looped/post_nvfp4/tail_mxfp8`, interpolate cleanly to target `0..L_tgt-1`!). Convert continuous weights into integer ranks `r in [0, r_max]` (`r_max = 4 * r_uniform`, e.g. `32`) via greedy marginal-parameter rounding so `abs(params(arm) - B_target) / B_target <= 0.005` (`<= 0.5%`!), with explicit verification raising `RuntimeError` if exceeded!
     * `Inverted_Prior_Null`: inverse weights `w_inv(layer, proj) = 1.0 / max(w(layer, proj), 1e-6)` mapped through the EXACT same greedy budget allocator so `abs(params(inverted) - B_target) / B_target <= 0.005`!
   - Also supports a non-triviality check: verify `Inkling_Blueprint_WhiteBox` and `Inverted_Prior_Null` have strictly negative Spearman rank correlation across modules (`rho < -0.5`) whenever the blueprint has non-uniform weights.
4. **Model Specializer Group-Disjoint Split & Exact GSM8K Verification (`arXiv:2612.25603v2`):**
   - Load GSM8K parquet via `pyarrow.parquet` (or `pandas`/`datasets`, fail-fast cleanly).
   - Compute a deterministic group key per problem (e.g., normalized subject/proper-noun + question-skeleton hash) and partition `train.parquet` into strictly **group-disjoint** `I_train` and `I_val` (`groups(I_train) ∩ groups(I_val) = ∅`), and verify `groups(I_train ∪ I_val) ∩ groups(I_test) = ∅` (filter/assert disjointness on `test.parquet` by exact normalized question & group hash, recording counts cleanly).
   - Subsample configurable deterministic sizes (`--n-train 256 --n-val 64 --n-test 128 --steps 80 --batch-size 4 --grad-accum 2 --lr 2e-4 --max-len 384 --seeds 42,137,2026`) so all 3 arms × 3 seeds + ZeroShot run cleanly in **<5 minutes** on RTX 3080 8 GiB!
   - Compute BOTH:
     * **Primary continuous metric (`heldout_answer_nll` / `heldout_ppl`):** exact teacher-forced negative log-likelihood strictly over assistant response tokens (masked prompt tokens `-100`), evaluated in `torch.no_grad()` chunks (zero OOM!).
     * **Primary discrete metric (`exact_match_acc`):** deterministic greedy decoding (`do_sample=False`, `max_new_tokens=192`) graded by exact numeric parser on `#### <number>` (fallback to last numeric token if `####` absent, reporting BOTH strict `####` match and numeric match!).
   - Report **UNFLOORED** deltas `delta = M_arm - M_base` (and `nll_improvement = nll_base - nll_arm`) alongside Google Model Specializer's floored `max(0, delta)` so any degradation is transparently exposed (`G5_UNFLOORED_HONESTY`).
   - Run exact paired statistics across seeds and per-example McNemar / paired bootstrap / Wilcoxon signed-rank on per-example NLL differences (`Blueprint vs Uniform`, `Blueprint vs Inverted_Null`, `Uniform vs Inverted_Null`) with deterministic seed!
5. **Strict Host/GPU Guard & Cleanup Hygiene:**
   - Initialize `torch.cuda.set_device(0)` before `torch.cuda.reset_peak_memory_stats()`, use `torch.bfloat16` + `gradient_checkpointing` optional flag (`--grad-ckpt`, enabled by default on GPU to keep peak VRAM `<3.0 GiB`!), flush JSON verdict to disk BEFORE teardown, explicitly delete model/optimizer, `gc.collect()`, `torch.cuda.empty_cache()`, and record `post_teardown_allocated_bytes = torch.cuda.memory_allocated()` (verify `== 0`!).
   - Emit `TRANSFER_VERDICT.json` (canonical sorted JSON with SHA-256 of blueprint, script, splits, per-arm/per-seed metrics, exact param counts, paired tests, unfloored + floored deltas, peak VRAM, teardown check) and a concise `FINDINGS_DIR2_TRANSFER.md` (`<=35L`).
6. **`--self-test` Mode (CPU-Only, `<15s`):**
   - Builds a tiny 6-layer synthetic GQA transformer (`d_model=64`, `q/k/v/o` with GQA `kv_dim=32`), runs with the existing `INKLING2_SPECIALIZATION_BLUEPRINT.json` (AND tests a blueprint with populated `depth_curve_weights`), verifies:
     * Exact group disjointness (`I_train ∩ I_val ∩ I_test == ∅`)
     * Exact parameter-count parity across all 3 arms (`<= 0.5%` diff)
     * Strict negative rank correlation between `Blueprint` and `Inverted_Null`
     * Forward/backward step + loss decreases + deterministic reproducibility across 2 runs with same seed
     * 0 bare `assert`s via AST check!

## Verification Required Before Finishing
1. Run `whitebox_specializer_transfer.py --self-test` under **3× R4 flags** (`-I -B`, `-I -O -B`, `-I -B -W error`) using `CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` and verify **identical canonical output SHA-256** across all 3 modes!
2. Run a quick offline CPU smoke test verifying GSM8K parquet loading + group-disjoint split + Qwen2.5-0.5B config/rank-allocation (without running full GPU training, e.g. `--dry-run-plan` flag that prints exact parameter counts for Qwen2.5-0.5B across all 3 arms and verifies `<= 0.5%` parity!).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/TRANSFER_HARNESS_RECEIPT.md` (`<=25L`) with:
   - Script path + SHA-256 + line count + `0` bare `assert`s
   - 3× R4 `--self-test` exact SHA-256 parity
   - `--dry-run-plan` exact `Qwen2.5-0.5B` trainable param counts across `Uniform_MS_LoRA`, `Inkling_Blueprint_WhiteBox`, `Inverted_Prior_Null`, plus GSM8K group-disjoint split counts
   - Exact CLI command ready to execute once real `full_run/INKLING2_SPECIALIZATION_BLUEPRINT.json` lands.
