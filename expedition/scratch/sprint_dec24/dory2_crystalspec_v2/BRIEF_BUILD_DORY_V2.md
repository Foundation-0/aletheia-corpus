# Build, Ablate, Verify & Stage `Dory 2.0-4B CrystalSpec v2` (`$0` Local RTX 3080 -> HF `SOP-13` Ready)

**Role:** Door-Closer (`profiles/closer.md`). Strict `H4` zero-Claude (Codex `gpt-6.3-astra`).
**Design Blueprint (READ FIRST — every tensor path, math catch & exact ablation arm is specified here):**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/DESIGN_SPEC_V2.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/FINDINGS.md`
**Ancestor & Reference Sources (READ-ONLY — NEVER modify `dory2-4b-crystalspec-stage1b/`!):**
- Base BF16: `$HOME/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`
- Ancestor Stage-1B Raw Adapter: `$HOME/hf-releases/dory2-4b-crystalspec-stage1b-raw/adapter.safetensors` (`405` BF16 tensors) + `mtp-w8.safetensors`
- Ancestor Published Release (`ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype`): `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/` (`model.safetensors = 439fdbb2e8a9ca90...`, `2.84031 GiB`)
- Existing Stage-1B Scripts: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/` (`requant_and_ablate_stage1b.py`, `bench_stage1b_e2e.py`, `run_stage1b_longctx.py`, `run_stage1b_lyapunov.py`)
- Door 1B Results & Harness: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1b_dory/` (`results_door1b_dory.json`, `door1b_dory_close.py`)
**Working / Scratch Output Dir (`WEIGHTS=0` inside `expedition/`!):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/`
**Final Staging Dir (OUTSIDE `expedition/`):** `$HOME/hf-releases/dory2-4b-crystalspec-v2/`
**Target HF Repo (for `--dry-run`):** `ahrazzle/Dory-2.0-4B-CrystalSpec-v2`

## Mandatory Environment & Host Safety (`K-06` + `SOP-13`)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Put `TRITON_CACHE_DIR=/tmp/triton_dory_v2` (NEVER inside `expedition/`!).
- Wrap every GPU script via:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- ...`
- Keep peak VRAM `<= 6.0 GiB` (release runtime `<= 4.2 GiB`), verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on exit!
- **HARD INVARIANT:** `WEIGHTS=0` inside `$HOME/Projects/expedition/` (all `.safetensors`/checkpoints live ONLY under `$HOME/hf-releases/dory2-4b-crystalspec-v2/` or `/tmp/` cleaned up afterward!).

## Exact Execution Steps

### Step 1 — Read `DESIGN_SPEC_V2.md` & Build Clean R4-Compliant V2 Quantizer + Ablation Harness
1. Read `DESIGN_SPEC_V2.md` and `requant_and_ablate_stage1b.py` completely.
2. Build `build_and_ablate_dory_v2.py` (R4 3/3 clean: `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) implementing ALL upgrades from `DESIGN_SPEC_V2.md`:
   - Compose `Base BF16 + stage1b-raw/adapter.safetensors` (`405` tensors, exact match to Stage-1B BF16 pre-quant baseline).
   - Balanced `CAL_2048` (50% prose + 50% STEM) diagonal Hessian `H` + **Empirical-Bayes damped clipping** (`H~ = H + λ * H_bar`, `λ = 1.0 > 4/7`, `f_min = 0.84`, NO undamped OLS refit!) on dense `O/QKV/W_in`; **unclipped `f = 1.0`** on `GDP_gate`; ablate W4 `W_down` clipping (`f=1.0` vs EB-damped `f>=0.90`).
   - Implement exact mathematical transforms verified on `L24` by `DESIGN_SPEC_V2.md` AND assert exact BF16 functional invariance (`max_err < 1e-4` in BF16 / `< 1e-12` in FP64 on sample layer) before quantization:
     - Exact 5-tensor `loop_conditioning` similarity fold on `L14..51` + 2-tensor fold on `L0..13` and GDP `mixer.norm -> out_proj` (strictly skipping forbidden `norm_f`, `loop_seam.entry_norm`, GQA `v->o`),
     - Gentle EB-damped AWQ-`ReLU²` gauge (`s = (H~/med)^{-α/4}`, `α ∈ {0.15, 0.25}` strictly gated against `α = 0`!).
   - Run head-to-head ablation on our RTX 3080 comparing EVERY arm against BOTH **Base BF16 (`8.23 GB`)** AND **Ancestor `dory2-4b-crystalspec-stage1b` (`2.84031 GiB`)** on `WT2`, `C4`, `Math`, `WT2-1024`, AND `EVAL_12` (`>=2,400` toks: OOD prose + STEM NLL, KL vs BF16, Top-1):
     - `ANCESTOR_STAGE1B` (re-evaluated live on the exact same harness for apples-to-apples numbers!)
     - `V2_EQ` (`2.84031 GiB` exact `0 B` swap: `-3` outer `down_proj` -> `+9` looped GDP `out_proj` + `L39.v_proj` W8 + EB-damped clipping)
     - `V2_EQ_TRANSFORMS` (`V2_EQ` + gated exact 5-tensor fold + gated EB-damped AWQ-`ReLU²` — keep ONLY transforms that strictly improve BOTH pooled NLL AND OOD prose NLL AND KL!)
     - `V2_PARETO_BF16` (`~3.027 GiB`: `14/14` looped `O` in native BF16 + `11` `down_proj` + `L39.v` + `3` outer `o_proj` W8 + winning transforms)
     - `V2_PARETO_W8` (`~3.020 GiB`: `29/29` ALL `O` W8 + `10/10` looped `down_proj` W8 + winning transforms)
   - Save full JSON to `scratch/sprint_dec24/dory2_crystalspec_v2/V2_ABLATION_RESULTS.json`.
   - Select the **strictly dominant winner** (must beat `ANCESTOR_STAGE1B` on ALL core metrics AND beat `Base BF16` `8.23 GB` on `WT2`/`C4`/`Math` at `k=4`, while fitting `<= 4.2 GiB` peak VRAM on RTX 3080!). If `V2_PARETO_BF16` or `V2_PARETO_W8` gives a substantial leap over `V2_EQ` at only `+0.18 GiB` (`~3.02 GiB`, still `<3.85 GiB` peak at 8K!), choose the strongest overall model (and record `V2_EQ` exact-byte-parity proof right beside it in the card!).

### Step 2 — Harden `modeling_dory2.py` & Run Full Release Benchmark Suite + Live `100 Hz` NVML Telemetry
3. Copy ancestor staging scaffold into `$HOME/hf-releases/dory2-4b-crystalspec-v2/` and write the winning packed `model.safetensors` (+ `mtp4_sidecar_w8.safetensors`).
4. Harden `$HOME/hf-releases/dory2-4b-crystalspec-v2/modeling_dory2.py` (clean minimal diff, R4 tested):
   - Runtime **`KV >= Q8` / BF16 guard** (refuse or warn loudly against `Q4` KV cache given our `319.78×` key noise finding; keep `last_loop` BF16/Q8 default),
   - Fix `relu2_compact_kernel` warp-`atomicAdd` nondeterminism (`task-219`) or ensure deterministic tie-free PyTorch/Triton reduction,
   - Expose clean first-class `k=1->4` self-speculative decoding & `direct_margin` early-exit helper API,
   - Verify clean `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True)` load & `0 B` VRAM leak teardown.
5. Run full end-to-end verification suite directly from the staged `$HOME/hf-releases/dory2-4b-crystalspec-v2/` checkpoint (logging `100 Hz` live NVML telemetry into `NVML_TELEMETRY.json` with `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`):
   - Held-out `WT2`, `C4`, `Math`, `WT2-1024` (`k=1..4` ratios vs Base BF16 AND vs Ancestor Stage-1B),
   - `EVAL_12` (`OOD prose` + `STEM` NLL, KL, Top-1),
   - Native-`<think>` `GEN_12` (`chat_template.jinja`, `1024`-tok EOS — verify `12/12` or `>= BF16`),
   - `8,192`-tok passkey midpoint retrieval (`k=4` `last_loop_raw` & `per_loop`) + AR continuation,
   - Contracting Lyapunov exponent `k=4..8` (verify `< 0`),
   - `k=4` baseline tok/s, `k=1->4` self-speculative acceptance & tok/s (`0` greedy mismatches!), and `direct_margin` tok/s.
   Write `quant_manifest.json`, `TRAINING_METRICS.json`, `NVML_TELEMETRY.json`.

### Step 3 — `SOP-13` + `apros` (`SOP-24`) Model Card, Checksums & Fail-Closed `--dry-run` (DO NOT LIVE-UPLOAD YET)
6. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` + `references/clean-writing.md`.
7. Write `$HOME/hf-releases/dory2-4b-crystalspec-v2/README.md` with:
   - Exact OpenMDW-1.1 license inheritance (`license: other`, `license_name: openmdw-1.1`, `license_link: https://openmdw.ai/license/1-1/`, `base_model: [nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16]`), `LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt` (crediting NVIDIA Dory 2.0-4B + citing ancestor `ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype`),
   - Composed research prose passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`0/0` violations, zero em-dashes, zero stock hype, zero internal IDs like `Door 1B`/`LPI-*`/`SOP-*`/`KG-*`/`Track S*`, zero `/home/` paths),
   - Head-to-head comparison table (`Base BF16 8.23 GB` vs `CrystalSpec v1 Prototype 2.84 GiB` vs **`CrystalSpec v2`**),
   - Full-repo `hf download ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --local-dir ./dory2-crystalspec-v2` quickstart + `transformers` snippet (`trust_remote_code=True`),
   - Mandatory **`### Energy Efficiency & Power Profile`** labeled `Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)` with verbatim disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
8. Generate complete `SHA256SUMS` covering EVERY file in `$HOME/hf-releases/dory2-4b-crystalspec-v2/` (verify `sha256sum -c SHA256SUMS` RC=0, zero `__pycache__`).
9. Run fail-closed `--dry-run`:
   `"$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --type model --repo ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --dir "$HOME/hf-releases/dory2-4b-crystalspec-v2" --message "Upload Dory 2.0-4B CrystalSpec v2" --dry-run`
   Verify `DRY_RUN_COMPLETE=PASS` (DO NOT omit `--dry-run`; coordinator inspects and runs the final live upload!).
10. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/BUILD_FINDINGS.md` (`<=30L`) with exact head-to-head numbers, winning arm & byte size, `model.safetensors` SHA-256, `apros --dupes` result, `publish_hf_artifact.sh --dry-run` result, and `nvidia-smi < 50 MiB` confirmation.
