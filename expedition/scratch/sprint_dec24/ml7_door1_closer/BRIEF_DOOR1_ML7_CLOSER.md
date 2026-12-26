# `@door-closer` Strike — Door 1: `ML-7A × ML-7B` Live End-to-End Prototype on RTX 3080 (`Dory 2.0-4B` + `Gemma-4-E2B` PLE Check)

## Strict Constraints (FAIL-CLOSED)
- **STRICT `H4` (PERMANENT):** ZERO Claude models/CLIs/references anywhere.
- **Profile:** Follow `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/closer.md` (3-Cycle Kick-the-Door-Down Loop: **Build Live End-to-End Prototype FIRST** -> **Immediate Law-2b Inversion on First Obstruction** -> **Terminal Artifact**).
- **Local Hardware & `$0` Offline Only:**
  - Python venv: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`
  - Env: `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`
  - **K-06 GPU Guard (MANDATORY):** Wrap ALL GPU executions with:
    `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 720 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B ...`
  - **8 GiB VRAM Budget:** RTX 3080 Laptop GPU has **8,192 MiB VRAM** (`MemAvailable ~21.5 GiB` RAM). `Dory 2.0-4B` BF16 weights are ~8 GB -> keep active GPU resident footprint strictly **`<= 6.5 GiB`** (e.g., stream layers through GPU or hold quantized/CPU-offloaded weights + move active block to CUDA, initialize `cuda:0` before `reset_peak_memory_stats`, chunk logits `< 2 GiB`, free all tensors + `torch.cuda.empty_cache()`, and assert `torch.cuda.memory_allocated() == 0` on exit!).
  - **ZERO weight downloads (`HF_HUB_OFFLINE=1`), ZERO reading license-null repos.**
  - **ZERO host-path leaks (`[REDACTED_SECRET:unix_home_path]`) inside code/reports** (resolve cache via `os.path.expanduser("~/.cache/huggingface/hub")`!).
- **Output Directory:** Write ALL scripts, JSON receipts, report, and `FINDINGS.md` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1_closer/`.

## Exact Local Model Snapshots (Already Cached)
- Primary target: `models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` (in `~/.cache/huggingface/hub/`)
- Bonus `ML-7D` concept-only check: `models--google--gemma-4-E2B-it` (in `~/.cache/huggingface/hub/`)
- Reference prior findings (read targeted slices only):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml6_factored_gauge/FINDINGS.md` (`71.05%` of pooled W4 SSE is in input projections; diagonal gates obstruct offline residual rotations)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cale_cartridges/FINDINGS_PEEL.md` (`[D_scale, D_gate] = 0` commutator: `W4->W6` on top `12.5%` trace-activated `W_in` rows costs `+0.25 bpw` and cuts critical input SSE `93.75%` at `0` gate err; `Issue #12` Dory `q4_0` KV injects `289x` key variance vs `q8_0`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_subq_savant15_dec26/FINDINGS.md` (`ML-7A`, `ML-7B`, `ML-7D`)

## Mandatory 3-Cycle Kick-the-Door-Down Execution

### Cycle 1 — Live End-to-End Real-Token Prototype FIRST (NO Passive MSE-Only Detour!)
Build `door1_ml7_closer.py` and run real forward passes + real greedy generations on cached `Dory 2.0-4B-BF16`:
1. **Strict Calibration / Eval Split (Zero Contamination):**
   - Calibration set (`cal`): 8 diverse reasoning/math/code prompts (`~64-128` tokens each) used ONLY to record forward activation traces & trace scores (`loudness` = activation energy & pullback sensitivity on `W_in` rows!).
   - Held-out Eval set (`eval_nll` + `eval_gen`): 12 completely disjoint held-out prompts (6 multi-step arithmetic/logic/code exact-answer tasks similar in spirit to `X1-X6` / `Stage-1-Hard`, plus 6 held-out prose/math/code NLL blocks, total `>= 1024` held-out tokens).
2. **Exact Arms on `Dory 2.0-4B` (Measure REAL Held-Out NLL, KL(BF16 || Q), Top-1 Agreement, and Exact Greedy Generation Accuracy on the 6 Tasks!):**
   - `BF16_REF`: Exact BF16 forward & greedy generation reference.
   - `W4_RTN`: Uniform symmetric per-group (`g=128`) W4 on all transformer linear projections (`QKV`, `O`, `W_in`/`up`/`gate`, `W_down`).
   - `ML7B_TRACE_W4W6` (**Door-1 Commutator `[D_scale, D_gate] = 0`**): Same W4 everywhere EXCEPT upgrade ONLY top **`12.5%`** (`+0.25 bpw` on `W_in`) of `W_in` output rows (selected by `cal` trace activation energy / pullback) to `W6` (`g=128`). Verify `0.000` diagonal-gate error! Also check `6.25%` (`+0.125 bpw`) if cheap.
   - `ML7A_INPUT_GAUGE` (**Input-Side Layer-Local Factored Gauge `y = (W R^T)(R x)`**): Apply layer-local orthogonal input transform `R = B_l F_KH` (`H_1024 x O_3` / block-diag `O(64)` or FWHT `H_1024` + block `O(3)`) strictly on the INPUT side of `W_in` (rotating `x` online before matmul, **NEVER crossing $D_l$**). Verify FP64 exactness `<= 1e-12` and BF16 round-trip error `<= 0.003`!
   - `ML7AB_BRAID` (**Braid `ML-7A x ML-7B`**): Combine `ML-7A` input-side transform + `ML-7B` trace-routed `W4->W6` top-`12.5%` `W_in` rows!
   - **3 Matched Nulls (5 independent seeds, Holm-corrected $p < 0.01$):**
     - `NULL_RAND`: Random `12.5%` `W_in` output rows upgraded `W4 -> W6` (5 seeds).
     - `NULL_MAG`: Weight-L2-magnitude-only `12.5%` `W_in` output rows upgraded `W4 -> W6`.
     - `NULL_FREQ_OR_SCRAMBLED`: Token-shuffled / random-Gaussian input trace `12.5%` `W_in` rows (5 seeds).
   - **Live `Issue #12` Dory KV Quantization Check:** On the exact same 6 held-out multi-step reasoning tasks + held-out NLL, compare `KV_BF16` vs `KV_Q8` (per-head/group symmetric 8-bit) vs `KV_Q4` (symmetric 4-bit) on Dory's GQA KV caches to directly test the `289x` key-variance collapse!
3. **Quick Independent `ML-7D` Check on Cached `google--gemma-4-E2B-it` (`< 30s`, concept-only, 0 external code!):**
   - Inspect `per_layer_model_projection.weight` RMS directly from our cached official `google--gemma-4-E2B-it` safetensors.
   - Measure actual RMSNorm output attenuation with `eps=1e-6` vs `eps=0` and test whether analytic rescaling of that projection alters live held-out NLL/KL on `Gemma-4-E2B-it` (log honest result: PASS or NULL/NO-EFFECT!).

### Preregistered Kill Gates (Cycle 1)
- `KG-D1A` (Zero Gate Obstruction): `ML7B` diagonal-gate error `== 0.0`; `ML7A` FP64 exactness `<= 1e-12`, BF16 inverse error `<= 0.003`.
- `KG-D1B` (Beat Uniform W4 + ALL 3 Matched Nulls on LIVE Held-Out KL/NLL): Best of `ML7B` / `ML7A` / `ML7AB` reduces held-out `KL(BF16 || Q)` by **`>= 20%`** vs `W4_RTN` AND beats ALL 3 matched nulls (`NULL_RAND`, `NULL_MAG`, `NULL_FREQ_OR_SCRAMBLED`) across `5/5` seeds (Holm $p < 0.01$) at `<= +0.25 bpw` overhead!
- `KG-D1C` (Live Generation Preservation): Exact task accuracy on the 6 held-out multi-step prompts improves over `W4_RTN` or matches `BF16_REF` without loop collapse.
- `KG-D1D` (KV Law): Directly measure whether `KV_Q4` degrades held-out KL/accuracy dramatically vs `KV_Q8` on Dory.

### Cycle 2 — MANDATORY Immediate Law-2b Operator Inversion on Any Obstruction
If Cycle 1 trips ANY kill gate (`KG-D1B` or `KG-D1C`):
- **DO NOT stop at a `HOLD` memo!**
- Immediately isolate WHICH tensor/projection accounts for the remaining live `KL(BF16 || Q)` (e.g., layer-by-layer sensitivity ablation: `QKV` vs `O` vs `W_in` vs `W_down` vs loop-gate vs `embed/lm_head`).
- Invert the operator immediately (e.g., trace-weighted Hessian diagonal $H_{ii} = \mathbb{E}[x_i^2]$ column/row scaling `SmoothQuant`-free diagonal gauge, OR joint top-`12.5%` budget across `QKV + W_in` rows, OR `ML-7A` online FWHT across ALL input-side linear layers (`QKV` + `W_in` + `W_down`!) without touching $D_l$!), and **re-run Cycle 2 live end-to-end on RTX 3080** in this same session!

### Cycle 3 — Terminal Artifact & R4 Verification
1. Produce deterministic CPU-verifiable core unit check (`--self-test`) verifying exact FP64 gauge identity (`<= 1e-12`), `[D_scale, D_gate] == 0`, W4/W6 quantizer exactness, and Holm-Bonferroni p-value math across ALL 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, 0 bare asserts, 0 warnings!).
2. Verify GPU cleanup (`memory_allocated() == 0`, `nvidia-smi < 50 MiB`).
3. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1_closer/door1_ml7_closer.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1_closer/results_door1_ml7.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1_closer/DOOR1_ML7_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1_closer/FINDINGS.md` (`<= 30` lines: Cycle 1 & Cycle 2 exact live NLL/KL/accuracy table, matched null margins, KV law result, Gemma-4 PLE result, R4 3/3 + VRAM receipts, file SHA-256s, and terminal verdict `CLOSED_ARTIFACT` | `IMPOSSIBILITY_CERT` | `ESCALATE_COMPUTE`).
