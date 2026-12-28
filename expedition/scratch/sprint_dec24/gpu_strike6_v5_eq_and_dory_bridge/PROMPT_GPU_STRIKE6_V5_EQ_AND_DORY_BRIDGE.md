# GPU Strike #6 — `SOP-25` Quantization Logit-Temperature Tomography (`SphereMap v5`), Multi-Seed Zero-`lm_head` Equilibrium Early-Exit (`>= 1.15×` Real Wall-Clock), & Live `Dory-2.0-4B` Bridge-Exit Decode (RTX 3080 Laptop SM 86)

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge`
**Hardware & Strict `K-06` Guardrails:**
- Sole RTX 3080 Laptop GPU (`SM 86`, 8 GiB VRAM). EVERY GPU stage MUST run inside:
  `PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N> -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
- Peak board VRAM strictly `<= 5.5 GiB` per stage. Verify `torch.cuda.memory_allocated() == 0` AND `nvidia-smi < 50 MiB` after EVERY stage!
- Real 100 Hz NVML board-power telemetry (`pynvml`) on EVERY stage + verbatim uncontrolled-laptop disclaimer.
- **STRICT `WEIGHTS=0` in `expedition/`:** NEVER save `.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, or `.gguf` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`! (Small JSON/NPZ/NPY telemetry or tiny `<5 MB` linear bridge matrices in `/tmp/` deleted after run are fine; ZERO model weights in `deliverable/`!)
- Offline cached models ONLY (`HF_HUB_OFFLINE=1`): reuse the exact offline model paths already used in `GPU_STRIKE4` and `GPU_STRIKE5` (inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep/deliverable/` and `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` read-only for exact paths, SM 86 Design-A CUDA kernels, and cached WikiText-2 splits!).

---

## Experiment 1 — `SOP-25` Expectation-Mismatch Inversion: Why Did `NF4` Beat `SphereMap v4` (and `BF16` Teacher on Gemma!) on Raw PPL While Losing on KL, Top-1, and Top-5? (`SphereMap v5`!)

### Hypothesis & Exact Tomography
In `GPU_STRIKE5`:
- On `Gemma-4-E2B-it`: `BF16` teacher PPL = `185.371`, `NF4` PPL = `172.391` (**13 points LOWER than the teacher!**), `v4` PPL = `175.357` — yet `v4` beat `NF4` on KL (`0.3031` vs `0.3145`), Top-1 (`78.73%` vs `78.59%`), and Top-5 (`78.13%` vs `77.71%`).
- On `Qwen2.5-1.5B-Instruct`: `NF4` PPL = `8.643` beat `v4-Protected` `8.729` and `adaptive` `8.721`, while `adaptive` beat `NF4` on KL (`0.0664` vs `0.0735`), Top-1 (`89.21%` vs `87.65%`), and Top-5 (`86.58%` vs `85.33%`).

**Run Exact Logit-Distribution Tomography + Build `SphereMap v5` on `Qwen2.5-1.5B-Instruct` (`4,096` test targets, `512` val calibration targets) AND `Gemma-4-E2B-it` (`32` windows):**
1. **Diagnose the exact cause of the PPL/KL split:**
   - For `FP16/BF16`, `NF4`, `adaptive/v4`, record: raw PPL, `KL(P_teacher || P_quant)`, Top-1, Top-5, **mean logit std $\sigma_z$**, **mean output entropy $H(P)$**, **validation-calibrated optimal scalar temperature $T^*$**, **temperature-calibrated PPL at $T^*$**, and **teacher-std-matched PPL** (rescaling `logits_quant` to exact `std(logits_teacher)`!).
   - Directly test whether `NF4`'s lower raw PPL is (a) **accidental logit-norm shrinkage / overconfidence softening ($T_{\text{eff}} > 1$)**, (b) **blockwise $g=64$ vs per-row scaling** (test `group_size=64` vs per-row!), OR (c) **input-channel activation outlier sensitivity**!
2. **Test `SphereMap v5` (Zero-Runtime-Overhead Activation-Equalized LUT-4 on SM 86 Design-A CUDA Graph!):**
   - Compute diagonal input-activation RMS scales $s_j = \operatorname{RMS}(X_j)^\alpha$ ($\alpha \in \{0.25, 0.50\}$ chosen on validation ONLY, zero test leakage!) from the validation calibration split, equalize $W_{\text{eq}} = W \operatorname{diag}(s)$ (with inverse $s^{-1}$ folded into the preceding RMSNorm or up/v projection where exact, OR cleanly applied as a 1-vector pre-scale inside the LUT-4 GEMV kernel with **negligible bandwidth cost**: $O(K)$ vs $O(MK)$!), quantize with our 17-start adaptive LUT-4 + Design-A SM 86 kernel!
   - Also test **blockwise `g=64` LUT-4 vs per-row AWQ-equalized `SphereMap v5`** at matched bit budget (`<= 4.35 bits/weight`).
   - Measure full `Qwen2.5-1.5B` CUDA Graph `tok/s` and `tok/J` (`5` interleaved runs, 100 Hz NVML) AND `Gemma-4-E2B-it` text PPL / KL / Top-1 / Top-5 / logit std / `T*`-calibrated PPL!
   - **Preregistered Kill Gate (Report Honestly PASS or FAIL!):** Does `SphereMap v5` beat `NF4` on `Qwen2.5-1.5B-Instruct` simultaneously on **raw PPL (`< 8.643`)**, **`T*`-calibrated PPL**, **`KL(P_teacher || P_quant)` (`< 0.066`)**, **Top-1 (`> 89.2%`)**, **AND** **CUDA-Graph `tok/s` (`>= 131 tok/s`)**?

---

## Experiment 2 — Real Wall-Clock `>= 1.15×` Speedup from Zero-`lm_head` Contraction Certificates in Multi-Seed Equilibrium Looped LMs (`3` Seeds!)

### Fixing the Two Weaknesses of `GPU_STRIKE5` Exp 2
In `GPU_STRIKE5`, Equilibrium Arm B achieved `30.81%` certified zero-flip savings and eliminated `K=8` depth blowup (`151.51` vs `499.92` in Arm A!), and Spherical Arm C achieved `+3.66% tok/s` at pass 3 with `1,024/1,024` exact tokens — BUT:
1. It used only **1 seed** and a narrow recurrent block where checking the `lm_head` logit margin at pass 2 cost MORE than running pass 3 (`-4.09%` decode).
2. We can eliminate the `lm_head` overhead completely!

**Experiment Design (`3` independent seeds `s ∈ {11, 22, 33}` — report mean ± std across all 3 seeds!):**
- Scale the looped transformer block to realistic compute-vs-head ratio (e.g., `d_model = 512`, `4` stacked layers inside 1 recurrent block or `MLP = 4d`, `K_train = 4` loops, compact BPE/byte vocab or `4096` vocab so `1` loop pass costs **≫** a vector norm, while `lm_head` is ONLY called ONCE after loop exit!).
- Compare matched token-budget training across **3 arms** (each with 3 seeds):
  - **Arm A (Standard Looped LM):** Final-loop cross-entropy only.
  - **Arm B (`L_eq` Dissipative-Equilibrium Looped LM):** Auxiliary loop loss + contractive step damping (`||h^(k) - h^(k-1)||` contraction penalty toward fixed point).
  - **Arm C (`S^{d-1}` Spherical Equilibrium Looped LM):** Unit-sphere state normalization + `L_eq` contraction.
- **Zero-`lm_head` Hidden-State Contraction Gate (`||h^(k) - h^(k-1)||_2 <= τ_k`):**
  - Calibrate `τ_k` on validation ONLY to target: (i) **Strict Zero-Flip (`0` val flips)**, and (ii) **`<= 0.5%` flip budget**, WITHOUT EVER CALLING `lm_head` inside the loop! (Also compute the exact Lipschitz-certified hidden-state bound using `||W_out||_2` and measured contraction rate `ρ_k`!)
  - Measure on held-out test (`4,096` predictions) AND **real live autoregressive CUDA-Graph / fast-decode `1,024`-token generation** (interleaved fixed `K=4` vs adaptive hidden-state gate, 100 Hz NVML):
    - `test K=4 PPL`, **`test K=8 PPL` (depth extrapolation stability!)**, exact greedy token match rate (`/1024`), mean passes, **real wall-clock `tok/s` speedup**, and **real `tok/J` speedup**!
  - **Preregistered Kill Gate (Report Honestly PASS or FAIL!):** Over 3 seeds, does Arm B or Arm C achieve:
    1. **Zero `K=8` blowup** (`PPL_8 / PPL_4 <= 1.02` vs Arm A blowup), AND
    2. **`>= 1.15×` real wall-clock `tok/s` AND `>= 1.10×` `tok/J` speedup** with **`>= 99.5%` exact greedy token match** (`<= 0.5%` flips; also report exact `0`-flip speedup!)?

---

## Experiment 3 — Live End-to-End `Dory-2.0-4B-SphereMap-v4-LUT4` + Rank-256 `h^(3)→h^(4)` Bridge Early-Exit Decode on RTX 3080!

### Testing Whether the `5.27% → 67.77%` Gauge Bridge Translates to Live End-to-End Speedup!
In `GPU_STRIKE5`, fitting a rank-256 linear bridge `B: h^(3) -> h^(4)` jumped `Dory-2.0-4B-v4` Loop-3 agreement from `5.27%` to `67.77%` (`PPL 8094 -> 16.35`, `oracle = 48.73%`), but that test excluded **autoregressive prefix feedback** and **live GPU decode timing**.
- Load our real staged `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` (`19.47 tok/s` SM 86 Design-A CUDA Graph baseline!).
- Fit a compact rank-256 linear bridge `h^(3) -> h^(4)` (and test rank-128 vs rank-256, PLUS a tiny 1-hidden-layer residual MLP bridge if rank-256 saturates — strictly fit on validation split ONLY!) AND a cheap **zero-`lm_head` hidden-state / cosine-confidence gate** (comparing against the `lm_head` margin gate!).
- Run **TRUE LIVE AUTOREGRESSIVE GENERATION** (`3 × 128` cached decode tokens, interleaved baseline 4-loop CUDA Graph vs bridge-guided adaptive 3-or-4-loop CUDA Graph, 100 Hz NVML!):
  - Measure exact **end-to-end greedy token match** (with true prefix feedback — NOT teacher-forced!), **held-out WikiText-2 PPL / KL**, **% of tokens exiting at Loop 3**, **real `tok/s`**, **real `tok/J`**, and **peak VRAM MiB**!
  - **Honest Scientific Verdict:** Does `Dory-2.0-4B-v4 + Bridge-Exit` break **`> 20.5 tok/s`** cleanly with high greedy agreement, OR does autoregressive prefix feedback / KV-cache loop-4 state mismatch create a sharp obstruction? (If KV-cache mismatch occurs on early exit, explicitly isolate and quantify it — remember `SOP-25`: an exact obstruction diagnosis is just as valuable as a speedup!)

---

## Clean Deliverable Packaging & Hygiene (`deliverable/`)
- Assemble PR-ready `deliverable/` (`WEIGHTS=0`, ZERO `.safetensors`/`.bin`/`.pt`/`.pth`/`.ckpt`/`.gguf`, ZERO `.o`/`.so`/ELF, ZERO `__pycache__/`).
- **STRICT HYGIENE (learn from Strike #4 audit!):**
  - ZERO `ALETHEIA_*` env vars, ZERO `$HOME/.gemini/...`, ZERO `$HOME/.venvs/aletheia-gpu`, ZERO `/home/` host paths, ZERO internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `AUDIT-*`, `Track S*`, `#45xx`), ZERO agent/vendor names anywhere inside `deliverable/`! Use neutral `${PYTHON:-python3}` and optional `RESOURCE_GUARD_SCRIPT` in scripts.
  - ZERO bare `assert`s in `.py` files (verify with AST check!).
  - ALL `.cu`/`.cuh`/`.cpp` files MUST compile cleanly with `-Wall -Wextra -Werror` AND have explicit `static_cast<unsigned int>` on grid dims and `static_cast<size_t>` on ALL signed & unsigned integer index/offset products (CodeQL clean on first push!).
  - Include a CPU-only verification/replay script (`deliverable/verify_cpu.py`) verified byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`.
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and verify `deliverable/README.md` passes `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0`!).
  - Generate `deliverable/SHA256SUMS` covering 100% of files and verify `sha256sum -c SHA256SUMS` = 100% OK!
- Write concise executive receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/GPU_STRIKE6_RECEIPT.md`
  (including the NVML stage table with `Live B = 0` and `Exit MiB = 2` for every stage, all three experiment tables, honest kill-gate PASS/FAIL verdicts, and `SHA256SUMS` manifest hash!).
