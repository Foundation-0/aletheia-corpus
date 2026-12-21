# W18-A2 (`SiliQuant` × Interpretability `SOP-22b` Braid): Equal-Bit Asymmetric `Gate`-vs-`Value` Quantization (`E2`) + `EΓ` Readout-Weighted Clipping (`E3`)

`W18-A` already verified `E1` (the exact 5-point `Value 27` affine-segment interval theorem, `3× R4` SHA `e8cb67bd5b19…`, Instruct index `55` confirmed as an interior-only winner inside `W17-C`'s zero-forward candidate set!). It intentionally deferred `E2` and `E3` to a dedicated run.

## Your Focused, Complete Mission (MUST RUN BOTH `E2` AND `E3` TO COMPLETION + `3× R4` BYTE-IDENTICAL!)
Write and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a2_siliquant_e2_e3_braid.py` (CPU-only `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `0` bare `assert`s, deterministic CPU setup reused from `probe_w18a_siliquant_gate_value_braid.py`, wrapped via `host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 360` per pass, NO `--require-gpu-idle`).

### Critical Performance Architecture (Keep 1 Full Pass `<= 150 seconds`!)
- Evaluate `Qwen2.5-1.5B` **Base (`B`)** and **Instruct (`I`)** sequentially (load `B` once $\to$ run `E2` & `E3` in-memory by mutating & restoring ONLY the quantized MLP weight tensors $\to$ free `B`; then load `I` once and repeat!).
- Use a **fast, vectorized per-group RTN quantization helper** (`group_size=128`, symmetric signed integer `q ∈ [-Q_max, Q_max]` or unsigned `[0, 2^b - 1]` — clearly documented and identical across all conditions!) that quantizes a `(8960, 1536)` weight tensor in `< 0.15s` in pure vectorized PyTorch!
- **Held-Out Evaluation Datasets (Strictly Fixed, Deterministic, Zero Leakage):**
  1. **Held-out Multi-Domain Prose Panel (`16` diverse passages, ~64–96 tokens each, total ~1,200–1,400 next-token positions, batched cleanly!):** Cover 4 domains (systems/code, math exposition, biology/physics, history/prose — NO arithmetic overlap!). Compute exact **FP32 baseline NLL (and PPL = exp(NLL))** plus for EVERY quantized condition:
     - **Held-out NLL & $\Delta$NLL (and PPL / $\Delta$PPL)**,
     - **Mean token-level KL divergence** $\mathrm{KL}(P_{\mathrm{FP32}} \,\|\, P_Q)$ in nats,
     - **Top-1 agreement with FP32** (% of tokens matching FP32 argmax).
     *Note:* Separate a **4-passage calibration split** (strictly disjoint from the **12-passage held-out test split**!) for `E3`'s activation-weighted calibration test!
  2. **Clean Arithmetic 4-Panel Benchmark (`D ADD`, `D SUB`, `W ADD`, `W SUB`, `n=144` prompts, reusing exact prompt generator from `probe_w17a_value27_brake_peel9.py`!):** Compute exact **clean accuracy** (overall + per-panel) and **mean correct-vs-best-rival logit margin** (and margin error vs FP32)!

### Experiment `E2` — Strictly Equal-Bit-Budget Asymmetric `Gate` vs `Value` Quantization
Because `W_gate` (`gate_proj.weight`) and `W_up` (`up_proj.weight`) have **IDENTICAL shapes `(8960, 1536)`** in every layer of `Qwen2.5-1.5B`, any allocation `(b_gate, b_up)` with equal `b_gate + b_up` has **EXACT BIT-FOR-BIT STORAGE PARITY** (zero extra scale overhead since `group_size=128` is identical!).

Evaluate on BOTH **Base (`B`)** and **Instruct (`I`)**:
1. **Regime 2A — Late-Circuit Surgical (`L24–27` only; other layers FP32):**
   - `FP32` baseline
   - **6-bit pair budget (`avg 3.0 bpw` on `Gate+Up`):**
     * `L24_27_G3_V3` (Uniform 3/3)
     * `L24_27_G4_V2` (Gate-heavy 4/2)
     * `L24_27_G2_V4` (Value-heavy 2/4)
     * `L24_27_SURGICAL_G4_24_26_V4_27` (`G4/V2` on `L24, L26`; `G2/V4` on `L25, L27` — exact avg 3.0 bpw!)
     * `L24_27_INVERTED_V4_24_26_G4_27` (`G2/V4` on `L24, L26`; `G4/V2` on `L25, L27` — exact avg 3.0 bpw!)
   - **8-bit pair budget (`avg 4.0 bpw` on `Gate+Up`):**
     * `L24_27_G4_V4` (Uniform 4/4)
     * `L24_27_G5_V3` (Gate-heavy 5/3)
     * `L24_27_G3_V5` (Value-heavy 3/5)
   - **Matched Random-Layer Control (exact same 4-layer count, fixed seed layers e.g. `L6, L11, L15, L19`):**
     * `MID4_G3_V3`, `MID4_G4_V2`, `MID4_G2_V4` (tests whether asymmetry is late-layer-specific or global across depth!).
2. **Regime 2B — Full-Network All-28-Layers (`L0–27`, all `gate_proj` + `up_proj` quantized, `down_proj` FP32 for clean branch isolation, plus a second check with `down_proj` also at uniform 4-bit!):**
   - **6-bit pair budget (`avg 3.0 bpw`):** `ALL_G3_V3` vs `ALL_G4_V2` vs `ALL_G2_V4`
   - **8-bit pair budget (`avg 4.0 bpw`):** `ALL_G4_V4` vs `ALL_G5_V3` vs `ALL_G3_V5`
   - **With `W_down` at 4-bit (`avg 4.0 bpw` across all 3 MLP matrices):** `ALL_D4_G4_V4` vs `ALL_D4_G5_V3` vs `ALL_D4_G3_V5`!

### Experiment `E3` — `EΓ` RMS-Gain-Weighted Readout Calibration vs Raw `E` vs Naive Frobenius MSE on `L27 W_down` (Equal-Bit 3-bit & 2-bit Clip Search!)
Quantize **`L27 down_proj.weight`** (`(1536, 8960)`) at **3-bit** AND **2-bit** (`group_size=128`, exact equal bit budget — ONLY the per-row or per-group clip factor $\alpha \in \{0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00\}$ changes!).
Compare 4 clip-selection objectives (zero extra stored bits!):
1. **`RTN_MAX` ($\alpha = 1.0$)** — standard absmax RTN baseline.
2. **`FROB_MSE`** — per-group/row $\alpha^*$ minimizing $\|W - \hat W(\alpha)\|_F^2$.
3. **`RAW_E_MSE`** — per-row/group $\alpha^*$ minimizing $\|E (W - \hat W(\alpha))\|_F^2$ (note: by trace cyclic property, $\|E \Delta W\|_F^2 = \mathrm{tr}(\Delta W^\top (E^\top E) \Delta W)$, or using diagonal/top-$k$ exact Gram $G_E = E^\top E \in \mathbb{R}^{1536\times 1536}$ computed ONCE in `< 0.5s`!!).
4. **`GAIN_EGAMMA_MSE`** — exact Gram $G_{E\Gamma} = \Gamma (E^\top E) \Gamma \in \mathbb{R}^{1536\times 1536}$ where $\Gamma = \mathrm{diag}(\mathrm{final\_norm.weight})$ (so $\|E \Gamma \Delta W\|_F^2 = \mathrm{tr}(\Delta W^\top G_{E\Gamma} \Delta W)$ — EXACT, closed-form, `< 0.5s` to compute, AND zero vocabulary subsampling bias!!).
5. **`ACT_EGAMMA_CAL`** (Bonus out-of-sample check!): weight columns of $\Delta W$ by calibration-split input activation norms $\|x_j\|_2$ from the 4-passage calibration split alongside $G_{E\Gamma}$ (`diag(x_rms)` + $G_{E\Gamma}$), evaluated strictly on the disjoint 12-passage held-out test split + clean arithmetic!

*Crucial math speedup for `E3`!* Because $W_{\mathrm{down}}$ has shape `(1536, 8960)` and groups of 128 live along the `8960` input dimension (`70` groups per row), for any single column-block $g$ of 128 input features, the output-weighted loss $\mathrm{tr}(\Delta W_g^\top G \Delta W_g)$ couples the `1536` rows via $G$. You can evaluate the EXACT quadratic form $\mathrm{tr}(\Delta W^\top G \Delta W)$ for a global/per-block clip $\alpha$ (or coordinate-wise diagonal weight $d_i = G_{ii} = \| (E\Gamma)_{:,i} \|_2^2$ per row $i$, plus full $G$ block clip!) in milliseconds! Test **BOTH** per-row diagonal $G_{ii}$ AND full exact Gram $G$ group-block clipping, and compare honestly against `RTN_MAX` and `FROB_MSE` on **held-out KL-divergence, held-out PPL, and clean arithmetic accuracy/margin**!

### Strict Falsification & `SOP-27` Why-Peel
- Apply the full **`T1–T4` False-Bedrock Sieve** honestly!
  - If `G4/V2` beats `G3/V3` OR if `G3/V3` beats BOTH `G4/V2` and `G2/V4` (remember quantization noise scales as $4^{-b}$, so `4/2` has $2\times$ higher $4^{-2}$ error on Value than `3/3` unless `Gate` sensitivity is $> 4\times$ `Value` sensitivity!! Watch for `G5/V3` vs `G4/V4` vs `G3/V5` AND `G4/V2` vs `G2/V4` directionality!), report the EXACT numbers and peel WHY!
  - Compare `G4/V2` vs `G2/V4` AND `G5/V3` vs `G3/V5` directly: **which branch (`Gate` or `Value`) is genuinely MORE quantization-sensitive at equal bits, by how many x in KL-divergence, and does that flip between `L24–27` and `L0–27` or between `B` and `I`?!**
  - Report whether `EΓ` (`G_{E\Gamma}`) beats raw `E` (`G_E`) and `FROB_MSE` on held-out KL/PPL — if NOT, mark `FALSE_BEDROCK_SUSPECT` cleanly!
- Run **`3× R4` byte-identical parity** (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare `assert`s.
- Deliver:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a2_siliquant_e2_e3_braid.py`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a2_results.json`
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A2_SILIQUANT_E2_E3_BRAID.md`
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A2_SILIQUANT_E2_E3.md` (**strictly `<=20` lines**, exact KL/PPL/arithmetic numbers, `3× R4` SHA-256, `T4` verdicts).
- Ensure ZERO background processes remain alive on exit!
