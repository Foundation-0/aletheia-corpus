# Track S182c (`EXP-Q77`) — Reverse Functor $\mathcal{T}^{-1}_{\mathrm{Gemma4} \to \mathrm{Qwen2.5}}$ & Flagship **`SiliQwen-1.5B`** Optimization

- **Model:** `Qwen/Qwen2.5-1.5B-Instruct` (`28L`, `h=1536`, `12Q/2KV`, `d_h=128`, `attention_bias=True`, `tie_word_embeddings=True`, uniform SwiGLU `8960`).
- **Hard Rules:** `gemini-4-hydrogen-xhigh` ONLY — **NEVER use ANY Claude model or `claude -p` CLI on this RL/inference track!** `WEIGHTS=0` inside `expedition/`, `0` bare asserts, `3x -I` parity, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `upload_authorized=false` (stage ONLY under `$HOME/hf-releases/staging-siliqwen-1.5b/`).
- **Strict GPU Serialization:** Run **Phase 1 (ALL CPU mathematical derivation, exact `0.0`-drift gauge verification, needle-suppression measurements, `L0..27` laminar/turn/FFN analysis, locked `PREREG_W22_SILIQWEN_REVFUNCTOR.json`, and `3x -I` `--cpu-selftest`) IMMEDIATELY** without waiting for the GPU. **ONLY enter Phase 2 (GPU)** after verifying `nvidia-smi` memory used `< 300 MiB` (after `s175f-qwen-finale` and `s182b-gemma4-deep-opt` finish), staying strictly `< 6.5 GiB` VRAM, `<= 12 min` GPU wall-clock, `0 B` backprop, `0` SECDED, leaving GPU `< 50 MiB` at exit.

## 1. Exact Reverse-Functor Angles to Derive, Verify & Ablate ($\mathcal{T}^{-1}_{\mathrm{Gemma4} \to \mathrm{Qwen2.5}}$)

Read `track-s182-gemma4-siliquant-s1/QWEN_TO_GEMMA4_FUNCTOR.md` and `track-s179-lora-a16-tomography/cpu_prep_measurements.json` first.

1. **Angle A — Exact Zero-Overhead Gauge Group $\mathcal{G}_{\mathrm{Qwen2}}$ (Back-Port of Gemma-4 `QK/V`-Norm Needle Erasure, `+0 B`, `0.0` Exact FP32 Drift):**
   Implement and verify exact forward-pass invariance (`max_abs_err <= 1e-5` in FP32 before quantization, preserving `tie_word_embeddings=True` and `100%` standard `Qwen2ForCausalLM` inference!) for ALL 4 symmetries:
   - `(G1)` `input_layernorm` $\leftrightarrow$ `{q_proj, k_proj, v_proj}` diagonal gauge $D_{\mathrm{in}} \in \mathbb{R}_{>0}^{1536}$ (`SmoothQuant`-exact on RMSNorm).
   - `(G2)` `post_attention_layernorm` $\leftrightarrow$ `{gate_proj, up_proj}` diagonal gauge $D_{\mathrm{mlp}} \in \mathbb{R}_{>0}^{1536}$.
   - `(G3)` `q_proj` $\leftrightarrow$ `k_proj` **RoPE-commuting per-2D-pair scale gauge** $S_{qk} \in \mathbb{R}_{>0}^{2 \times 64}$ (scales `(2k, 2k+1)` pairs on `W_q, b_q` by $s$ and `W_k, b_k` by $s^{-1}$ across each GQA group — exact `0.0` drift!).
   - `(G4)` `v_proj` $\leftrightarrow$ `o_proj` **Exact $O(128)$ Walsh–Hadamard + Diagonal Head Gauge** ($W_{v,g}' = R_g^\top D_v^{-1} W_{v,g}$, $b_{v,g}' = R_g^\top D_v^{-1} b_{v,g}$, $W_{o,h}' = W_{o,h} D_v R_{g(h)}$ with $R_g = H_{128} \in O(128)$ — exact `0.0` drift, simulates Gemma-4 `v_norm` isotropization at `+0` FLOPs!).
   - Measure BEFORE vs AFTER: needle count (`cos_max_r4`), `A_16-BlockH4` vs `RTN-4.5` MSE ratio (baseline `1.7988x`), and live forward-pass KL / WT2 PPL on `Qwen2.5-1.5B-Instruct`!
   - Also analyze & document the exact **obstruction** for global residual Hadamard $H_{1536}$ under `tie_word_embeddings=True` + non-unit `final_norm` $\gamma_{\mathrm{final}}$ (Law 5 honesty — do NOT untie `lm_head`!).

2. **Angle B — Activation-Weighted Optimal `A_16` Group Scale Calibration (`s_g^*`, `+0 B` Storage, Identical `A_16` Kernel):**
   Using a disjoint general calibration slice (NEVER test sets!), optimize per-group scale multiplier $\alpha_g \in [0.80, 1.05]$ minimizing activation-weighted reconstruction error $\sum_{j \in g} \mathbb{E}[x_j^2] (W_{ij} - Q_{A_{16}}(W_{i,g}; \alpha_g s_g^{\max})_j)^2$. Verify whether `(Angle A + Angle B)` strictly cuts Step-0 `A_16` WT2 PPL & Countdown/GSM8K NLL before a single ES step!

3. **Angle C — Expanded Laminar Basin (`L10..26` vs `L10..23`) + `down_proj` (`8960`-wide FFN Write Surface):**
   Check Qwen2.5's measured `step_norm_rel` (`L24=0.427, L25=0.406, L26=0.406` are MORE laminar than `L21=0.493, L22=0.481, L23=0.458`!) and `state_turn` across `L0..27`. Test extending the steerable laminar band to **`L10..26`** (right up to the `L27=0.960` unembedding cliff) AND adding low-rank **`down_proj`** (`+0 B` in-loop `FT_PIWL`) alongside `q_proj`/`o_proj`.

4. **Angle D — Native Unquantized Continuous Valves (`RMSNorm γ` + `q/k/v.bias`, `+0 B` Architecture Change, Zero Voronoi Floor $\eta_{\mathrm{Voronoi}} \equiv 0$):**
   Qwen2.5 already contains `56` FP32/FP16 `RMSNorm` $\gamma$ vectors + `84` `q/k/v` FP32/FP16 bias vectors (`~280 KiB` native parameters) sitting OUTSIDE the `A_16` lattice — the exact Qwen analogue of Gemma-4's FP32 `layer_scalar` & sandwich norms. Co-evolve these continuous valves in the laminar basin alongside `+0 B` in-loop `FT_PIWL` `A_16` weights!

5. **Angle E — Hoisted `L0..9` (`35.7%` compute cut, `0.0` drift) + `Plastic_PhiD_QMC` + Multi-Task OOD-Safe Replay:**
   Reinvest hoisted compute into deeper/cleaner updates on disjoint Countdown-train + GSM8K-train + WT2-val KL guard, evaluated on exact same unseen `128`-item Countdown test + `64`-item GSM8K test + WT2 PPL as `Track S175f` (read `track-s175f-qwen-finale-hf/` once available for exact split parity!).

## 2. Preregistered Arms & Kill Gates (Lock in `PREREG_W22_SILIQWEN_REVFUNCTOR.json` Before GPU!)
- **Matched Arms (`3` seeds, `+0 B` sidecar, `0` SECDED, `< 6.5 GiB` VRAM):**
  1. `Q0_Raw_A16`: standard `SiliQuant A_16-BlockH4` baseline.
  2. `Q1_Gauge_Calib_A16`: `+0 B` exact $\mathcal{G}_{\mathrm{Qwen2}}$ (`G1..G4`) + activation-weighted `s_g^*` (Step-0 base improvement, zero ES!).
  3. `Q2_Baseline_L10_23_QO`: `S175f`-equivalent (`L10..23` `q/o`, `+0 B` `FT_PIWL`, `Plastic_PhiD_QMC`, OOD-safe replay, hoisted `L0..9`).
  4. `Q3_SiliQwen_Full`: `Q1` gauge+calib base + `L10..26` laminar basin + `q/o + down_proj` `+0 B` `FT_PIWL` + native continuous `RMSNorm γ + q/k/v.bias` valves + hoisted `L0..9` + `Plastic_PhiD_QMC` + OOD-safe replay.
  *(Include clean ablation check separating `Q1` base lift from `Q3` ES lift so every single component's marginal contribution is honestly quantified!)*
- **Kill Gates:**
  - `KG-SQ1` (Exact Gauge Parity): All 4 gauges `(G1..G4)` pass FP32 exact equivalence (`max_abs_err <= 1e-5`, `tie_word_embeddings=True`) AND `Q1_Gauge_Calib_A16` strictly beats `Q0_Raw_A16` on base WT2 PPL + Countdown/GSM8K NLL (`+0 B` overhead, `0` SECDED).
  - `KG-SQ2` (Hoist Parity): `L0..9` hoist parity `<= 1e-5` & `>= 1.35x` rollout speedup.
  - `KG-SQ3` (Flagship Dominance): `Q3_SiliQwen_Full` strictly beats BOTH `Q0_Raw_A16` AND `Q2_Baseline_L10_23_QO` on held-out `128`-item Countdown GT NLL across `3/3` seeds (with `+0 B` sidecar, `0` SECDED, WT2 drift `<= +0.10` vs `Q0`, AND unseen `64`-item GSM8K non-regression `<= +0.005` vs `Q0`!).

## 3. Deliverables
- `track-s182c-siliqwen-revfunctor/{PREREG_W22_SILIQWEN_REVFUNCTOR.json,QWEN_REVERSE_FUNCTOR_SILIQWEN.md,s182c_siliqwen_revfunctor.py,test_s182c_stage1.py,STAGE1_VERDICT.json,STAGE1_REPORT.md}`.
- Stage winning `+0 B` `siliquant-hf-v1` candidate strictly outside `expedition/` at `$HOME/hf-releases/staging-siliqwen-1.5b/` (`upload_authorized=false`, ready for non-Claude external audit + final HF publish as `ahrazzle/SiliQwen-1.5B`).
- Verify `3x -I` bit-identical selftest, `0` bare asserts, `aletheia audit-check --safety-scan --strict-unseeded --strict-ancestors PASS`, `nvidia-smi < 50 MiB`. Post concise `<= 10`-line `[done]` receipt to `@coordinator`, then park for `SOP-17` retirement.
