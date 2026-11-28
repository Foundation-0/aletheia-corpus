# Track S183c (`EXP-Q82`) — `Inkling-2-Mini` Form A (`ahrazzle/SiliInkling-2-Mini-FormA`) Architecture

- **Track / Queue / Target:** `TRACK-S183C` / `EXP-Q82` / `thinkingmachines/Inkling-2-Mini` (`26.39B` total, `26.07B` text, `5.35B` active @ 3 passes, `apache-2.0`) $\to$ **`ahrazzle/SiliInkling-2-Mini-FormA`** (`$HOME/hf-releases/SiliInkling-2-Mini-FormA/`, `upload_authorized=false`)
- **Governance & Execution Invariants:** `Invariant 9`, `SOP-12`, `SOP-17`, `SOP-20`, `SOP-22`, `WEIGHTS=0` inside `expedition/`, `0` bare `assert`s, `$HOME`-only paths, `3x -I` bit-identical CPU suite, `NO-CLAUDE-ON-RL-OR-INFERENCE`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

---

## 1. Design Contract: Maximal Standard-Stack Drop-In Flagship

Form A pushes `thinkingmachines/Inkling-2-Mini` (`24` physical layers, `[6, 18) x 3` looped core = `48` logical applications, `128` routed experts/layer top-`8`, `h = 2304`, `24Q / 8KV`, `d_h = 128`) as far as mathematically possible while remaining **100% compatible with standard `transformers` (`Inkling2LoopForConditionalGeneration` / `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True)`)** and **`siliquant-hf-v1`**:

1. **Exact Zero-Drift Compatibility-Preserving Quantization (`Form A` Wire):**
   - Full `24L` layer-by-layer streaming `SiliQuant A_16-BlockH4` converter (`< 4 GiB` peak RSS, `0` `[16,11,4]` Extended Hamming SECDED syndrome errors, `0` OOB groups, `3.18x–5.29x` MSE advantage over RTN verified in `S183b`).
   - **Zero-Drift `Inkling2Loop` Gauge Group (`0.0` FP64 / exact BF16 norm-folded invariance):**
     - **`(G1)` `input_layernorm ↔ attn`:** On sliding layers (`L_id not in {5,11,17,23}`), `attn_norm.weight` equilibrates against ALL 6 consumers `{wq_du, wk_dv, wv_dv, wr_du, gate_attn, attn_sink_proj}` via BF16-exact norm folding ($d^{\mathrm{ex}} = \gamma / \mathrm{bf16}(\gamma / d)$). On full-attention layers (`{5, 11, 17, 23}`), the split norms `{q, k, v}_input_norm.weight` equilibrate independently against `{wq_du, wr_du, gate_attn, attn_sink_proj}`, `{wk_dv, k_sconv.weight_proj}`, and `{wv_dv, v_sconv.weight_proj}` respectively.
     - **`(G2)` `v ↔ o` (`wv_dv ↔ wo_ud`):** In `Inkling2Loop`, `v_proj` applies per-channel `v_sconv` + per-KV-head `Inkling2LoopUnweightedRMSNorm` (`use_value_norm_no_gamma=True`) and `o_proj` applies elementwise `sigmoid(gate_attn(h))` before `wo_ud` (`[2304, 3072]`). Intra-KV-head signed permutation $(\pi_g, \sigma_g)$ ($\sigma_{g,c} \in \{\pm 1\}$ + within-head `Block-H4` quad-balancing $\pi_g$ for each KV head $g \in \{0..7\}$) applied coherently to `wv_dv` rows, `v_sconv` channels (`weight` / `static_w`), `gate_attn` rows (`3` Q-heads/group), and `wo_ud` columns commutes identically with `v_sconv`, `UnweightedRMSNorm`, `repeat_kv`, and `sigmoid(gate_attn)` (`0.0` FP64 algebraic drift; bitwise `0.0` in `sign_exact` mode!).
     - **`(G3)` `post_attention_layernorm ↔ MoE`:** `mlp_norm.weight` equilibrates against `{mlp.gate.weight}` AND ALL `128` experts' `{mlp.experts.gate_up_proj}` input columns via BF16-exact norm folding (accumulating column second moments in `9 KB` across `16`-expert streaming chunks).
     - *(Law-5 Obstruction — RoPE $Q \leftrightarrow K$ & Global Residual $H_{2304}$):* `Inkling2Loop` replaces RoPE with `L2Clip(22.6274)` on both `Q` and `K` and has untied/weighted norms (`embed_norm`, `attn_res`, `sconv`), obstructing continuous `Q <-> K` scaling and global $H_{2304}$ rotation at `+0 B`.
   - **Protecting `L20..23` `MXFP8` Exit Cliffs & Keeping All `168` `BF16` Loop Tensors Unquantized:**
     - Keeps all **`168` (`12 x 14`) loop-core tensors** in `[6, 18)` (`144` `controllers.{attn,k,v,mlp}.{down,forget,gain}_weight` + `12` `attn.wo_ud.weight` + `12` `mlp.gate.weight` = `116,785,152` params, `222.75 MiB` `BF16`) completely unquantized (`13x` rank-4 spectral concentration on `controllers.*`; $\eta_{\mathrm{Voronoi}} \equiv 0$).
     - Supports `H1` baseline (`L20..23` @ `3.0 bpw`: **`10,798,917,024 B = 10.0573 GiB <= 10.1 GiB`** total text wire), **`FormA_Exit45`** (`168` `BF16` + `L20..23` @ `4.5 bpw`: **`10,759,099,296 B = 10.0202 GiB <= 10.1 GiB` active compute wire**, `10.8829 GiB` w/ `883.4 MiB` Host-RAM `embed`, `3.25 bpw` expert avg, `3.23x` better MSE than RTN), and **`FormA_ExitMXFP8`** (`168` `BF16` + `L20..23` native `MXFP8` `8.25 bpw`, `0.0` exit re-quantization drift, `11.8000 GiB` compute / `12.6627 GiB` text total).

2. **`HYST_2` `3x` Loop-Weighted Hot/Cold Expert Cache (Drop-In Compatible):**
   - Budget on `8 GiB` RTX 3080 (`6.5 GiB = 6,979,321,856 B` usable cap @ `T=4096` `48`-layer KV+Conv = `305,823,744 B` + `256 MiB` scratch):
     - Shared pinned VRAM backbone = `821,744,544 B` (`783.7 MiB`, including `168` `BF16` loop tensors), leaving **`5,583,318,112 B` (`5.200 GiB`)** for hot experts.
     - Under **`HYST_2`** (`theta_hi`, `theta_lo`, `MIN_ONTIME = 4` steps, Kirchhoff `B_ext^T I_ext = 0`, **`3x` pass-multiplicity weight on `[6, 18)`**):
       - **`FormA_H1_CtrlBF16` (`3.0 bpw`):** `1,869 / 3,072` hot slots (`117/128` loop, `38/128` prefix, `39/128` exit) $\implies$ **`93.31%` weighted Zipf-1 hit** (`91.16%` uniform reference at `79/128`).
       - **`FormA_Exit45` (`L20..23 4.5 bpw`):** `1,817 / 3,072` hot slots (`117/128` loop, `38/128` prefix, `39/128` `L18..19`, `26/128` `L20..23`) $\implies$ **`92.70%` weighted Zipf-1 hit**.
       - **`FormA_ExitMXFP8` (`L20..23` native `MXFP8`):** `1,771 / 3,072` hot slots (`117/128` loop, `38/128` prefix, `39/128` `L18..19`, `14/128` `L20..23`) $\implies$ **`91.79%` weighted Zipf-1 hit**.
     - Cold experts stay resident in Host RAM (`<= 6.2 GiB` cold pool) with seamless CPU fallback in `SiliquantInkling2MoE.forward`, allowing standard `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True)` execution on an `8 GiB` RTX 3080 (`0` NVMe decode paging).

3. **Stage-0 `L17` Exact-Nullspace `FP-Solve` + `P224c` `RiccatiDecoupling` + Zero-Backprop `FT_PIWL` (`0` of `24.46B` Experts Touched!):**
   - **Curing `P223a`'s `L17` Rank-1 `75.54%` 4-Pass Collapse Wall:**
     - `P223a` (`main/rse_looper`) suffers from wrong key names (`q_message_gate.*` / `self_attn.o_proj.linear`), soft-penalty leakage (`lam_keep * G_keep` leaks `1350/13309` onto passes `1..3`), and zero contraction guarantee.
     - Form A deploys **`S97` Householder QR Exact-Nullspace `FP-Solve`** strictly on verified `Inkling2Loop` keys (`168` `BF16` tensors in `[6, 18)`): computing orthonormal basis $Q_k$ of calibration passes `1..3` activations $X_{\mathrm{keep}}$, forming exact projector $P_\perp = I - Q_k Q_k^\top$, solving $G_{\mathrm{edit},\perp} \Delta W_{\mathrm{raw}}^\top = \frac{1}{N_e} X_{\mathrm{edit},\perp}^\top \Delta Y$ via Cholesky, and projecting $\Delta W_\perp = \Delta W_{\mathrm{raw}} P_\perp$ so $\|X_{\mathrm{keep}} \Delta W_\perp^\top\|_F = 0$ (leak `<= 1e-6`).
   - **`P224c` `RiccatiDecoupling` + `S164` + `S96` Contraction Guard (`K=3 -> K=4, 5`):**
     - Enforces $\hat{\rho}_p = \|h^{(p)} - h^{(p-1)}\|_2 / \|h^{(p-1)} - h^{(p-2)}\|_2 < \rho_* = (\sqrt{5}-1)/2 \approx 0.618034$ (`G_3(\rho) <= 2.0`), `S164` step ratio $s_p < 1.5$, and `L17` exit cosine $\cos(h^{(p-1)}, h^{(p)}) \ge 0.75$ across `K = 3, 4, 5`, unlocking stable extended test-time reasoning depth at `+0 B` bulk weights.
   - **Zero-Backprop Co-Optimization on `168` `BF16` Tensors (`\eta_{\mathrm{Voronoi}} \equiv 0`):**
     - Hoists `embed + L0..5` once per batch (`1/8` logical skip, `1/4` physical expert skip, `81.1%` active rollout experts in VRAM);
     - Uses **`LOO-ROLL`** (`1` eval per direction against $\bar{r}_{-i}$) + **`Plastic_PhiD_QMC`** ($\phi_{64}^{65}=\phi_{64}+1$ on rank-64 gates, `D_4` 24-cell / `2I` 600-cell on rank-4 factors of `wo_ud`/`mlp.gate`) + **`FT_PIWL`** conditional anti-windup across `BF16` commits (`0` of `24.46B` experts modified) + multi-task OOD-safe fitness (Countdown + GSM8K + WT2 KL guard + disjoint calibration clamp).

---

## 2. Falsifiable Stage-1 / Stage-2 Kill Gates (`KG-IA1..KG-IA4`)

1. **`KG-IA1` (Form A Wire, Zero-Drift Gauges, `168` `BF16` Preservation, & `0` SECDED):**
   - Full `24L` streaming `A_16-BlockH4` + `L20..23` exit protection + `168` unquantized `BF16` tensors achieves `peak_rss_gib <= 4.0` (hard cap `<= 15.0`), `total_syndrome_errors == 0`, `total_oob_groups == 0`, exact `Inkling2Loop` `(G1..G3)` gauge `max_abs_err <= 1e-5` (FP64 `<= 1e-12`), `H1` / `FormA_Exit45` compute wire `<= 10.1 GiB`, and `0` of `24,461,180,928` experts touched by post-training (`FAIL` $\implies$ `KILL_FALSIFIED`).
2. **`KG-IA2` (`HYST_2` `3x` Loop-Weighted Hot/Cold Cache & Drop-In `8 GiB` Residency):**
   - `HYST_2` (`MIN_ONTIME=4`, `3x` weight on `[6,18)`) stays within `<= 6.5 GiB` VRAM @ `T=4096`, achieves `>= 85%` expert hit rate (`>= 91.7%` Zipf-1 weighted across all Form A wire variants), reduces route chatter `>= 60%` vs LRU with `0` Kirchhoff byte-balance violations, and reloads cleanly via `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True)` with `0.0` reload diff (`FAIL` $\implies$ `KILL_FALSIFIED`).
3. **`KG-IA3` (Stage-0 `L17` QR Exact-Nullspace `FP-Solve` & `RiccatiDecoupling` `K=3->5` Contraction):**
   - `S97` QR exact-nullspace `FP-Solve` achieves `keep_leak_rel <= 1e-6` (strictly beating soft-penalty `FP-Solve`), restores `L17` 4-pass cosine `>= 0.85`, and satisfies $\hat{\rho}(M_{\mathrm{loop}}) < 0.6180$ and $s_p < 1.5$ across `K = 3, 4, 5` with `3`-pass `WT2` drift `<= +0.01` nats (`FAIL` $\implies$ `KILL_FALSIFIED`).
4. **`KG-IA4` (Frozen-`L0..5` Hoisted `LOO-ROLL + Plastic_PhiD_QMC + FT_PIWL` on `168` `BF16` Tensors):**
   - Exact `L0..5` prefix hoist matches unhoisted forward `<= 1e-5` (`1/8` logical skip, `1/4` physical expert skip), `0 B` backprop, `0` expert edits, multi-task Countdown + GSM8K improvement over `FormA_Base` with `WT2_test` drift `<= +0.02` nats across seeds, `torch.cuda.memory_allocated() == 0` teardown, and `upload_authorized=false` (`FAIL` $\implies$ `KILL_FALSIFIED`).
