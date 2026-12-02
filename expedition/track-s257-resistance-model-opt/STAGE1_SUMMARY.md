# EXP-Q125 (Track S257) Stage-1 Seal Summary: Physical Path of Least Resistance for Model Optimization

- **Status:** `STAGE1_SEALED — 3/3 BLINDED EXTERNAL AUDITS PASS (0 P0 / 0 P1)`
- **Date:** `2026-12-01` (`2026-12-02T00:15Z`)
- **Track / Experiment:** `Track S257` / `EXP-Q125`
- **Novelty Tag (Law 4):** `N0` — *Controlled synthesis and local CPU empirical baseline characterization; prior art explicitly credited across all three arms. Any `N1` claim requires Stage-2 high-VRAM GPU scale-up (`Qwen/Qwen3.5-9B`, `google/gemma-4-12B-it`, `google/gemma-4-26B-A4B-it`) and independent blinded Pareto verification.*
- **Compute / Scale Boundary (Explicit Scope Disclosure):** Pure Python stdlib CPU-only local pilot (`<300 MiB` RAM, zero GPU weight loads, zero PyTorch/CUDA training) anchored to real Track S254 micro-model datasets/weights (`m5-lean-triage`, `m6-harness-oracle`), controlled synthetic stress tests (`zipf_regime8`, rotated $\kappa=10^4$ quadratic, Rosenbrock canyon), and measured `EXP-Q124` i9-11900H AVX2 cache/roofline hardware constants.
- **Anti-Monoculture Verification (SOP-11, Zero Claude on RL/Inference/Model-Opt):** All three arms passed independent blinded external CLI audits using non-Gemini, non-Claude model families (`vibe / mistral-large-4-0` on Arms 1–2; `muse / muse-wonder-full-1.0` on Arm 3), with all R1/R2 P2 findings remediated to `DEFECTS: NONE` on Arms 2 and 3.

---

## 1. Executive Synthesis Across All Three Arms

| Arm | Core Operator | Pilot Verdict | Kill Gates | Blinded External Audit | Key Verified Quantitative Result (Disk-Verified) | Honest Scope & Obstruction Disclosure (`N0`) |
|---|---|---|---|---|---|---|
| **Arm 1** (`arm1_plaplacian_moe`) | Turbulent $p=3$ back-pressure MoE routing + $p \to 1^+$ *Physarum* continuous pruning | **`PARTIAL`** | `KG_0=PASS`, `KG_1=PARTIAL`, `KG_2=PASS`, `KG_3=PASS` | **`PASS`** (`vibe / mistral-large-4-0`, `0 P0 / 0 P1 / 2 P2`) | **Exact-$\mathbb{Q}$:** Q1a/Q1b/Q1c/Q2 all `True` (32-token max share `1/2 -> 11/64`, active `2/8 -> 8/8`). **Pruning (`KG_2=PASS`):** *Physarum* beats L1 magnitude at 75% sparsity by **`+0.0243` F1** (`0.5212` vs `0.4969`, M6) and **`+0.0974` F1** (`0.7270` vs `0.6296`, Zipf), and beats random by `+0.1358` / `+0.1915`. | **`KG_1=PARTIAL`:** Integral turbulent wall resistance drives train CV to `0.0409` (M6) / `0.0104` (Zipf) with `0` aux loss & `8/8` active experts, but static train-end freeze exhibits distribution-shift test CV rise (`0.4662` vs B0 `0.3908` on Zipf; M6 F1 `-0.0497` vs B0, test CV `0.4977` vs B2+0.05 `0.4960`). `p=1.5` outperforms `p=3` on M6 (`0.6442` F1 / `0.4891` CV). Pure-stdlib micro-scale (`7,344` / `3,944` params). |
| **Arm 2** (`arm2_impedance_quant`) | Silicon-impedance series–parallel mixed-precision quantization (exact-$\mathbb{Q}$ KKT water-filling) | **`PASS`** | **`6/6 PASS`** (`KG2_1..KG2_6` all `True`) | **`PASS — DEFECTS: NONE`** (`vibe / mistral-large-4-0` R3, `0 P0 / 0 P1 / 0 P2`) | **Exact-$\mathbb{Q}$:** Kirchhoff/Tellegen/Möbius/KKT residuals exact `0` (`R_total=16/3`, serial `7.89b` > parallel `2.94b`). **3-bpw KL vs FP32:** Part A SP-ResNet **`-84.98%` vs B0 / `-50.59%` vs B1** (`0.002243` vs `0.014934` / `0.004539`); M5 bank **`-39.15%` vs B0 / `-19.87%` vs B1**; M6 bank **`-41.24%` vs B0 / `-77.12%` vs B1**. **L1d Pin (`49,132 B <= 49,152 B`):** KL `-68.96%` vs L2-spilling B0-3b (`0.004636` vs `0.014934`) + **`2.046x`** memory-transfer speedup (`352.8 -> 172.5 ns`). R5 inverted collapse `9.63x..36.10x`. | **Roofline honesty:** At 120K-param AVX2 CPU scale, INT8 matvecs remain compute-bound (`t_roof = 1875.8 ns`, roofline speedup `1.00x`); the `2.046x` drop is working-set memory-transfer impedance across the i9-11900H `L2 -> L1d` cliff (`147.79 -> 284.90 GB/s`), directly relevant to memory-bandwidth-bound LLM decode on GPU. |
| **Arm 3** (`arm3_physarum_es`) | *Physarum* conductance-guided anisotropic zeroth-order / `LoRA-ES` | **`PASS`** | **`6/6 PASS`** (`KG3_1..KG3_6` all `True`) | **`PASS — DEFECTS: NONE`** (`muse / muse-wonder-full-1.0` R2, `0 P0 / 0 P1 / 0 P2`) | **Exact-$\mathbb{Q}$:** Exact zero-trace & SPD positivity (`mass 2->7`, valley/wall `19x`). **Matched-budget 5-seed eval savings vs B0:** A1 ($\kappa=10^4$ quad) **`-26.48%`** (`1470.4` vs `2000.0`, hit `1.00` vs `0.00`, loss `0.5229x` B0 / `0.8182x` B1); A2 (Rosenbrock) **`-68.67%`** (`752.0` vs `2400.0`, `-53.44%` vs B1, loss `0.0063x` B0); B (M6 rank-4 `LoRA-ES`, `d=384`) **`-59.68%`** (`483.8` vs `1200.0`, held-out F1 **`0.7502`** vs Q2 base `0.7042` / FP32 `0.7520`). R5 inverted degrades `2.01x` (A1) / `17.21x` (A2); white-noise control stable (`0.137` vs `0.171` max norm). | **Sample-limited attribution (Law 4):** On high-$N/d$ valleys (`A1: 31.2`, `A2: 75.0`), SPD curvature-conductance cleanly separates walls from valleys (`2.01x` / `17.21x` R5 degradation). On low-$N/d$ `LoRA-ES` (`d=384, N/d=3.1`), reflected back-pressure + momentum supplies most of the `59.68%` query saving over B0, while rank-block flux coherence contributes a smaller consistent edge over R5 (`0.1759` vs `0.1771` train, `1.9x` tighter std, `+1.41` pp held-out F1). Zero unbudgeted evals proven by spy test. |

---

## 2. Detailed Verified Metric Tables

### 2.1 Arm 1 — Fluid $p$-Laplacian MoE Routing (`KG_1=PARTIAL`) & *Physarum* Pruning (`KG_2=PASS`)

Matched controls: $E=8$ experts, top-$2$ routing, `ReLU^2` FFN ($d_h=16$), seeds `[42, 137, 2026]`, bit-identical init/batch order, train-only feature fitting, frozen training-end router state at test time, zero auxiliary loss on `M_turbulent_*`.

#### A. Router Comparison (3-Seed Mean ± Std)

| Benchmark | Router | Test Macro-F1 | Test Acc | Test Load CV | Train Load CV | Max Share | Active (/8) |
|---|---|---:|---:|---:|---:|---:|---:|
| `m6_harness_oracle` (`593/137/182`, `7,344` params) | `B0_softmax_naive` | `0.6495 ± 0.0154` | `0.7051 ± 0.0202` | `0.7602 ± 0.0796` | `0.7663 ± 0.1216` | `0.2546` | `6.00` |
| `m6_harness_oracle` | `B1_softmax_aux` | `0.6391 ± 0.0209` | `0.6923 ± 0.0162` | `0.5484 ± 0.0568` | `0.1877 ± 0.0051` | `0.2601` | `8.00` |
| `m6_harness_oracle` | `B2_router_bias` | `0.6189 ± 0.0025` | `0.6868 ± 0.0045` | `0.4460 ± 0.0621` | `0.0423 ± 0.0013` | `0.2482` | `8.00` |
| `m6_harness_oracle` | `M_turbulent_p3` | `0.5998 ± 0.0106` | `0.6648 ± 0.0119` | `0.4977 ± 0.1009` | `0.0409 ± 0.0102` | `0.2445` | `8.00` |
| `m6_harness_oracle` | `M_turb_p3_prop` (diag) | `0.6225 ± 0.0164` | `0.6868 ± 0.0179` | `0.4766 ± 0.0414` | `0.2498 ± 0.0461` | `0.2463` | `8.00` |
| `m6_harness_oracle` | `M_turbulent_p1.5` | `0.6442 ± 0.0130` | `0.6996 ± 0.0137` | `0.4891 ± 0.0585` | `0.0294 ± 0.0061` | `0.2418` | `8.00` |
| `m6_harness_oracle` | `R5_inverted_pressure` | `0.6423 ± 0.0149` | `0.6923 ± 0.0162` | `1.7321 ± 0.0000` | `1.7321 ± 0.0000` | `0.5000` | `2.00` |
| `m6_harness_oracle` | `R5_shuffled_labels` | `0.1714 ± 0.0143` | `0.2454 ± 0.0026` | `0.5479 ± 0.0223` | `0.0530 ± 0.0024` | `0.2582` | `8.00` |
| `zipf_regime8` (`960/320/480`, `3,944` params) | `B0_softmax_naive` | `0.8829 ± 0.0059` | `0.8840 ± 0.0055` | `0.3908 ± 0.1046` | `0.5455 ± 0.0652` | `0.2059` | `7.67` |
| `zipf_regime8` | `B1_softmax_aux` | `0.8651 ± 0.0138` | `0.8660 ± 0.0130` | `0.3421 ± 0.0535` | `0.1784 ± 0.0689` | `0.1847` | `8.00` |
| `zipf_regime8` | `B2_router_bias` | `0.8714 ± 0.0079` | `0.8729 ± 0.0074` | `0.4149 ± 0.0424` | `0.0219 ± 0.0093` | `0.2028` | `8.00` |
| `zipf_regime8` | `M_turbulent_p3` | `0.8734 ± 0.0044` | `0.8743 ± 0.0043` | `0.4662 ± 0.0073` | `0.0104 ± 0.0016` | `0.2156` | `8.00` |
| `zipf_regime8` | `M_turb_p3_prop` (diag) | `0.8774 ± 0.0109` | `0.8785 ± 0.0103` | `0.3573 ± 0.1173` | `0.2001 ± 0.0539` | `0.1906` | `8.00` |
| `zipf_regime8` | `M_turbulent_p1.5` | `0.8801 ± 0.0076` | `0.8812 ± 0.0074` | `0.4755 ± 0.0097` | `0.0238 ± 0.0081` | `0.2142` | `8.00` |
| `zipf_regime8` | `R5_inverted_pressure` | `0.8707 ± 0.0079` | `0.8715 ± 0.0080` | `1.7321 ± 0.0000` | `1.7321 ± 0.0000` | `0.5000` | `2.00` |
| `zipf_regime8` | `R5_shuffled_labels` | `0.2485 ± 0.0350` | `0.2493 ± 0.0357` | `0.4257 ± 0.0822` | `0.0324 ± 0.0104` | `0.2153` | `8.00` |

#### B. Phase 1b *Physarum* Continuous Pruning vs Static L1 Magnitude & Random (`KG_2=PASS`, 0 Post-Prune FT)

| Benchmark (Unpruned `M_turbulent_p3`) | Pruning Method | 25% Sparsity F1 | 50% Sparsity F1 | 75% Sparsity F1 | Mean F1 (25–75%) | 75% Sparsity Acc |
|---|---|---:|---:|---:|---:|---:|
| `m6_harness_oracle` (`0.5998` F1) | **`M_physarum_prune`** | `0.6021 ± 0.0076` | `0.6108 ± 0.0185` | **`0.5212 ± 0.0457`** | **`0.5780`** | **`0.6026`** |
| `m6_harness_oracle` | `B0_magnitude_prune` | `0.6023 ± 0.0135` | `0.5948 ± 0.0132` | `0.4969 ± 0.0422` | `0.5647` | `0.5183` |
| `m6_harness_oracle` | `B1_random_prune` | `0.5272 ± 0.0362` | `0.4847 ± 0.0392` | `0.3853 ± 0.0455` | `0.4657` | `0.4927` |
| `zipf_regime8` (`0.8734` F1) | **`M_physarum_prune`** | `0.8728 ± 0.0025` | `0.8496 ± 0.0091` | **`0.7270 ± 0.0365`** | **`0.8164`** | **`0.7264`** |
| `zipf_regime8` | `B0_magnitude_prune` | `0.8742 ± 0.0056` | `0.8184 ± 0.0296` | `0.6296 ± 0.0245` | `0.7740` | `0.6326` |
| `zipf_regime8` | `B1_random_prune` | `0.7355 ± 0.0441` | `0.6126 ± 0.0233` | `0.5354 ± 0.0146` | `0.6278` | `0.5500` |

*Arm 1 Audit P2 Remarks (non-blocking):* (1) `exact_q_oracle.py:236` checks non-strict `inv_max >= naive_max` for Q1b R5-inverted max share, compensated by strict `inv_phi3 > turb_phi3` (`:238`); (2) `ARM1_REPORT.md` omitted the pure-stdlib CPU scale bound (explicitly stated in `PREREG_Q125.md` §3.2 and restated above).

---

### 2.2 Arm 2 — Silicon-Impedance Series–Parallel Mixed-Precision Quantization (`6/6 PASS`)

Hardware anchor (`EXP-Q124`): `11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz` (`L1d = 49,152 B @ 284.90 GB/s`, `L2 = 1,310,720 B @ 147.79 GB/s`, `L3 = 25,165,824 B @ 57.13 GB/s`, `DRAM @ 22.33 GB/s`, INT8 MAC `128.94 GOP/s`).

#### A. Part A — Multi-Block Series–Parallel ResNet (`120,928` weights, 3 seeds, `3,106` M5 test theorems; FP32 F1 `0.4788`, NLL `0.9007`)

| Regime | Policy | Max bpw | Test Macro-F1 | Test NLL | KL to FP32 | SQNR (dB) | Serial b / Parallel b | KL Delta vs B0 / B1 |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `bpw_4` | `B0_uniform` | `4.000` | `0.4628 ± 0.0258` | `0.9093` | `0.003650` | `20.41` | `4.00 / 4.00` | baseline |
| `bpw_4` | `B1_sensitivity_only` | `3.986` | `0.4774 ± 0.0193` | `0.9004` | `0.000139` | `18.00` | `7.17 / 3.25` | `-96.19%` / — |
| `bpw_4` | **`M_impedance_sp`** | `3.986` | **`0.4787 ± 0.0222`** | `0.9016` | **`0.000088`** | `15.52` | `8.00 / 3.06` | **`-97.60%` / `-37.03%`** |
| `bpw_4` | `R5_inverted_sp` | `4.000` | `0.4418 ± 0.0439` | `0.9629` | `0.084589` | `6.82` | `2.75 / 4.44` | collapses (`>960x` M) |
| `bpw_3` | `B0_uniform` | `3.000` | `0.4959 ± 0.0201` | `0.9014` | `0.014934` | `13.79` | `3.00 / 3.00` | baseline |
| `bpw_3` | `B1_sensitivity_only` | `2.987` | `0.4833 ± 0.0110` | `0.9061` | `0.004539` | `12.57` | `6.00 / 2.38` | `-69.61%` / — |
| `bpw_3` | **`M_impedance_sp`** | `2.987` | `0.4776 ± 0.0208` | `0.9028` | **`0.002243`** | `11.22` | `7.00 / 2.25` | **`-84.98%` / `-50.59%`** |
| `bpw_3` | `R5_inverted_sp` | `3.000` | `0.4529 ± 0.0419` | `0.9473` | `0.080978` | `6.80` | `2.58 / 3.19` | **`36.10x` worse than M** |

#### B. L1d Cache-Cliff Pinning (`<= 49,152 B` L1d Residency vs `52,144 B` L2-Spilling Uniform 3-bit)

| Policy | Cache Tier | Max WS Bytes | Test Macro-F1 | Test NLL | KL to FP32 | Mem Transfer (ns) | Mem Speedup vs B0-3b | Roofline (ns) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `B0_uniform (3-bit)` | `L2` | `52,144` | `0.4959` | `0.9014` | `0.014934` | `352.8` | `1.00x` | `1875.8` |
| `B1_l1d_fisher` | `L1d` | `49,132` | `0.4562` | `0.9106` | `0.006668` | `171.9` | `2.05x` | `1875.8` |
| **`M_impedance_sp_l1pin`** (`2.801` payload bpw) | **`L1d`** | **`49,132`** | `0.4785` | `0.9021` | **`0.004636`** | **`172.5`** | **`2.046x`** | `1875.8` (`1.00x`) |

#### C. Part B — Real Exported Track S254 FP32 Weight Banks (`bpw_3` & `bpw_4`)

| Exported Bank | Regime | `B0_uniform` KL | `B1_sensitivity` KL | **`M_impedance_sp` KL** | `R5_inverted` KL | M KL Reduction vs B0 / B1 (R5 Ratio) |
|---|---|---:|---:|---:|---:|---|
| `m5-lean-triage` (`232,064` params, `3,106` test, `L2`) | `bpw_4` | `0.000854` | `0.001215` | **`0.000517`** (`F1 0.4681`) | `0.021463` | `-39.46%` / `-57.45%` (`41.51x`) |
| `m5-lean-triage` | `bpw_3` | `0.005726` | `0.004348` | **`0.003484`** (`F1 0.4561`) | `0.033541` | **`-39.15%` / `-19.87%`** (`9.63x`) |
| `m6-harness-oracle` (`86,832` params, `182` test, `L1d`) | `bpw_4` | `0.001880` | `0.001175` | **`0.001101`** (`F1 0.7561`) | `0.081192` | `-41.44%` / `-6.30%` (`73.74x`) |
| `m6-harness-oracle` | `bpw_3` | `0.010633` | `0.027304` | **`0.006248`** (`F1 0.7486`) | `0.111982` | **`-41.24%` / `-77.12%`** (`17.92x`) |

---

### 2.3 Arm 3 — *Physarum* Conductance-Guided Anisotropic ES (`6/6 PASS`)

5 seeds `[42, 137, 2026, 777, 999]`; strictly matched `BudgetedObjective` forward-evaluation count with zero unbudgeted objective calls (`test_zero_unbudgeted_evals_spy_across_suite` verified in R2 audit).

| Benchmark (Budget / Target) | Method | Objective (Mean ± Std) | Held-Out Test Metric | Hit Rate | Capped Mean Evals | Delta vs `B0` / `B1` |
|---|---|---:|---|---:|---:|---|
| **A1** Rotated Quad (`d=64, \kappa=10^4`, `2000` / `220.0`) | `B0_isotropic_es` | `338.211 ± 2.199` | — | `0.00` | `2000.0` | baseline |
| **A1** | `B1_iso_adam_es` | `216.139 ± 22.404` | — | `0.60` | `1827.8` | `-8.61%` evals |
| **A1** | **`M_physarum_es`** | **`176.851 ± 26.258`** | — | **`1.00`** | **`1470.4`** | **`-26.48%` evals vs B0; loss `0.5229x` B0 / `0.8182x` B1** |
| **A1** | `R5_inverted_conductance` | `355.875 ± 8.160` | — | `0.00` | `2000.0` | **`2.012x` worse than M** |
| **A2** Rosenbrock Canyon (`d=32`, `2400` / `150.0`) | `B0_isotropic_es` | `4923.153 ± 136.932` | — | `0.00` | `2400.0` | baseline |
| **A2** | `B1_iso_adam_es` | `32.927 ± 0.318` | — | `1.00` | `1615.0` | `-32.71%` evals |
| **A2** | **`M_physarum_es`** | **`31.042 ± 0.577`** | — | **`1.00`** | **`752.0`** | **`-68.67%` evals vs B0 (`-53.44%` vs B1); loss `0.0063x` B0** |
| **A2** | `R5_inverted_conductance` | `534.101 ± 138.275` | — | `0.00` | `2400.0` | **`17.206x` worse than M** |
| **B** M6 Rank-4 `LoRA-ES` (`d=384`, `1200`; Q2 base NLL `0.7804`, F1 `0.7042`; FP32 F1 `0.7520`) | `B0_isotropic_es` | `0.2830 ± 0.0020` | Test NLL `0.7815`, F1 `0.7028` | — | `1200.0` | baseline |
| **B** | `B1_iso_adam_es` | `0.1879 ± 0.0047` | Test NLL `0.6643`, F1 `0.7222` | — | `746.0` | `-37.83%` evals |
| **B** | **`M_physarum_es`** | **`0.1759 ± 0.0032`** | **Test NLL `0.6835`, F1 `0.7502`, Acc `0.8044`** | — | **`483.8`** | **`-59.68%` evals vs B0; `-0.0980` test NLL vs B0** |
| **B** | `R5_inverted_conductance` | `0.1771 ± 0.0061` | Test NLL `0.7064`, F1 `0.7361`, Acc `0.7989` | — | `466.8` | `+0.0012` train, `1.9x` higher std, `-0.0141` F1 vs M |

- **R5 White-Noise Control (`f ~ N(0, 1)`):** `passed=True`, `no_divergence=True` (max norm `M=0.137` vs `B0=0.171`), `no_spurious_win_vs_b0=True` (`-2.961` vs `-2.961`).

---

## 3. Complete Disk-Verified SHA-256 Manifest

All digests verified directly from disk prior to Stage-1 seal (`0` `.pyc`/`.npy`/weight/ELF files anywhere inside `track-s257-resistance-model-opt/`).

### 3.1 Preregistration, Interposition & PI Spec

| Artifact Path (relative to `expedition/`) | SHA-256 |
|---|---|
| `scratch/PI_INSIGHT_RESISTANCE_MODEL_OPT.md` | `28c44063452e6061b84f33266ba842ff0a0423748b8a12cf8bed9c67ed89a3f8` |
| `track-s257-resistance-model-opt/PREREG_Q125.md` | `21142d60272081227550e572255535b6704ab8c54d13df914e65bc34b9a26000` |
| `track-s257-resistance-model-opt/INTERPOSE_Q125.json` | `58459c5ac58d78450d30e0e457a227aacc53e5126a4ca9b0d945eb6d2c9d4e85` |

### 3.2 Arm 1–3 Code, Tests, Results, Verdicts & Reports

| Artifact Path (relative to `expedition/`) | SHA-256 |
|---|---|
| `track-s257-resistance-model-opt/arm1_plaplacian_moe/exact_q_oracle.py` | `d88347ca8328e89a0bab5f1125dfc3e3a93fe67f9ac54c230a8ea705a21676f8` |
| `track-s257-resistance-model-opt/arm1_plaplacian_moe/plaplacian_moe_sim.py` | `44d34b6aa5028536e957705b1f4b41fa2332331572863812ff80ced35bb0caa0` |
| `track-s257-resistance-model-opt/arm1_plaplacian_moe/test_arm1_plaplacian_moe.py` | `dbe99754cc95a34fcbba5bf8c0b85f5a9a69bc55b99f881c5aeadf5cf8ad4174` |
| `track-s257-resistance-model-opt/arm1_plaplacian_moe/ARM1_RESULTS.json` | `303829865b4761595e1cf2dcdcc14ab47dcb18f07ad8468503694bbdc224fbc5` |
| `track-s257-resistance-model-opt/arm1_plaplacian_moe/ARM1_VERDICT.json` | `0730f0cbe20a8145d26896e6e9a06d40d22ad30e8e907a03b3bca0adb2efcee3` |
| `track-s257-resistance-model-opt/arm1_plaplacian_moe/ARM1_REPORT.md` | `bddc2ad653e5728541226af03b4c8a40f906473ed77a1ea0acfe84d078415165` |
| `track-s257-resistance-model-opt/arm2_impedance_quant/impedance_sp_quant.py` | `4bf547c7b4db3594081f3e6785709ebdeee07c614c294860487ebcf93c9388b0` |
| `track-s257-resistance-model-opt/arm2_impedance_quant/test_arm2_impedance_quant.py` | `9b231b3e5c23fc73bad4a7f6b8c63cecd07419d4c293f0052d964b07067ad92c` |
| `track-s257-resistance-model-opt/arm2_impedance_quant/ARM2_RESULTS.json` | `d564a2ad47de33caa22cdd4ac85a9163925799ad206e35f5ee8c223a2495b959` |
| `track-s257-resistance-model-opt/arm2_impedance_quant/ARM2_VERDICT.json` | `3ce48c664f814ee0d460e87ede746a3bf626803fb4d1a5dee803e5100a859614` |
| `track-s257-resistance-model-opt/arm2_impedance_quant/ARM2_REPORT.md` | `8d51d980aac53e5e76145235019f75c9239fafa2844f641498cc48cf77e6498e` |
| `track-s257-resistance-model-opt/arm3_physarum_es/physarum_es.py` | `c056000f751729999b31eb372fba273fe330a0e657a4ac74f37601dc7f19aff1` |
| `track-s257-resistance-model-opt/arm3_physarum_es/test_arm3_physarum_es.py` | `334c0a0d54dc92a1c39c660d911f2e123df6f4d2cf2297bb23679de802bfb63a` |
| `track-s257-resistance-model-opt/arm3_physarum_es/ARM3_RESULTS.json` | `06fceef4eb9600fc2e2f1d547828ffd5b0dc7c35ac182b938f72564778fe537f` |
| `track-s257-resistance-model-opt/arm3_physarum_es/ARM3_VERDICT.json` | `791712e976e21fb28ea4d0e2c8704087d9057194e47e09830b8e0f98dec267ff` |
| `track-s257-resistance-model-opt/arm3_physarum_es/ARM3_REPORT.md` | `bdda432e7eded753a591931daaebd724a1fd1e0c9f4489d9ab488ac4dccd3066` |

### 3.3 Blinded External CLI Audit Trail (Non-Gemini, Non-Claude)

| Audit Summary Path (relative to `expedition/`) | Auditor Family | Round / Verdict | SHA-256 |
|---|---|---|---|
| `verification/reports/S257_Q125_ARM1_BLIND_AUDIT_SUMMARY.md` | `vibe / mistral-large-4-0` | R1 — **`PASS`** (`0 P0 / 0 P1 / 2 P2`) | `2f8431b3f81afdb557e2d585702f3ce283254b238195b49a50a2f2bfd9daad64` |
| `verification/reports/S257_Q125_ARM2_BLIND_AUDIT_SUMMARY.md` | `vibe / mistral-large-4-0` | R1 — `CONDITIONAL` (`2 P2` report literals) | `bde82631768c19ed4ac1675d3ffd83faad353d3f06f639941150c00b5229e993` |
| `verification/reports/S257_Q125_ARM2_R2_BLIND_AUDIT_SUMMARY.md` | `vibe / mistral-large-4-0` | R2 — `CONDITIONAL` (`1 P2` class docstring) | `9fb1828d1897e033306de17e6ed93bba4051a96bd4ffa23ba01fe7d214859ac6` |
| `verification/reports/S257_Q125_ARM2_R3_BLIND_AUDIT_SUMMARY.md` | `vibe / mistral-large-4-0` | R3 — **`PASS — DEFECTS: NONE`** | `cbbe75f8d53f4cc7f8d98ba072d8024462a6dde423ffedf3af81de40d1d73a02` |
| `verification/reports/S257_Q125_ARM3_BLIND_AUDIT_SUMMARY.md` | `muse / muse-wonder-full-1.0` | R1 — `CONDITIONAL` (`1 P2` unbudgeted `fn(x0)`) | `25d308d92917ab1d5de381e1727dff008d90ffe828a24d9180c8a8a71151bb31` |
| `verification/reports/S257_Q125_ARM3_R2_BLIND_AUDIT_SUMMARY.md` | `muse / muse-wonder-full-1.0` | R2 — **`PASS — DEFECTS: NONE`** | `8b147bd538f695842d7226390ed3be845fff3986fe8ab9760b50b60248d6d87b` |

---

## 4. SOP-22 Forward-Unlock Horizon (`U-1 .. U-5` — High-VRAM A100 Scale-Up)

Per `SOP-22`, sealing Stage-1 does not end the inquiry; it unlocks a falsifiable five-axis composition onto high-VRAM **Colab A100 (40/80 GiB)** and multi-GPU team hardware (`Moissanite-Labs/siliquant#138`), pairing `Qwen/Qwen3.5-9B` (`c202236235762e1c871ad0ccb60c8ee5ba337b9a`), `google/gemma-4-12B-it` (`43c9d014b231474fa7212dbb48a762566c2b255d`), and `google/gemma-4-26B-A4B-it` (`4d7ae4984b7db7de8f8457170b3f1a419ee76d52`) with byte-matched **`OCP MXFP4 E8M0/32 <-> BlockH4-G64`** exact BF16 teacher KL:

| Class | Unlock Card (`S -> M -> D` / Target) | Pure-$\mathbb{Q}$ `p, G, C` | Pure-$\mathbb{Q}$ Smith `EV/cost` | Falsifiable Stage-2 Kill Gate (`K-06` + Law-4 + Law-5) |
|---|---|---|---|---|
| **`U-1`** Compositional Multiply | **Series–Parallel Impedance Quantization (`Arm 2`) + `BlockH4-G64`/`MXFP4` Byte-Matched `Qwen3.5-9B` & `Gemma-4-12B-it` + *Physarum* `LoRA-ES` Recovery (`Arm 3`) on Colab A100:** Allocate 4/3/2-bit precision via series–parallel layer/head circuit (depth in series, attention/MLP heads in parallel) at strictly matched `3.25` & `4.25` eff. bpw (`<= 0.01 bpw` parity) against exact BF16 teacher KL, then apply frozen-quantized *Physarum* Conductance `LoRA-ES` recovery with zero FP16/BF16 master-weight gradient memory. | `p=4/5, G=7/2, C=3/2` | **`28/15` (`1.8667`)** | `KILL_IF`: `M_impedance_sp` fails to beat BOTH uniform (`MXFP4`/`BlockH4`) and cache-blind diagonal-Fisher (`A2`) by `>= 5%` exact BF16 teacher KL at matched `bpw`, OR inverted-impedance R5 fails to degrade, OR `LoRA-ES` fails `>= 20%` eval saving vs isotropic ES at matched query budget. |
| **`U-2`** Parameter-Free Invariant | **Shift-Adaptive Dual-Timescale $p$-Laplacian MoE Router (`p in [1.5, 3.0]`) + *Physarum* Expert Pruning (`Arm 1b`) on `google/gemma-4-26B-A4B-it`:** Resolve Arm 1's verified `KG_1` static-freeze distribution-shift obstruction by decoupling fast token-window turbulent back-pressure from slow integral equilibrium (zero aux loss) and combining with *Physarum* dynamic flux-erosion pruning of cold experts. | `p=2/3, G=3/1, C=3/2` | **`4/3` (`1.3333`)** | `KILL_IF`: Held-out test load CV exceeds aux-free `router_bias` by `> 0.05` under distribution shift, OR *Physarum* pruning fails to beat L1 magnitude pruning on held-out NLL/KL at matched cold-MB/token, OR sign-flipped drag fails to induce expert collapse. |
| **`U-3`** $N^\star$ Crossover Break | **GPU HBM/L2 Bandwidth-Bound Decode Roofline Pinning (Breaking the CPU Compute-Bound Wall):** Lift Arm 2's cache-cliff solver from CPU AVX2 (`t_roof = 1.00x` compute-bound at 120K params) onto bandwidth-bound A100/RTX-3080 LLM single-token decode (`L2 40 MiB` + HBM2e `1.55–2.0 TB/s`; `7.2 GiB` consumer VRAM arena for `Qwen3.5-9B` including quantized `embed_tokens` + `lm_head` NLL check), converting working-set byte reduction directly into measured `tok/s` & real NVML `tok/J` speedup. | `p=5/6, G=7/2, C=2/1` | **`35/24` (`1.4583`)** | `KILL_IF`: Measured wall-clock decode speedup is `< 1.05x` at matched KL vs uniform `MXFP4`/`BlockH4-G64`, OR quantized `embed_tokens`/`lm_head` exceeds `+0.03` nats NLL penalty without full disclosure, OR real NVML telemetry (`J/tok`) is missing/synthetic. |
| **`U-4`** Dual `LOCK x KEY` + `SOP-16` Heritage | **Certified Exact-$\mathbb{Q}$ Resistance-Budget Pre-Check (`S256_Resistance.lean` + `EXP-Q124` Roofline + `Bayt al-Hikma` Harmonic-Balance Priors):** Couple Arm 2's exact-$\mathbb{Q}$ Kirchhoff/Tellegen/KKT solver with `Track S256` pure-`Init` Lean series–parallel effective-resistance bounds to certify allocation monotonicity and memory-ceiling compliance *before* launching paid A100 GPU runs (strictly Law-5 `OWN_TERMS_FIRST`: algebraic harmonic/series inequalities only, zero vocabulary smuggling). | `p=7/8, G=5/2, C=1/1` | **`35/16` (`2.1875`)** | `KILL_IF`: Any float/axiom leak in exact-$\mathbb{Q}$/Lean pre-check, OR budget conservation residual `!= 0`, OR claimed transfer relies on unformalized analogy rather than typed resistance inequalities. |
| **`U-5`** Depth-2 Closed Loop | **End-to-End Zero-Backprop Edge-Quantized Adaptation (`Arm 2 -> Arm 1b -> Arm 3` Pipeline):** On an A100-quantized `BlockH4-G64` / `MXFP4` `Qwen3.5-9B` checkpoint (`<= 6.5 GiB` target), compose impedance-aware mixed precision (`Arm 2`) -> *Physarum* structural channel/expert pruning (`Arm 1b`) -> *Physarum* Conductance `LoRA-ES` (`Arm 3`) with exact `BudgetedObjective` accounting and calibration-only fitting, testing whether depth-2 composition beats single-arm optimization at matched `bpw` and query budget. | `p=3/5, G=9/2, C=5/2` | **`27/25` (`1.0800`)** | `KILL_IF`: Composed `Arm 2 + 1b + 3` fails to Pareto-dominate standalone `Arm 2` or `Arm 3` at matched `bpw` + forward-eval budget, OR any R5 negative control (inverted impedance / random prune / inverted conductance / white noise) fails to trigger cleanly. |

---

## 5. Prior Art & Explicit Attribution (Law 4)

- **MoE Load Balancing & Routing:** Fedus et al. (2021, Switch Transformer); Lepikhin et al. (2020, GShard); DeepSeek-V3 (2024) auxiliary-free `router_bias`.
- **Physarum Dynamics & $p$-Norm Flow / IRLS:** Tero et al. (2007); Bonifaci, Mehlhorn & Varma (2012, *J. Theor. Biol.*); Straszak & Vishnoi (2016, IRLS/$p$-norm flow).
- **Mixed-Precision Quantization & Hardware Roofline:** Dong et al. (2020, HAWQ-V2 Hessian mixed-precision, NeurIPS); Williams, Waterman & Patterson (2009, Roofline, CACM); OCP Microscaling Formats Specification v1.0 (`MXFP4`/`E8M0`); Tseng et al. (QuIP#); Ashkboos et al. (QuaRot).
- **Zeroth-Order / Natural Evolution Strategies:** Amari (1998, Natural Gradient); Hansen & Ostermeier (2001, CMA-ES); Wierstra et al. (2014, NES); Salimans et al. (2017, OpenAI-ES).
