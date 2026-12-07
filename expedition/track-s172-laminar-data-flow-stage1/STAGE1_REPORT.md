# Track S172 — Stage-1 Rapid Kill-Gate Report (`EXP-Q63a/b`: Laminar Data Flow & Dissipative Laminarization)

- **Track / Preregistration:** `TRACK-S172` / `PREREG-W22-LAMINAR-FLOW` (`SHA-256 = 7ca41689c1825ce4a615b5b4d2747e161208435b13e786d03f9359c69305aa16`)
- **Execution Discipline:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=`), zero Lean 4 / zero 500-mutant sweeps in Stage 1, `WEIGHTS = 0` inside `expedition/`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `seed = 20261126`, `B = 1,000` permutation nulls.
- **Wall-Clock:** `EXP-Q63a = 424.339 s` (`7.07 min <= 10 min`), `EXP-Q63b = 1.683 ms`.
- **Data & Weight Provenance (Zero Synthetic Proxies):** Real cached `Qwen/Qwen2.5-0.5B` (`24` layers, `D = 896`, `float32`, base PPL `11.8828`) + real `HoloSphere-V4 15M` (`6` `Cayley-SU(2)` layers, `D = 512`, `0 / 936960` `[16, 11, 4]` `A_16` syndromes across `54` packed layers) evaluated on `8` real held-out chunks (`4` WikiText-2 test + `4` Python stdlib modules, `seq_len = 256`), plus pinned `Track S165` (`s165_empirical_results.json` `SHA-256 = b2427df13fbf73f1...`) `3.0 bpw` layer errors.

---

## 1. Stage-1 Kill-Gate Verdicts (Law-4 Honest Adjudication)

| Gate / Arm | Hypothesis Tested | Measured Result | Verdict |
|---|---|---|---|
| **`KG-A1`** (`EXP-Q63a`) | Per-layer turbulence correlates with `3.0 bpw` sensitivity ($\rho \ge 0.50$, $p_{\mathrm{perm}} < 0.01$) | Best primary: `step_norm_rel__vs__live_bh4_b30_kl` ($\rho = +0.7339$, $p_{\mathrm{perm}} = 0.0010$, $p_{\mathrm{Holm}} = 0.0080$); best overall: `step_norm_rel__vs__live_rtn_b30_kl` ($\rho = +0.8339$, $p_{\mathrm{perm}} = 0.0010$) | **`PASS`** |
| **`KG-A2`** (`EXP-Q63a`) | `HoloSphere-V4 15M` (`Cayley-SU(2)`) has strictly lower residual tortuosity/curvature than `Qwen2.5-0.5B` | `HoloSphere-V4` (`L=6`): $\mathcal{E}_{\mathrm{BB}} = 3.161$, $\mathcal{T}_{\mathrm{lam}} = 1.746$, $\mathcal{T}_{\mathrm{sph}} = 1.596$, $\bar{\kappa}_{\mathrm{dx}} = 0.6657$ vs. `Qwen2.5-0.5B` (`L=24`): $\mathcal{E}_{\mathrm{BB}} = 28.030$, $\mathcal{T}_{\mathrm{lam}} = 1.843$, $\mathcal{T}_{\mathrm{sph}} = 7.994$, $\bar{\kappa}_{\mathrm{dx}} = 1.0476$ (and matched `L=6` stride-4: $\mathcal{E}_{\mathrm{BB}} = 7.833$, $\mathcal{T}_{\mathrm{lam}} = 1.294$) | **`KILL_FALSIFIED`** |
| **`KG-B1`** (`EXP-Q63b`) | Exact pure-$\mathbb{Q}$ $\mathrm{Re}_{\mathrm{sil}}$, CMOS rail squeezing vs. `S118` cliff, & Drude vs. Gurzhi separation | $\mathrm{Re}_{\mathrm{sil}}$: `HoloSphere-V4 = 0/1` `< Spilled = 32/11` `< V3 = 195/44` `< RoPE-nGPT = 1184/33`; CMOS $g=4 \implies$ disjoint rails (`CLEAN`), $g=1$ & $V_{DD}=1/3$ $\implies$ `DED` syndrome `8`; `300K Cu` $\neq$ Gurzhi | **`PASS`** |
| **Overall Stage-1** | `EXP-Q63a`: **`PARTIAL_PROMOTE_ONE_GATE`** · `EXP-Q63b`: **`PROMOTE_TO_STAGE2`** | Combined Stage-1 Disposition | **`PARTIAL_PROMOTE_SELECTIVE`** |

---

## 2. `EXP-Q63a` Real-Model Trajectory Laminarity (`Qwen2.5-0.5B` vs. `HoloSphere-V4 15M`)

### 2.1 Global Trajectory & Analytic Controls

| Model / Control | Depths $L$ | $\mathcal{E}_{\mathrm{BB}}$ (Mean) | $\mathcal{T}_{\mathrm{lam}}$ (Mean) | $\mathcal{T}_{\mathrm{sph}}$ (Mean) | Mean $\Delta x$ Turn | Mean State Turn | Streamline Crossing | Log-Jac Div |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Analytic Straight-Line Control | `24` | `1.0000` | `1.0000` | `1.0000` | `0.0418` | `0.0006` | `0.0152` | `0.0151` |
| Gaussian Random Walk Control | `24` | `25.003` | `4.959` | `5.063` | `1.0002` | `0.0046` | `0.0431` | `0.0105` |
| **`Qwen/Qwen2.5-0.5B` (Full `24L`)** | `24` | `28.030` | `1.843` | `7.994` | `1.0476` | `0.1503` | `0.1073` | `0.2629` |
| `Qwen/Qwen2.5-0.5B` (`L=6` Stride-4) | `6` | `7.833` | `1.294` | `3.667` | `0.9896` | `0.4281` | `0.2208` | `1.0318` |
| `Qwen/Qwen2.5-0.5B` (`L=6` Slice Mean) | `6` | `7.446` | `2.388` | `2.816` | `1.0299` | — | `0.1073` | — |
| **`HoloSphere-V4 15M` (`T=256`, `6L`)** | `6` | `3.161` | `1.746` | `1.596` | `0.6657` | `0.0827` | `0.1003` | `0.4103` |
| `HoloSphere-V4 15M` (`T=512`, `6L`) | `6` | `3.156` | `1.745` | `1.595` | `0.6645` | `0.0825` | `0.0989` | `0.4549` |
| `HoloSphere-V4 15M` (`18` Substeps) | `18` | `7.774` | `2.549` | `2.319` | `0.8788` | `0.0225` | `0.0427` | `0.1481` |

### 2.2 `KG-A1` Spearman Correlation Matrix (`24` Layers of `Qwen2.5-0.5B`, `B = 1,000` Permutation Null)

| Turbulence Metric $\times$ `3.0 bpw` Sensitivity | Spearman $\rho$ | $p_{\mathrm{perm}}$ (one-sided $\ge$) | $p_{\mathrm{perm}}$ (two-sided) | $p_{\mathrm{Holm}}$ | `KG-A1` Pass (`raw` / `Holm`) |
|---|---:|---:|---:|---:|---|
| `dx_turn_all__vs__live_bh4_b30_kl` | `-0.4139` | `0.9750` | `0.0539` | `1.0000` | `False` / `False` |
| `dx_turn_all__vs__s165_a2_b30_hmse` | `+0.1026` | `0.3217` | `0.6384` | `1.0000` | `False` / `False` |
| `state_turn__vs__live_bh4_b30_kl` | `+0.6209` | `0.0010` | `0.0010` | `0.0080` | `True` / `True` |
| `state_turn__vs__s165_a2_b30_hmse` | `-0.1096` | `0.7033` | `0.6224` | `1.0000` | `False` / `False` |
| `step_norm_rel__vs__live_bh4_b30_kl` | `+0.7339` | `0.0010` | `0.0010` | `0.0080` | `True` / `True` |
| `step_norm_rel__vs__s165_a2_b30_hmse` | `-0.2643` | `0.8981` | `0.2098` | `1.0000` | `False` / `False` |
| `streamline_crossing__vs__live_bh4_b30_kl` | `+0.6617` | `0.0010` | `0.0010` | `0.0080` | `True` / `True` |
| `streamline_crossing__vs__s165_a2_b30_hmse` | `-0.2296` | `0.8701` | `0.2857` | `1.0000` | `False` / `False` |

### 2.3 Per-Layer `Qwen2.5-0.5B` Diagnostics (`L = 0..23`)

| Layer | `dx_turn` | `state_turn` | `step_norm_rel` | `crossing` | `S165 A2 hMSE` | `Live BH4 KL` | `Live RTN KL` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `00` | `1.0617` | `0.9706` | `11.6991` | `0.3708` | `0.008767` | `0.073786` | `0.072714` |
| `01` | `0.7956` | `0.2084` | `0.9580` | `0.1498` | `0.018007` | `0.038183` | `0.049915` |
| `02` | `0.9465` | `0.1381` | `0.9406` | `0.1451` | `0.015268` | `0.135545` | `0.094298` |
| `03` | `1.1808` | `0.1373` | `0.5586` | `0.1195` | `0.012667` | `0.114028` | `0.089235` |
| `04` | `1.1691` | `0.1385` | `0.5545` | `0.1364` | `0.017102` | `0.053935` | `0.063393` |
| `05` | `1.2070` | `0.1191` | `0.5111` | `0.1151` | `0.014898` | `0.041801` | `0.044500` |
| `06` | `1.1701` | `0.1100` | `0.4985` | `0.0967` | `0.017277` | `0.040463` | `0.044459` |
| `07` | `1.1905` | `0.1015` | `0.4677` | `0.1025` | `0.016502` | `0.040565` | `0.040348` |
| `08` | `1.2184` | `0.0932` | `0.4394` | `0.0724` | `0.016044` | `0.036193` | `0.047029` |
| `09` | `1.2139` | `0.0637` | `0.3561` | `0.0621` | `0.016867` | `0.035895` | `0.028474` |
| `10` | `1.2257` | `0.0551` | `0.3393` | `0.0501` | `0.016560` | `0.032080` | `0.036587` |
| `11` | `1.2126` | `0.0616` | `0.3503` | `0.0557` | `0.016244` | `0.043296` | `0.029131` |
| `12` | `1.2070` | `0.0559` | `0.3447` | `0.0484` | `0.016707` | `0.034839` | `0.033256` |
| `13` | `1.1765` | `0.0589` | `0.3473` | `0.0537` | `0.016217` | `0.032518` | `0.031912` |
| `14` | `1.1373` | `0.0789` | `0.4239` | `0.0777` | `0.015803` | `0.041819` | `0.043088` |
| `15` | `1.1061` | `0.0865` | `0.4504` | `0.0759` | `0.015782` | `0.041174` | `0.052325` |
| `16` | `1.0472` | `0.1053` | `0.5206` | `0.1438` | `0.015072` | `0.067683` | `0.055623` |
| `17` | `0.9350` | `0.0747` | `0.4737` | `0.0833` | `0.014949` | `0.043885` | `0.048574` |
| `18` | `0.8706` | `0.0511` | `0.3624` | `0.0678` | `0.016126` | `0.030247` | `0.026990` |
| `19` | `0.8921` | `0.0687` | `0.4361` | `0.0803` | `0.015258` | `0.040067` | `0.045914` |
| `20` | `0.8181` | `0.0825` | `0.5388` | `0.0950` | `0.015560` | `0.052525` | `0.064424` |
| `21` | `0.6806` | `0.0643` | `0.4852` | `0.0731` | `0.013111` | `0.080232` | `0.107893` |
| `22` | `0.8745` | `0.0664` | `0.3934` | `0.0624` | `0.017291` | `0.042818` | `0.046154` |
| `23` | `0.8042` | `0.6163` | `3.3079` | `0.2386` | `0.016951` | `0.196230` | `0.151296` |

---

## 3. `EXP-Q63b` Pure-$\mathbb{Q}$ Silicon-Reynolds & CMOS Dissipative Laminarization (`KG-B1 = PASS`)

### 3.1 Exact Silicon Recirculation Number $\mathrm{Re}_{\mathrm{sil}}$ (`fractions.Fraction`)

| Architecture / Kernel Witness | HBM Vocab Bounce (B) | Eager Norm Bounce (B) | Spill (B) | Bank Conflict (B) | Net Payload (B) | Exact $\mathrm{Re}_{\mathrm{sil}}$ | Laminar Eff. |
|---|---:|---:|---:|---:|---:|---:|---:|
| `HoloSphere-V4-15M (Track S159 sm_86)` | `0` | `0` | `0` | `0` | `16,896` | `0/1` | `1/1` |
| `Row3_HoloSphereV3 (Track S159 dense A16 head)` | `74,880` | `0` | `0` | `0` | `16,896` | `195/44` | `44/239` |
| `NegativeControl_Spilled_Kernel (512t x 64B LDL/STL + 16384B bank conflict)` | `0` | `0` | `32,768` | `16,384` | `16,896` | `32/11` | `11/43` |
| `Row0_RoPE_nGPT (Track S159 HBM vocab + S114 eager norm round-trips)` | `532,480` | `73,728` | `0` | `0` | `16,896` | `1184/33` | `33/1217` |

### 3.2 CMOS Dissipative Noise-Margin Laminarization & Law-5 Drude vs. Gurzhi Separation

| Regime / Control | $(V_{DD}, g, \alpha_{\mathrm{rail}})$ | Noise Margin $N_M$ | Max Ripple | Disjoint Rail Bands? | `B_ext^T I_ext` | `S118` `[16,11,4]` Status |
|---|---|---|---|---|---|---|
| Nominal Laminar CMOS | `(1/1, 4/1, 1/8)` | `21/64` | `1/8` | `True` | `0/1` | `CLEAN` (`syn=0`) |
| Sub-Regenerative Control (`g=1`) | `(1/1, 1/1, 1/8)` | `0/1` | `1/8` | `False` | `0/1` | `DED` (`syn=8`) |
| Undervolt Cliff (`V_DD=1/3`) | `(1/3, 2/1, 1/8)` | `7/96` | `1/8` | `False` | `0/1` | `DED` (`syn=8`) |

| Medium (`nm` in $\mathbb{Q}$) | $(\ell_{\mathrm{ee}}, \ell_{\mathrm{mr}}, w)$ | $\ell_{\mathrm{ee}} < \ell_{\mathrm{mr}}$ | $\ell_{\mathrm{ee}} < w$ | $w^2 < \ell_{\mathrm{ee}}\ell_{\mathrm{mr}}$ | Regime Classification |
|---|---|---|---|---|---|
| `RoomTemp_300K_Cu_Interconnect_100nm` | `(500/1, 39/1, 100/1)` | `False` | `False` | `True` | `OHMIC_DRUDE_DIFFUSIVE` |
| `RoomTemp_300K_Cu_Bus_1000nm` | `(500/1, 39/1, 1000/1)` | `False` | `True` | `False` | `OHMIC_DRUDE_DIFFUSIVE` |
| `Cryo_Clean_2DEG_Graphene` | `(100/1, 10000/1, 500/1)` | `True` | `True` | `True` | `GURZHI_HYDRODYNAMIC_POISEUILLE` |

---

## 4. Law-4 Forensic Interpretation & Stage-2 Recommendation

- **`KG-A1` (`PASS` — Laminarity vs. Output KL vs. Weight MSE):** Per-layer residual jump `step_norm_rel` ($\rho = +0.7339$, $p_{\mathrm{perm}} = 0.0010$, $p_{\mathrm{Holm}} = 0.0080$; `+0.8339` vs. live RTN KL), streamline crossing (`+0.6617`), and state deflection `state_turn` (`+0.6209`) strongly predict live single-layer `3.0 bpw` output KL sensitivity across all `24` `Qwen2.5-0.5B` layers, peaking at routing/boundary layers (`00, 02, 03, 21, 23`). By contrast, pinned `Track S165` local weight MSE (`s165_a2_b30_hmse`) shows null correlation (`-0.2643`), and raw step reversal `dx_turn` correlates negatively with KL (`-0.4139`) because middle layers (`05..13`) take small corrective steps with low KL impact.
- **`KG-A2` (`KILL_FALSIFIED` — `11/12` Checks Lower on `HoloSphere-V4`, `1/12` Stride-4 `T_lam` Fail):** `HoloSphere-V4 15M` achieves **`8.87x`** lower Benamou–Brenier action ($\mathcal{E}_{\mathrm{BB}} = 3.161$ vs. `28.030`), **`5.01x`** lower spherical geodesic tortuosity ($\mathcal{T}_{\mathrm{sph}} = 1.596$ vs. `7.994`), and `36.5%` lower step turning curvature (`0.6657` vs. `1.0476`), beating `Qwen2.5-0.5B` across `11/12` comparisons (all `4/4` full-model `24L`, all `4/4` contiguous `6L` slices, and `3/4` stride-4 `6L`). The sole preregistered check that failed was Euclidean chord tortuosity $\mathcal{T}_{\mathrm{lam}}$ vs. `Qwen` stride-4 (`1.746` vs. `1.294`), because radial norm expansion in unconstrained `Qwen` layers stretches the `24`-layer Euclidean chord and reduces coarsened `4`-layer chord ratios even while $\mathcal{E}_{\mathrm{BB}}$ (`7.833`) and $\mathcal{T}_{\mathrm{sph}}$ (`3.667`) remain `2.30x–2.48x` higher than `HoloSphere-V4`.
- **`EXP-Q63a` Verdict (`PARTIAL_PROMOTE_ONE_GATE`):** Promote **`KG-A1` (`step_norm_rel` / `streamline_crossing` / `state_turn` $\to$ mixed-bit `SiliQuant` KL sensitivity predictor)** and keep **`KG-A2` honestly marked `KILL_FALSIFIED`** under the strict pre-registered Euclidean `T_lam` stride-4 gate (while noting the `8.87x` $\mathcal{E}_{\mathrm{BB}}$ and `5.01x` $\mathcal{T}_{\mathrm{sph}}$ spherical advantage).
- **`EXP-Q63b` Verdict (`PROMOTE_TO_STAGE2`):** `KG-B1 = PASS` — promote to Stage-2 pure-`Init` `Lean 4.36.0` formalization (`Re_sil` zero-spill/zero-HBM theorem, CMOS dissipative band squeezing + `S118` SECDED cliff, and Drude vs. Gurzhi separation).
- **Artifact SHA-256 Digests:** `PREREG_W22_LAMINAR_FLOW.json = 7ca41689c1825ce4a615b5b4d2747e161208435b13e786d03f9359c69305aa16`, `exp_q63a_results.json = a18d0ae441fc7d6d2416d256594e163e13adf710078f3c83d780e52cffadf016`, `exp_q63b_results.json = 3412ac10dd5849d1797b7cb476fff1de92398776a9f6625aa34805bcda14553d`.
