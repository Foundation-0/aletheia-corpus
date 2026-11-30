# Track S230 Stage-1 Report (`EXP-Q111c`: Law-2 Steelman Hinged Spectral-Floor `ANNA + max(0, H_min - S_epi)^2`)

- **Track / Experiment:** `S230` (`EXP-Q111c`) | **Device:** `NVIDIA GeForce RTX 3080 Laptop GPU`
- **PREREG.json SHA-256:** `8705ba42dcec0b104d07e9139305958d367e332a465cc533a2d4d194ac899380` | **outcomes.json SHA-256:** `0ee71ac44f413b30ba19d2852bbeb1c38cd093f07d37cee0a4b08695ad3857a3`
- **Decision:** `FALSIFIED` (`overall_pass=False`)
- **Kill Gates:** `KG-1=True`, `KG-2=False`, `KG-3=False`, `KG-4=True`

## 1. Probe 0 — `R5_RANK1_COLLAPSE_INJECT` (3 Seeds: `101, 202, 303`)

- **Static Exact Rank-1 Check (`eps=0`):** `L_ANNA=0.00e+00`, `r_eff=1.0000`, `collapse_frac=1.0000`, `S_epi_cov=1.730 bits`, `deficit(r6)=2.515 bits`.
- **Protocol Note:** Direct dynamics use PREREG.json probe0_rank1_collapse.lr=0.05; Sub-probe 0b 2-layer MLP uses inherited Track S229 constant mlp_lr=0.01 (omitted from locked PREREG.json).

| Arm (Direct `256x32` Dynamics) | Final `r_eff` | `Collapse Frac` | `NN |cos|>.99` | `L_ANNA` | `S_epi_cov (b)` | `log2 det (b)` | MLP `r_eff` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `ANNA_ORIG` | `1.000 +/- 0.000` | `1.0000` | `1.0000` | `0.00000` | `1.730` | `4.163` | `1.652` |
| `ANNA_EPI_UNCONSTRAINED` | `31.622 +/- 0.044` | `0.0000` | `0.0000` | `1.23066` | `6.260` | `55.154` | `30.935` |
| `ANNA_HINGED_FLOOR` | `8.181 +/- 0.007` | `0.0000` | `0.0000` | `0.60306` | `4.231` | `39.616` | `6.588` |
| `ANNA_HINGED_MOD` | `13.826 +/- 0.013` | `0.0000` | `0.0000` | `0.86325` | `4.983` | `45.628` | `11.607` |
| `R5_WRONG_SIGN_HINGE` | `1.000 +/- 0.000` | `1.0000` | `1.0000` | `0.00000` | `1.730` | `4.163` | `1.155` |

## 2. Task 1 — Modular Addition Grokking `(a + b) mod 97` (`50/50` Split, 3 Seeds)

| Arm | Grokked (`>=99.5%`) | Mean Steps (Eff) | Per-Seed (`>=99.5%`) | Final Val Acc | Min Seed Acc | Final `r_eff` | `S_epi_cov (b)` | `CF` |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| `BASELINE_STD` | `3/3` | `2616.7 +/- 189.3` | `2700/2400/2750` | `100.00% +/- 0.00%` | `100.00%` | `18.38 +/- 0.80` | `5.488` | `0.0000` |
| `ANNA_ORIG` | `3/3` | `2266.7 +/- 425.2` | `2100/1950/2750` | `92.45% +/- 12.93%` | `77.51%` | `3.61 +/- 1.28` | `3.224` | `0.0118` |
| `ANNA_EPI_UNCONSTRAINED` | `3/3` | `2616.7 +/- 340.3` | `2500/2350/3000` | `99.55% +/- 0.66%` | `98.79%` | `31.95 +/- 0.93` | `5.432` | `0.0000` |
| `ANNA_HINGED_FLOOR` | `3/3` | `2216.7 +/- 436.8` | `2100/1850/2700` | `89.30% +/- 18.49%` | `67.95%` | `6.73 +/- 0.19` | `4.237` | `0.0000` |
| `ANNA_HINGED_MOD` | `3/3` | `2250.0 +/- 396.9` | `2100/1950/2700` | `100.00% +/- 0.00%` | `100.00%` | `11.55 +/- 0.10` | `5.029` | `0.0000` |
| `R5_WRONG_SIGN_HINGE` | `2/3` | `3983.3 +/- 3479.3` | `2050/1900/NR` | `19.51% +/- 31.88%` | `0.91%` | `1.03 +/- 0.03` | `1.757` | `0.9854` |
| `R5_SHUFFLED_LABELS` | `0/3` | `8000.0 +/- 0.0` | `NR/NR/NR` | `1.10% +/- 0.09%` | `1.00%` | `17.41 +/- 4.69` | `4.994` | `0.0000` |

## 3. Task 2 — Continuous Torus/Sphere Multi-Scale Manifold Autoencoding (3 Seeds)

- **Protocol Note:** anna_unit_grad=True normalizes gradients globally on steps 1..2500 for all regularized arms (including pre-ramp steps 1..249), matching upstream anna/train.py and accounting for the ~0.0025 regularized MSE floor vs BASELINE_STD.

| Arm | Held-Out MSE | Intrinsic `E_Dir` | Self `ANNA E_Dir` | Refl Sym | Encoder `r_eff` | Bottleneck `r_eff` | `S_epi_cov (b)` | `CF` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `BASELINE_STD` | `0.00020 +/- 0.00002` | `0.0905 +/- 0.0027` | `0.4286` | `0.2362` | `13.80 +/- 0.46` | `8.14` | `5.093` | `0.0000` |
| `ANNA_ORIG` | `0.00240 +/- 0.00012` | `0.0495 +/- 0.0031` | `0.0600` | `0.1509` | `2.97 +/- 0.20` | `2.56` | `3.052` | `0.0009` |
| `ANNA_EPI_UNCONSTRAINED` | `0.00392 +/- 0.00015` | `0.2536 +/- 0.0077` | `0.3554` | `0.1884` | `28.78 +/- 0.37` | `31.40` | `5.835` | `0.0000` |
| `ANNA_HINGED_FLOOR` | `0.00254 +/- 0.00002` | `0.0828 +/- 0.0041` | `0.1071` | `0.2257` | `6.66 +/- 0.03` | `6.56` | `4.259` | `0.0000` |
| `ANNA_HINGED_MOD` | `0.00274 +/- 0.00009` | `0.1331 +/- 0.0048` | `0.1771` | `0.1561` | `11.35 +/- 0.09` | `10.81` | `5.014` | `0.0000` |
| `R5_WRONG_SIGN_HINGE` | `0.61480 +/- 0.18279` | `0.1664 +/- 0.0112` | `0.0798` | `0.4809` | `2.12 +/- 0.75` | `1.00` | `2.217` | `0.7710` |

## 4. Preregistered Kill Gates (`KG-1..KG-4`)

- **`KG-1` (`True`):** Probe 0 `ANNA_HINGED_FLOOR` `cf_max=0.0000`, `r_min=8.173` (req `>=5.4`) vs `ANNA_ORIG` `cf_min=1.0000` & `R5_WRONG_SIGN_HINGE` `cf_min=1.0000`; Task 2 `r_hinged/r_uncon=0.231` (`<0.6`, margin `p=0.00009`).
- **`KG-2` (`False`):** Grokked `3/3`, min seed val acc `67.95%` (req `>=99.5%`); steps `2216.7` vs `BASELINE_STD` `2616.7` (`1.180x`, `p=0.07520`) vs `ANNA_ORIG` `2266.7`; `R5_SHUFFLED_LABELS` max acc `1.17%`.
- **`KG-3` (`False`):** Task 2 vs `ANNA_EPI_UNCONSTRAINED`: MSE `35.03%` lower (`+35.03%` reduction) (`>=25%`, `p=0.00277`), `E_Dir` `67.37%` lower (`+67.37%` reduction) (`>=30%`, `p=0.00011`); vs `ANNA_ORIG`: MSE `5.96%` higher (`-5.96%` reduction) (`>=15%`, `p=0.89446`); `E_Dir` `0.0828` vs `BASELINE_STD` `0.0905` (`p=0.00919`).
- **`KG-4` (`True`):** `peak_vram_gib=0.0699`, `cuda_alloc_after_bytes=0 B`, `exact_q_ok=True`, `r5_closure_probes=80`, `hygiene_ok=True`, `nvml_ok=True`.

## 5. Analytical Guarantee Scope (`PREREG.json` `8705ba42` Preserved Verbatim)

- **Hard Rank (`rank(Cov)`):** For unit-norm rows ||z_i||_2 = 1 (so tr(Cov(Z)) = 1, enforced via _col_bn_sphere), S_epi(Z) >= H_min(r_floor, eta) => rank(Cov(Z)) >= r_floor holds unconditionally for all r_floor >= 1 and d >= r_floor by concavity of log2(1 + eta * lambda).
- **Entropy-Rank Edge Cases (Strict Counterexamples `r_floor in {2, 3}`; Exact Boundary `r_floor in {4}`):** For entropy-rank r_eff = exp(H) and phi(t) = 0.5*e^t*log2(1 + 10*e^{-t}) (t = -ln p in [0, inf)), phi''(t) > 0 strictly on ALL of t in (0, 1] (verified in-script via pure-Q bound phi''(t) > 1/14); phi''(t) changes sign on t in [0, inf) (p = e^{-t} in (0, 1]) only at the inflection root t* approx 1.53128 > 1 (1531/1000 < t* < 1532/1000, r* approx 4.6241, 10000/2163 < r* < 5000/1081), so phi(t) is strictly convex for all r < r* (while for g_r(p) := -h_r(p) = ln(1+10p) - c1_r*p + c2_r*p*ln(p), g_10''(p) and g_6''(p) sign changes on p in (0, 1] are what the in-script two-branch tangent proofs verify). Consequently, global concavity breaks at small floors: strict r_eff < r_floor counterexamples at r_floor in {2, 3} [r_floor=2 (d=3, p=(7/9, 1/9, 1/9), r_eff<2 via 9^9<2^9*7^7, det=28519/729>36); r_floor=3 (d=4, p=(5/8, 1/8, 1/8, 1/8), r_eff<3 via 8^8<3^8*5^5, det=21141/256>2197/27)] and exact r_eff = 4 equality non-concavity boundary at r_floor in {4} [r_floor=4 (d=5, p=(1/2, 1/8, 1/8, 1/8, 1/8), r_eff=4 via 8^8=4^8*4^4, det=19683/128>2401/16)].
- **Preregistered Floors (`r_floor in {6, 10}`):** Both preregistered floors r_floor in {6, 10} are proved unconditionally for every d >= r_floor in-script via pure-Q atanh interval bounds and g_r''(p) inflection checks where g_r(p) := -h_r(p) = ln(1+10p) - c1_r*p + c2_r*p*ln(p) (g_r_second_deriv_inflection_verified=True): r_floor=10 (H_min=5.0 bits, r10_analytical_proved=True, h10(1)=-g10(1)>1/12) via global tangent bound ln(1+10p) <= c1_10*p - c2_10*p*ln(p); r_floor=6 (H_min=4.2451 bits, r6_analytical_proved=True, cutoff=7/20, branch_B<-1/70) via two-branch exact-Q tangent proof plus exact-Q 2-level sweep (0/39 feasible counterexamples out of 131 spectra, det_r6=262144/729).

## 6. Live NVML Energy Telemetry & Verification Scope

- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `nvml_avg_power_w=39.44 W`, `energy_j_total=33146.86 J`, `energy_j_per_step=0.147319 J/step`, `energy_j_per_sample=0.00029562 J/sample`, `energy_samples_per_j=3382.76 samples/J`, `energy_wh_run=9.207460 Wh`, `peak=68.0 C`, `samples=82700` @ `98.4 Hz`, `throttle_mask=0x400`, `unknown_bits=0x0`.
- **Disclaimer:** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **In-Script Scope (Locked PREREG Verbatim):** `prereg_sha256_pin, exact_q_hinged_anna_proofs, r5_32_offline_closure_probes, python_ast_and_track_hygiene, strict_json_verdict_rederivation_parity, stage1_report_md_exact_parity, nvml_telemetry_completeness_and_disclaimer, cuda_vram_and_zero_teardown_bounds` (Locked PREREG tag r5_32_offline_closure_probes (min_r5_closure_probes=28) preserved verbatim in gate_verification_scope; actual executed R5 probes=80).
- **External CLI Scope:** `host_resource_guard_k06_single_loader_exec, post_run_nvidia_smi_lt_50mib, six_mode_isolated_check_bit_identical, aletheia_audit_check_safety_host_hygiene_pass`.
