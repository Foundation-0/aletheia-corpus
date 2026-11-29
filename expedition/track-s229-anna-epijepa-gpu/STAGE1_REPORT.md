# Track S229 Stage-1 Report (`EXP-Q111b`: `the-puzzler/ANNA` + `EpiJEPA log2 det(I + eta * (d/n) Z^T Z)` Rank-1 Collapse Cure & Grokking / Manifold Geometry)

- **Track / Experiment:** `S229` (`EXP-Q111b`) | **Device:** `NVIDIA GeForce RTX 3080 Laptop GPU`
- **PREREG.json SHA-256:** `d097472bce8c1380bdc9d32d99411daaf0b3d588e02db90394867bc047625b77` | **outcomes.json SHA-256:** `5ebbcf468be7bcb1206be3b97df88c02df9445292f5e468489b7f9ba1b58972b`
- **Decision:** `FALSIFIED` (`overall_pass=False`)
- **Kill Gates:** `KG-1=True`, `KG-2=True`, `KG-3=False`, `KG-4=True`

## 1. Probe 0 — `R5_RANK1_COLLAPSE_INJECT` (3 Seeds: `101, 202, 303`)

- **Static Exact Rank-1 Antipodal Check (`eps=0`):** `L_ANNA=0.00e+00`, `r_eff=1.0000`, `collapse_frac=1.0000`, `EpiJEPA delta_logdet=51.188 bits`.

| Arm (Direct `256x32` Dynamics) | Final `r_eff` | `Collapse Frac` | `NN |cos|>.99` | `L_ANNA` | `log2 det (bits)` | `d_log2det` | MLP `r_eff` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `ANNA_ORIG` | `1.000 +/- 0.000` | `1.0000` | `1.0000` | `0.00000` | `4.163` | `-0.543` | `1.648` |
| `EPIJEPA_ONLY` | `32.000 +/- 0.000` | `0.0000` | `0.0000` | `1.46542` | `55.351` | `+50.645` | `31.859` |
| `ANNA_PLUS_EPIJEPA` | `31.619 +/- 0.050` | `0.0000` | `0.0000` | `1.23032` | `55.152` | `+50.446` | `30.951` |

## 2. Task 1 — Modular Addition Grokking `(a + b) mod 97` (`50/50` Split, 3 Seeds)

| Arm | Grokked (`>=99%`) | Mean Steps (Eff) | Per-Seed Steps | Final Val Acc | Final `r_eff` | `Collapse Frac` | `log2 det (bits)` |
|---|---:|---:|---|---:|---:|---:|---:|
| `BASELINE_STD` | `3/3` | `2533.3 +/- 160.7` | `2600/2350/2650` | `100.00% +/- 0.00%` | `18.38 +/- 0.80` | `0.0000` | `79.38` |
| `ANNA_ORIG` | `3/3` | `2183.3 +/- 351.2` | `2150/1850/2550` | `99.99% +/- 0.02%` | `2.90 +/- 0.45` | `0.0383` | `25.41` |
| `EPIJEPA_ONLY` | `3/3` | `3250.0 +/- 200.0` | `3250/3050/3450` | `99.49% +/- 0.21%` | `116.53 +/- 2.02` | `0.0000` | `214.05` |
| `ANNA_PLUS_EPIJEPA` | `3/3` | `2466.7 +/- 246.6` | `2350/2300/2750` | `98.75% +/- 2.15%` | `31.70 +/- 7.33` | `0.0000` | `115.11` |
| `R5_UNMATCHED_SHUFFLED_KNN` | `3/3` | `2266.7 +/- 236.3` | `2450/2000/2350` | `97.05% +/- 3.46%` | `5.19 +/- 2.48` | `0.6543` | `29.74` |
| `R5_NO_DETACH_ABLA` | `3/3` | `2050.0 +/- 350.0` | `1800/1900/2450` | `99.98% +/- 0.04%` | `35.31 +/- 13.02` | `0.0113` | `104.25` |
| `R5_SHUFFLED_LABELS` | `0/3` | `8000.0 +/- 0.0` | `NR/NR/NR` | `0.98% +/- 0.08%` | `37.01 +/- 3.84` | `0.0000` | `144.31` |

## 3. Task 2 — Continuous Torus/Sphere Multi-Scale Manifold Autoencoding (3 Seeds)

| Arm | Held-Out MSE | Intrinsic `E_Dir` | Self `ANNA E_Dir` | Refl Sym | Encoder `r_eff` | Bottleneck `r_eff` | `Collapse Frac` | `log2 det (bits)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `BASELINE_STD` | `0.00020 +/- 0.00002` | `0.0905 +/- 0.0027` | `0.4286` | `0.2362` | `13.80 +/- 0.46` | `8.14` | `0.0000` | `48.60` |
| `ANNA_ORIG` | `0.00238 +/- 0.00008` | `0.0493 +/- 0.0034` | `0.0598` | `0.1523` | `2.96 +/- 0.20` | `2.55` | `0.0011` | `17.56` |
| `EPIJEPA_ONLY` | `0.00270 +/- 0.00011` | `0.4453 +/- 0.0048` | `1.0380` | `0.1155` | `52.90 +/- 0.01` | `31.64` | `0.0000` | `94.92` |
| `ANNA_PLUS_EPIJEPA` | `0.00393 +/- 0.00015` | `0.2535 +/- 0.0076` | `0.3538` | `0.1847` | `28.77 +/- 0.36` | `31.42` | `0.0000` | `74.22` |
| `R5_UNMATCHED_SHUFFLED_KNN` | `0.00738 +/- 0.00059` | `0.0634 +/- 0.0033` | `0.1142` | `0.7783` | `1.95 +/- 0.09` | `1.07` | `0.4729` | `17.70` |
| `R5_NO_DETACH_ABLA` | `0.00565 +/- 0.00024` | `0.1263 +/- 0.0027` | `0.2036` | `0.1756` | `10.46 +/- 0.42` | `8.54` | `0.0000` | `36.44` |

## 4. Preregistered Kill Gates (`KG-1..KG-4`)

- **`KG-1` (`True`):** Rank gain (`ANNA_PLUS_EPIJEPA` vs `ANNA_ORIG`) — Probe 0: `+30.619` (`p=0.00000`); Task 1: `+28.80` (`p=0.00978`); Task 2: `+25.81` (`p=0.00002`); collapse frac: Probe 0 cand max `0.0000` vs ANNA min `1.0000`.
- **`KG-2` (`True`):** Grokked `3/3` (`cand_all_grokked=True`, `retained_final_grok=False`, `min_final_val_acc=96.26%`, `post_grok_regression=seed 303@2750->96.26%`; `BASELINE_STD` `3/3`, `ANNA_ORIG` `3/3`); steps `2466.7` vs baseline `2533.3` (`1.03x`) vs `ANNA_ORIG` `2183.3` (`ratio=1.130x`, `p_vs_base=0.28918`).
- **`KG-3` (`False`):** Task 2 MSE reduction vs `ANNA_ORIG`: `-65.04%` (`p=0.99917`, `ANNA/Base=12.19x`, `Cand/Base=20.13x`); intrinsic Dirichlet vs `BASELINE_STD`: `+0.1631` (`p=0.99985`); `R5_SHUFFLED_LABELS` val acc `0.98%` (max `1.04%`).
- **`KG-4` (`True`):** `peak_vram_gib=0.0696`, `cuda_alloc_after_bytes=0 B`, `exact_q_ok=True`, `r5_closure_probes=40`, `hygiene_ok=True`, `nvml_ok=True`.

## 5. Live NVML Energy Telemetry & Verification Scope

- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `nvml_avg_power_w=42.92 W`, `energy_j_total=32419.77 J`, `energy_j_per_step=0.147229 J/step`, `energy_j_per_tok=0.00029234 J/sample`, `energy_tok_per_j=3420.73 samples/J`, `energy_wh_run=9.005492 Wh`, `peak=70.0 C`, `samples=74430` @ `98.5 Hz`, `throttle_mask=0x448`, `unknown_bits=0x0`.
- **Disclaimer:** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **In-Script Scope:** `prereg_sha256_pin, exact_q_anna_epijepa_proofs, r5_26_offline_closure_probes, python_ast_and_track_hygiene, strict_json_verdict_rederivation_parity, stage1_report_md_exact_parity, nvml_telemetry_completeness_and_disclaimer, cuda_vram_and_zero_teardown_bounds`.
- **External CLI Scope:** `host_resource_guard_k06_single_loader_exec, post_run_nvidia_smi_lt_50mib, three_mode_isolated_check_bit_identical, aletheia_audit_check_safety_host_hygiene_pass`.
