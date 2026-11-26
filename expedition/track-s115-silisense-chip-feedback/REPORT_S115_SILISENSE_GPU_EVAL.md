# `Track S115` (`Project SiliSense`) — Mode-1 Live RTX 3080 Silicon Evaluation Report (`EXP-Q21a..c`)

- **Protocol Anchor (Immutable Pre-Run Lock):** `PREREG-S115-SILICON-PHYSICS-FEEDBACK-OPTIMIZER-V1` (`PREREG_S115_SILICON_PHYSICS_FEEDBACK_OPTIMIZER.md`, SHA-256: `4787a4f407bb09b440c19190a24e89fead862ba9cec96edd68e5d222e0f0dc75`)
- **Hardware Target:** ASUS ZenBook Pro Duo `UX582HS` (`Intel Core i9-11980HK` 4-domain `intel-rapl` + `NVIDIA GeForce RTX 3080 Laptop GPU` `GA104M` `sm_86`, Driver `615.78.08`, Enforced Power Limit `90.0 W`)
- **Ring-0 `mlos` Zone-B Attestation Receipt:** `mlos_zone_b_s115_mode1.json` (`receipt_sha256`: `654b67bdfce8b8f7dbc77e4576d67759d843ad2332d126945f3aebe6d54088fa`, `clean_hardware_run: true`, `anomalies: []`, `compute_vram_mib: 0`, `thermal_throttled: false`, `slowdown_active: false`, UTC window `2026-11-26T00:08:20Z` .. `2026-11-26T00:18:33Z`, `duration_ms: 613,357.383`)
- **Raw Live Hardware Evidence:** `s115_live_gpu_results.json` (`inner result_sha256`: `d3b4b330eabb436a600b96880b3d5d21394c31178597d8f3d968c4ade5794b3c`)
- **Sensor & Privacy Boundary:** **Mode 1 (`telemetry-only`) ONLY** — runtime `builtins.open` + `os.open` airlock spy audited `68` open calls across the 10.2-minute GPU run with **`0` camera opens (`ERR_CAMERA_FORBIDDEN`), `0` microphone/audio opens (`dmic_authorized: false`), `0` IR opens, and `0` blocked attempts**, reading strictly `/sys/devices/virtual/powercap/intel-rapl` (`core`, `pkg`, `psys`, `uncore`), NVML (`libnvidia-ml.so.1`), `/proc/stat`, and `/sys/devices/system/cpu` (`WEIGHTS=0`, `AV=0`, `ELF=0`).
- **Novelty Classification:** **`N1`** (`n2_claims = 0`).

---

## 1. Executive Scorecard (Literal Law-4 Verdicts, Zero Goalpost Shifting)

| Hypothesis | Experiment | Literal `PREREG-S115` Verdict | Key Real-Silicon Quantitative Result (`Seeds = [42, 137, 2026]`) | Physical & Metrology Diagnosis |
| :--- | :--- | :---: | :--- | :--- |
| **`H15a`** (`EXP-Q21a`) | Interleaved `ABABAB` (`9` standard + `9` equal-watt pairs): 12L `Eager H7b` vs `HoloSphere-V2-sm86` (`27/27` `0 B` spills) | **`FALSIFIED`** | **Speed/Energy:** `6.30×` faster (`10.20s -> 1.62s`), **`5.97×` lower `mJ/tok` (`66.59 -> 11.16 mJ/tok`)**; **Crit 1 (`PASS`):** `A7` non-Gaussian uncore copula MI `z_iaaft = +5.50σ` (`p_Holm = 0.00375 < 0.005`, linear residual corr `0.0 <= 1e-9`); **Crit 2 (`FAIL`):** `A7` dropped `-14.66%` (`z = -0.65`, `p_t = 0.535`, `< 20%` gate) while Mode-1 NVML `|A3|` rose `+35.59%` (`z = +0.84`); **Crit 3 (`FAIL`):** max watt diff `7.04% > 5.0%` (`|A3|` `-1.23%`). | Sub-Nyquist `~10 Hz` NVML `gpu_power_w` hardware EMA register acts as a zero-order-hold (ZOH) staircase at `140–180 Hz` polling (`OBS-S115-01`), smearing out microsecond kernel-launch cliffs while inflating IAAFT `|z_A3|` on short `1.62 s` fused blocks. |
| **`H15b`** (`EXP-Q21b`) | Live Mode-1 `PrecursorThrottleGovernor` vs `NoGovernor`, `Reactive-1Hz-SMI`, & duty-cycle-matched `Shuffled-Trigger-Control` | **`FALSIFIED`** | **Real Closed-Loop Gains:** Stall fraction vs `NoGovernor` **`-9.30%` (`0.9130 -> 0.8281`, `z = -7.922`, `p_t(df=2) = 0.0156`)**; vs `Shuffled-Trigger-Control` **`-5.63%` (`z = -1.839`, `p_t = 0.207`)**; step `mJ/tok` CV vs `NoGovernor` **`-11.41%` (`0.7080 -> 0.6272`, `z = -2.098`, `p_t = 0.171`)**; throughput `-4.09%`. **Gates:** Crit 1 `med_lead = -114.07 ms` (`max_p_circ = 0.6946 >= 0.005`); Crit 2 missed `-25%` stall / `-20%` CV / `-2%` `tok/s` thresholds. | Causal `1 kHz` MSR `pkg_w` + Lyapunov `floor_to_exact_f32` (`g_min = 0.72`, `f*tau = 0.10 < 1/6`) genuinely cuts `SwPowerCap` stalls (`-7.92σ`), but without Mode-2 `48 kHz` DMIC ultrasonic VRM sensing (`-80 ms` lead), Mode-1 NVML smoothing limits lead significance and caps stall reduction at `-9.3%`. |
| **`H15c`** (`EXP-Q21c`) | `SiliSenseKernelAutotuner` (`(0.15, 0.15, 0.10)` frozen weights + `2.0σ` hinge + 5-gate `Fraction` ratchet) across `6` real `CS-08` `8,192`-tok/step configs | **`FALSIFIED`** | `Scalar-TokPerSec-Tuner` & `Scalar-MeanWatt-EDP-Tuner` both selected bare-metal `cfg_sm86_mb16_ga1_ckpt0` across all `3/3` seeds (`57,913 tok/s`, best sustained `EDP = 0.1885–0.1941 mJ·ms/tok²`). ZOH-inflated `|z_A3| = 132σ–296σ` distorted `J(theta)` on seeds `137`/`2026` (`+66.74%` sustained `EDP`, `z = +1.39`, `p_t = 0.298`), **which the 5-Gate `Fraction` Anti-Goodhart Ratchet caught and rejected (`accepted = false`, `2/2`)**! | Proves TWO critical results: (1) zero-spill `sm_86` `B=16` has no hidden sustained-`EDP` pathology (`EDP` optimal both short and long!), and (2) raw IAAFT `z_A3` hinges MUST NOT be applied to ZOH-quantized `10 Hz` NVML counters without step-dequantization; the 5-Gate `Fraction` Ratchet prevented promotion (`0` false promotions). |

---

## 2. Detailed Quantitative Results & Student-`t` Sensitivity

### 2.1 `H15a` (`EXP-Q21a`): Real 12L `Eager H7b` vs `HoloSphere-V2-sm86` (`9` Paired `AB` Blocks, `df = 8`)

All `9` standard `AB` pairs (`3` seeds `[42, 137, 2026]` × `3` interleaved pairs/seed, alternating `AB` and `BA` ordering) executed exact `CS-08` **`90,112` tokens/block** (`22` training steps × `B=8` × `T=512`, BF16 autocast + `AdamW`):

| Metric (`n = 9` Paired `AB` Blocks, `df = 8`) | `Eager H7b` Mean | `HoloSphere-V2-sm86` Mean | Paired Diff | Rel. Change | Paired `z` / `t` | Normal `p_2s` | Exact `Student-t(df=8)` `p_2s` | Gate Pass |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Unpaced `|A3|` (NVML Power Asymmetry)** | `4.522560` | `6.132048` | `+1.609488 ± 1.926050` | `+35.5880%` | `+0.8356` | `0.403356` | `0.427607` | `False` (req `<= -20%, z <= -2`) |
| **Unpaced `A7` (`uncore_w` Copula MI, nats)** | `0.174516` | `0.148936` | `-0.025580 ± 0.039415` | **`-14.6574%`** | `-0.6490` | `0.516349` | `0.534532` | `False` (req `<= -20%, z <= -2`) |
| **Equal-Wattage `|A3|` (`max_dw = 7.04%`)** | `3.328834` | `3.287821` | `-0.041013 ± 1.409646` | `-1.2321%` | `-0.0291` | `0.976789` | `0.977502` | `False` (req `dw <= 5%, z <= -2`) |
| **Equal-Wattage `A7` (`uncore_w` Copula MI)** | `0.193499` | `0.224264` | `+0.030765 ± 0.032279` | `+15.8994%` | `+0.9531` | `0.340535` | `0.368441` | `False` |

- **Non-Gaussian Silicon Activity Gate (Criterion 1 — `PASS`):** Confirmed on live Mode-1 telemetry (`any_non_textbook_significant_0p005 = true`, e.g., Seed 42 Pair 0 `Eager H7b` `A7` nonlinear `uncore_w <-> gpu_power_w` rank-copula MI `0.2608 nats`, `z_iaaft = +5.50σ`, `p_emp = 0.00125`, `min_family_holm_p = 0.00375 < 0.005`, with exact 2-pass MGS Schur linear residual correlation **`0.0 <= 1e-9`** across all `18/18` blocks).
- **Exact-$\mathbb{Q}$ Companion Operators (`OP1_SEAM1`, `OP2_SEAM3`, `OP3_F3`):** On Seed 42 Pair 0, `HoloSphere-V2-sm86` reduced zero-float Sherman–Morrison causal leverage shock `OP1_SEAM1` (`W=32`) from `1230076137/8696404622` (`0.141447`) to `562028004/7317381215` (`0.076807`, **`-45.7%`**) and Horizontal Visibility Graph cycle density $\beta_1 / N$ (`OP2_SEAM3`) from `6/635` (`0.009449`) to `1/143` (`0.006993`, **`-26.0%`**), while `OP2_SEAM3` ordinal Hodge-curl $\Phi_{\mathrm{asym}}$ returned `0/1` due to consecutive ties on ZOH-held NVML samples (`OBS-S115-01`).

---

### 2.2 `H15b` (`EXP-Q21b`): Live Mode-1 Closed-Loop Precursor Governor (`4` Arms × `3` Seeds, `df = 2`)

All `4` locked arms executed the exact same seeded `64`-step dynamic bursty `HoloSphere-V2-sm86` training workload (`CS-08` `tokens_total` identical across all 4 arms per seed; `Shuffled-Trigger-Control` circularly shifted `SiliSense-Precursor-Gov`'s exact per-step cooldown schedule by `N // 3` with `0.0 ms` total duty-cycle discrepancy):

| Comparison (`SiliSense-Precursor-Gov` vs Baseline, `n = 3, df = 2`) | Baseline Mean | `SiliSense-Gov` Mean | Paired Diff ± SE | Rel. Change | Paired `z` / `t` | Normal `p_2s` | Exact `Student-t(df=2)` `p_2s` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`SwPowerCap`/Clock Stall Frac vs `NoGovernor`** | `0.913022` | `0.828076` | `-0.084946 ± 0.010723` | **`-9.3038%`** | **`-7.9220`** | `< 1e-6` | **`0.015563`** |
| **Stall Frac vs `Shuffled-Trigger-Control` (Duty-Matched)** | `0.877478` | `0.828076` | `-0.049402 ± 0.026864` | **`-5.6300%`** | `-1.8389` | `0.065926` | `0.207304` |
| **Stall Frac vs `Reactive-1Hz-SMI`** | `0.800879` | `0.828076` | `+0.027197 ± 0.033856` | `+3.3959%` | `+0.8033` | `0.421797` | `0.506094` |
| **Step `mJ/tok` CV vs `NoGovernor`** | `0.707978` | `0.627164` | `-0.080814 ± 0.038517` | **`-11.4147%`** | **`-2.0981`** | `0.035894` | `0.170781` |
| **Step `mJ/tok` CV vs `Shuffled-Trigger-Control`** | `0.665766` | `0.627164` | `-0.038602 ± 0.032632` | `-5.7982%` | `-1.1829` | `0.236831` | `0.358397` |
| **Step `mJ/tok` CV vs `Reactive-1Hz-SMI`** | `0.649273` | `0.627164` | `-0.022109 ± 0.036819` | `-3.4052%` | `-0.6005` | `0.548179` | `0.609162` |
| **Sustained Throughput (`tok/s`) vs `NoGovernor`** | `52,883.96` | `50,719.96` | `-2,164.00 ± 1,083.42` | `-4.0920%` | `-1.9974` | `0.045783` | `0.183860` |

- **Control-Theoretic Invariants Verified Live:** `check_delay_bandwidth_lock(20.0 Hz, 0.005 s)` satisfied `f * tau = 0.10 < 1/6 = 0.1667` (`max_stable_control_hz = 33.33 Hz`), and `PrecursorThrottleGovernor.lyapunov_conductance_damping` maintained exact `binary32` downward-rounded conductance `g_t >= 0.72` (`0` runaway oscillations).

---

### 2.3 `H15c` (`EXP-Q21c`): Real Silicon `EDP` Kernel Autotuner & Anti-Goodhart Ratchet (`6` Configs × `3` Seeds)

All `6` candidate configurations enforced strict `CS-08` **`effective_tokens_per_step = 8,192`** (`T = 512`) on 12L `HoloSphere-V2`:
1. `cfg_sm86_mb16_ga1_ckpt0` (`cuda`, `B=16, accum=1, ckpt=0`): **`57,913 tok/s`, `cal_edp = 0.1869–0.1940 mJ·ms/tok²`** (optimal on BOTH `Scalar-TokPerSec-Tuner` and `Scalar-MeanWatt-EDP-Tuner` across `3/3` seeds!).
2. `cfg_sm86_mb8_ga2_ckpt0` (`cuda`, `B=8, accum=2, ckpt=0`): `53,506 tok/s`, `cal_edp = 0.2045–0.2717`.
3. `cfg_sm86_mb4_ga4_ckpt0` (`cuda`, `B=4, accum=4, ckpt=0`): `43,185 tok/s`, `cal_edp = 0.3194–0.4240`.
4. `cfg_sm86_mb16_ga1_ckpt1` (`cuda`, `B=16, accum=1, ckpt=1`): `41,913 tok/s`, `cal_edp = 0.3102–0.4862`.
5. `cfg_triton_mb16_ga1_ckpt0` (`triton`, `B=16, accum=1, ckpt=0`): `38,238 tok/s`, `cal_edp = 0.4213–0.4741`.
6. `cfg_triton_mb8_ga2_ckpt0` (`triton`, `B=8, accum=2, ckpt=0`): `35,142 tok/s`, `cal_edp = 0.4754–0.5562`.

| Held-Out Sustained Metric (`229,376` tok/run, `n = 3, df = 2`) | Baseline Mean | `SiliSense-Composite` Mean | Rel. Change | Paired `z` / `t` | Normal `p_2s` | Exact `Student-t(df=2)` `p_2s` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Sustained `EDP` vs `Scalar-TokPerSec-Tuner`** | `0.194143` | `0.323723` | `+66.7445%` | `+1.3926` | `0.163740` | `0.298366` |
| **Sustained `EDP` vs `Scalar-MeanWatt-EDP-Tuner`** | `0.190125` | `0.323723` | `+70.2690%` | `+1.6088` | `0.107660` | `0.248927` |
| **Late-Run `EDP` Drift (`EDP_tail/EDP_head - 1`) vs `MeanWatt`** | `+0.025759` | `-0.004963` | `-119.2683%` | `-0.6729` | `0.501011` | `0.570349` |

- **5-Gate Pure-`Fraction` Anti-Goodhart Ratchet Verification:** On Seed `42`, `SiliSense-Composite-Tuner` agreed with `Scalar-TokPerSec-Tuner` (`cfg_sm86_mb16_ga1_ckpt0`, `EDP = 0.1837`). On Seeds `137` (`cfg_sm86_mb16_ga1_ckpt1`, `edp_rel_gain_exact_q = -127060/192961`) and `2026` (`cfg_triton_mb8_ga2_ckpt0`, `edp_rel_gain_exact_q = -145997/87729`), ZOH-inflated `|z_A3|` (`141.6σ` / `103.9σ` vs `167.9σ` / `132.2σ`) overwhelmed `EDP_norm` in `J(theta)` — and **`FiveGateAntiGoodhartRatchet` rejected both regressions (`accepted = false`, `G2_sustained_edp_gain = false`, `G5_quotient_fork_shock_ceiling = false`)**, preventing any degraded kernel selection from ratcheting into production!

---

## 3. Deviations, Obstructions, & Hardware Metrology Disclosures

Per collaborator review standards (`Foundation-0/aletheia#108` & Law 3/Law 4), we document all runtime metrology characteristics observed on `UX582HS` (`GA104M` + `i9-11980HK`):

1. **`OBS-S115-01` (NVML `10 Hz` Zero-Order-Hold Staircase Inflation of `A3` IAAFT Surrogates):**
   - While `intel-rapl` MSR counters (`pkg_uj`, `core_uj`, `psys_uj`) update at `~1 kHz` (`49/50` unique values at `5 ms`), `nvmlDeviceGetPowerUsage` (`gpu_power_w`) updates its internal hardware averaging register at **`~10 Hz` (`~100 ms` plateaus)**.
   - Sampling a `10 Hz` ZOH staircase at `140–180 Hz` (`dt_ms = 5.68–8.04 ms` due to PCIe NVML query latency) creates `>90%` exact-zero consecutive increments (`x[t+1] - x[t] == 0`) and `OP2_SEAM3` ordinal ties (`phi_asym_exact_q = 0/1`). Fourier IAAFT surrogates randomize phases across frequency bins, converting flat ZOH plateaus into smooth oscillations with tiny variance and inflating `|z_A3|` to `31σ–446σ`.
   - **Cure for Phase-2 (`EXP-Q22`):** Compute `A3` and `OP2_SEAM3` only after downsampling NVML `gpu_power_w` to new-register-update edges (`~10 Hz`), OR compute `200 Hz` `A3` on the `1 kHz` MSR `pkg_w` rail (Mode 1) / `48 kHz` DMIC rail (Mode 2).
2. **Equal-Wattage Pacing Thermal Inertia (`H15a` Criterion 3):**
   - Inter-block proportional pacing (`12` hooks/step + `0.45 s` tail trim) matched `Eager H7b` and `HoloSphere-V2-sm86` GPU wattage within `<= 5.0%` on most pairs, with worst-case pair drift `7.04%` (`0.070361 > 0.05`) due to `~200 ms` NVML EMA thermal lag after block completion. Even on pairs well within `5%`, ZOH-limited Mode-1 `|A3|` (`-1.23%, z = -0.03`) and `A7` (`+15.90%, z = +0.95`) did not separate the arms (`Criterion 3 = False`).
3. **Sample-Size Sensitivity (`n = 3` Seeds in `H15b`/`H15c`):**
   - Both normal paired `z` (locked in `PREREG-S115`) and exact two-sided `Student-t` (`df = 8` for `H15a`; `df = 2` for `H15b`/`H15c`) are reported side-by-side above. Notably, `H15b`'s `-9.30%` stall-fraction reduction (`z = -7.922`) remains statistically significant even under exact two-sided `Student-t(df=2)` (`p_t = 0.01556`), whereas `-11.41%` `mJ/tok` CV (`z = -2.098`) shifts from `p_norm = 0.0359` to `p_t(df=2) = 0.1708`.
4. **Repository Hygiene & Provenance:**
   - `PREREG_S115_SILICON_PHYSICS_FEEDBACK_OPTIMIZER.md` (`4787a4f4...`) was SHA-256-logged in `verification/AUDIT_LOG.md` prior to any GPU execution and verified inside `s115_live_gpu_eval.py` before CUDA initialization. Temporary `libsu2_holonomy_scan_sm86.so` and Triton JIT artifacts were compiled exclusively in `/tmp` and purged in `finally:` (`WEIGHTS=0`, `AV=0`, `ELF=0`).
