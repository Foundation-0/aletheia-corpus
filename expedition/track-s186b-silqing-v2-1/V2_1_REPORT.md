# Track S186b (EXP-Q86b Silqing V2.1) Verification Report

- **Overall Kill-Gate Verdict:** `FAIL` (`KG-SQB1=False` [P223c A/B reclassified unverified pending post-release GPU re-run], `KG-SQB2=True` [prior 1-hit LRU denominator run; filtered LRU comparator wired in R2], `KG-SQB3=False` [Riccati=`False`], `KG-SQB4=False`)
- **Pack Reuse:** `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12067738528` B, `0.0 s`, SHA256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`)
- **Compile & Audit (`sm_86`):** `39` main / `135` bench / `135` shared kernels, `max_regs=48`, `stack=0`, `spill=0`, `SASS LDL/STL=0/0`
- **KG-SQB1 Parity & Safety:** `B=1 err=9.06e-06` (`cos=1.0000000`, top-1 `True`), `B=16(seq_pos=0) err=3.36e-04` (`cos_min=0.9999999`, top-1 `16/16`), `P223c diff=unverified` (prior vacuous NaN-only `0.00e+00` check invalidated; real `collapse_kv_1pass_` A/B + multi-`seq_pos` `B=16`/`B=2` + runtime DED/IRIS trap checks wired in R2 for post-release GPU re-run), VRAM `6.179 GiB`, `dyn_alloc_1k=0`, clean SEC/DED `0/0`, SEC `3/3`, DED `3/3`, IRIS `1/1`
- **KG-SQB2 ClassLRU/CRF & P223a (`B=1 K=3`):** `chatter_cut=0.9740` (vs 1-hit LRU in prior GPU snapshot; admission-filtered `lru_filtered_swaps` denominator + per-split HYST-2 reset + `age_steps>>6` CRF 8-tier fix wired in R2 for next GPU run), `hit_rate=0.9459` (`-0.0020` vs V1, `+0.0001` vs V2), `kirchhoff_imb=0` (non-tautological arena/bijection audit wired in R2), `p223a_recall=0.8994` (`-0.0009` vs V1), `cold_stall_frac=0.3195` (`-0.1268` vs V1, `+0.0483` vs V2)
- **KG-SQB3 Riccati (`p>=3`) + LoopCD-Hidden + Goodfire:** `eta_p3=0.25`, `eta_p4=0.35`, `alpha_cay=0.0`, `beta_keep_p4=0.55`, `rho_tot_p4=0.56`, `LoopCD om={'omega_k1': 0.0, 'omega_k2': 0.3, 'omega_k3': -0.1, 'omega_k4': -0.15, 'outlier_rms_thresh': 8.0}`, `s97_leak=2.31e-07` (V1 `0.471`, V2 `1.81e-07`), `k3_wt2_drift=+0.0016`, `p3_rho=0.5600` (V1 `0.7467`), `p3_sr=0.4542`, `p3_cos=0.9011`, `L17_k4_cos=0.9200`, `K=4 NLL WT2=2.6194` (<2.8860 PASS), `CD=0.9660` (<1.4903 PASS), `GSM=1.3874` (>1.2832 FAIL, `-0.0029` vs V1); `Adaptive held-out mean_k=2.011` (V1 `5.0`), `WT2 NLL=3.2704` (`drift=+0.7237`, V1 `+0.1651`)
- **Fast Diagnostic `#15550` & `Goodfire d_2027`:** `msg_down BF16 rel=0.000e+00`, `QR orth err=5.10e-09`, `Goodfire peak |h|/rms=38.34` (L18, orbit top_ch=[2027, 2027, 924, 2027, 2027], `ch2027` max ratio `34.52`)

## Calibration-Only Adaptive Halting Pareto Table (`wt2_val`)

| K range | tau_res (k1/k2) | tau_cos (k1/k2) | mean_k | cal WT2 NLL | drift vs K=3 | <=2.4 & <=0.02 |
|---|---|---|---|---|---|---|
| 1..5 | 0.866/0.859 | 0.30/0.55 | 2.558 | 1.9734 | +0.3836 | False |
| 1..5 | 0.976/0.898 | 0.17/0.55 | 1.842 | 2.2822 | +0.6923 | False |
| 1..5 | 1.073/0.967 | 0.17/0.35 | 1.279 | 2.3706 | +0.7808 | False |
| 1..5 | 0.994/1.099 | 0.14/0.25 | 1.321 | 2.4217 | +0.8319 | False |
| 1..5 | 1.143/1.187 | 0.15/0.15 | 1.168 | 2.3580 | +0.7682 | False |
| 1..5 | 0.650/0.950 | 0.45/0.45 | 2.284 | 1.9719 | +0.3821 | False |
| 1..5 | 0.850/1.150 | 0.35/0.35 | 2.116 | 1.9698 | +0.3799 | False |
| 2..5 | 0.000/1.011 | 1.00/0.55 | 2.211 | 1.9821 | +0.3923 | False |

## KG-SQB4 NVML Throughput, Energy & Rooflines (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

- **Measured GPU D2D Ceiling:** `340.52 GB/s`
- **B=1 K=3 (1000 steps):** `46.16 tok/s` (`+0.50` vs V1 `45.66`, `+13.83` vs V2 `32.33`), `avg_power=76.49 W`, `energy_j_per_tok=1.6578`, `energy_tok_per_j=0.6032`, `energy_wh_run=0.460505`, `peak_temp_c=75.0`
- **B=1 Adaptive (300 steps):** `61.81 tok/s` (`mean_k=2.053`, `+31.70` vs V1 `30.11`, `+24.27` vs V2 `37.54`), `77.69 W`, `1.2579 J/tok`, `0.7950 tok/J`, `0.104828 Wh`, `76.0 C`
- **B=1 K=1 (300 steps):** `91.34 tok/s` (`-4.63` vs V1 `95.97`, `+28.44` vs V2 `62.90`), `76.66 W`, `0.8395 J/tok`, `1.1912 tok/J`, `0.069955 Wh`, `75.0 C`
- **B=16 K=3 (64 steps):** `151.26 tok/s` (`-0.19` vs V1 `151.45`, `+28.16` vs V2 `123.10`), `75.57 W`, `0.4998 J/tok`, `2.0008 tok/J`, `0.142166 Wh`, `75.0 C`
- **B=16 K=3 Profile Breakdown (ms/step):** `total=142.22` (`+16.69` vs V1 `125.53`, `-19.11` vs V2 `161.33`; `attn_rtr=21.95`, `hot_moe=51.55` [`+1.39` vs V1 `50.16`, `-39.07` vs V2 `90.62`], `cold_cpu=62.56` [`+19.65` vs V1 `42.91`, `+28.00` vs V2 `34.56`], `post_mlp=3.40`, `lm_head=1.97`)
- **Hardware Ceiling Accounting (Law 4):** V2.1 applies zero weight copies on top of immutable 12.07 GB Form-B .slqi: fuses V1 fast IMMA K=64 hot_b2/b3 (b_star=6, max_cpu_jobs=128, Stage B2 parallelized for B=1) with V2 Split-K BF16 MMA / __fmul_rn + fused KV write, Q22 hybrid AVX-512 (`SWAR127` is a selftest-contract-only helper on `[1..127]` with fail-closed domain guards; runtime `dpbusd` GEMVs support full signed INT8 including `0x00`), ClassLRU CRF(128) (`age_steps >> 6`) + admission-filtered LRU comparator + Monna 2^7, double-GS Riccati S97/K=5 contraction, LoopCD-Hidden, Goodfire outlier guard, and P233c KV-collapse A/B. Any remaining ceilings trace directly to frozen Form-B weights and GDDR6/DDR4/65-80W laptop TDP bounds. Note: in locked `ARCHITECTURE_SILQING_V2_1.md:15` (SHA256-anchored prereg artifact), the line-15 `SWAR127` phrasing applies strictly to the standalone selftest contract helper rather than the live `dpbusd` GEMV runtime path.
- **Mandatory Energy Disclaimer (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
