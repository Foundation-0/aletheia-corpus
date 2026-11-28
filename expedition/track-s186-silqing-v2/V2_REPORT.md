# Track S186 (EXP-Q86 Silqing V2) Verification Report

- **Overall Kill-Gate Verdict:** `FAIL` (`KG-SQB1=True`, `KG-SQB2=True`, `KG-SQB3=False` [Riccati=`False`], `KG-SQB4=False`)
- **Pack Reuse:** `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12067738528` B, `0.0 s`, SHA256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`)
- **Compile & Audit (`sm_86`):** `39` main / `139` bench kernels, `max_regs=48`, `stack=0`, `spill=0`, `SASS LDL/STL=0/0`
- **KG-SQB1 Parity & Safety:** `B=1 err=8.58e-06` (`cos=1.0000001`, top-1 `True`), `B=16 err=2.88e-04` (`cos_min=0.9999999`, top-1 `16/16`), `P223c diff=0.00e+00`, VRAM `6.179 GiB`, `dyn_alloc_1k=0`, clean SEC/DED `0/0`, SEC `3/3`, DED `3/3`, IRIS `1/1`
- **KG-SQB2 ClassLRU/CRF & P223a (`B=1 K=3`):** `chatter_cut=0.9741`, `hit_rate=0.9458` (`-0.0021` vs V1), `kirchhoff_imb=0`, `p223a_recall=0.8996` (`-0.0007` vs V1), `cold_stall_frac=0.2712` (`-0.1751` vs V1)
- **KG-SQB3 Riccati (`p>=3`) + LoopCD-Hidden + Goodfire:** `eta_p3=0.25`, `eta_p4=0.35`, `alpha_cay=0.0`, `beta_keep_p4=0.55`, `rho_tot_p4=0.56`, `LoopCD om={'omega_k1': 0.0, 'omega_k2': 0.3, 'omega_k3': -0.1, 'omega_k4': -0.15, 'outlier_rms_thresh': 8.0}`, `s97_leak=1.81e-07` (V1 `0.471`), `k3_wt2_drift=+0.0016`, `p3_rho=0.5600` (V1 `0.7467`), `p3_sr=0.4542`, `p3_cos=0.9011`, `L17_k4_cos=0.9200`, `K=4 NLL WT2=2.6194` (<2.8860), `CD=0.9660` (<1.4903), `GSM=1.3874` (<1.2832, `-0.0029` vs V1); `Adaptive held-out mean_k=2.011` (V1 `5.0`), `WT2 NLL=3.2704` (`drift=+0.7237`, V1 `+0.1651`)
- **Fast Diagnostic `#15550` & `Goodfire d_2027`:** `msg_down BF16 rel=0.000e+00`, `QR orth err=5.10e-09`, `Goodfire peak |h|/rms=38.34` (L18, orbit top_ch=[2027, 2027, 924, 2027, 2027], `ch2027` max ratio `34.52`)

## Calibration-Only Adaptive Halting Pareto Table (`wt2_val`)

| K range | tau_res (k1/k2) | tau_cos (k1/k2) | mean_k | cal WT2 NLL | drift vs K=3 | <=2.4 & <=0.02 |
|---|---|---|---|---|---|---|
| 1..5 | 0.866/0.859 | 0.30/0.55 | 2.558 | 1.9726 | +0.3820 | False |
| 1..5 | 0.976/0.898 | 0.17/0.55 | 1.842 | 2.2822 | +0.6916 | False |
| 1..5 | 1.073/0.967 | 0.17/0.35 | 1.279 | 2.3706 | +0.7801 | False |
| 1..5 | 0.994/1.099 | 0.14/0.25 | 1.321 | 2.4217 | +0.8312 | False |
| 1..5 | 1.143/1.187 | 0.15/0.15 | 1.168 | 2.3580 | +0.7675 | False |
| 1..5 | 0.650/0.950 | 0.45/0.45 | 2.284 | 1.9719 | +0.3814 | False |
| 1..5 | 0.850/1.150 | 0.35/0.35 | 2.116 | 1.9696 | +0.3791 | False |
| 2..5 | 0.000/1.011 | 1.00/0.55 | 2.211 | 1.9821 | +0.3915 | False |

## KG-SQB4 NVML Throughput, Energy & Rooflines (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

- **Measured GPU D2D Ceiling:** `341.58 GB/s`
- **B=1 K=3 (1000 steps):** `32.33 tok/s` (`-13.33` vs V1 `45.66`), `avg_power=70.57 W`, `energy_j_per_tok=2.1836`, `energy_tok_per_j=0.4580`, `energy_wh_run=0.606543`, `peak_temp_c=74.0`
- **B=1 Adaptive (300 steps):** `37.54 tok/s` (`mean_k=2.053`, `+7.43` vs V1 `30.11`), `65.55 W`, `1.7477 J/tok`, `0.5722 tok/J`, `0.145640 Wh`, `74.0 C`
- **B=1 K=1 (300 steps):** `62.90 tok/s` (`-33.07` vs V1 `95.97`), `69.87 W`, `1.1110 J/tok`, `0.9001 tok/J`, `0.092582 Wh`, `74.0 C`
- **B=16 K=3 (64 steps):** `123.10 tok/s` (`-28.35` vs V1 `151.45`), `73.86 W`, `0.6001 J/tok`, `1.6663 tok/J`, `0.170708 Wh`, `75.0 C`
- **B=16 K=3 Profile Breakdown (ms/step):** `total=161.33` (`attn_rtr=21.58`, `hot_moe=90.62`, `cold_cpu=34.56` [`-8.34` vs V1 `42.9`], `post_mlp=3.39`, `lm_head=1.92`)
- **Hardware Ceiling Accounting (Law 4):** V2 applies zero weight copies on top of immutable 12.07 GB Form-B .slqi: double-GS Riccati + LoopCD-Hidden + Goodfire outlier guard + ClassLRU CRF(128) + SWAR127/BITALG/Q22 AVX-512 + Split-K Dual-Pair MMA / DP4A S_TILE=8 / __byte_perm 4.5bpw. Any remaining ceilings trace directly to measured GDDR6/DDR4/65-80W laptop TDP bounds.
- **Mandatory Energy Disclaimer (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
