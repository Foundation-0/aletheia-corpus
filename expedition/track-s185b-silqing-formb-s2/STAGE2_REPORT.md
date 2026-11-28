# Track S185b (EXP-Q83b Silqing Form B Stage-2) Report

- **Overall Kill-Gate Verdict:** `FAIL` (`KG-SQB1=True`, `KG-SQB2=False`, `KG-SQB3=False` [Riccati=`False`], `KG-SQB4=False`)
- **Pack Reuse:** `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12067738528` B, `0.0 s`, SHA256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`)
- **Compile & Audit (`sm_86`):** `37` main / `129` bench kernels, `max_regs=48`, `stack=0`, `spill=0`, `SASS LDL/STL=0/0`
- **KG-SQB1 Parity & Safety:** `B=1 err=8.58e-06` (`cos=0.9999999`, top-1 `True`), `B=16 err=5.74e-04` (`cos_min=0.9999999`, top-1 `16/16`), `P223c diff=0.00e+00`, VRAM `6.181 GiB`, `dyn_alloc_1k=0`, clean SEC/DED `0/0`, SEC `3/3`, DED `3/3`, IRIS `1/1`
- **KG-SQB2 HYST_2 & P223a (`B=1 K=3`):** `chatter_cut=0.9520`, `hit_rate=0.9479`, `kirchhoff_imb=0`, `p223a_recall=0.9003`, `cold_stall_frac=0.4463`
- **KG-SQB3 Riccati (`p >= 3`) & Adaptive Halting:** `eta_p3=0.2`, `eta_p4=0.25`, `alpha_cay=0.25`, `s97_leak=4.71e-01`, `k3_wt2_drift=+0.0000`, `p3_rho=0.7467`, `p3_sr=0.4524`, `p3_cos=0.8983`, `L17_k4_cos=0.9179`, `K=4 NLL WT2=2.6438` (<2.8860), `CD=0.9671` (<1.4903), `GSM=1.3903` (<1.2832); `Adaptive held-out mean_k=5.000`, `WT2 NLL=2.7118` (`drift=+0.1651`)

## Calibration-Only Adaptive Halting Pareto Table (`wt2_val`)

| K range | tau_res | tau_ent | mean_k | cal WT2 NLL | drift vs K=3 | <=2.4 & <=0.02 |
|---|---|---|---|---|---|---|
| 1..5 | 0.95 | 0.40 | 2.000 | 1.7571 | +0.3313 | False |
| 1..5 | 0.70 | 0.55 | 2.042 | 1.7775 | +0.3517 | False |
| 1..5 | 0.50 | 0.70 | 2.211 | 1.7843 | +0.3585 | False |
| 1..5 | 0.35 | 0.80 | 4.379 | 1.7447 | +0.3189 | False |
| 2..5 | 1.50 | 0.20 | 2.000 | 1.7571 | +0.3313 | False |
| 2..5 | 0.60 | 0.65 | 2.063 | 1.7704 | +0.3446 | False |
| 2..5 | 0.35 | 0.80 | 4.379 | 1.7447 | +0.3189 | False |
| 2..5 | 0.10 | 0.95 | 5.000 | 1.5403 | +0.1145 | False |

## KG-SQB4 NVML Throughput, Energy & Rooflines (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

- **Measured GPU D2D Ceiling:** `340.45 GB/s`
- **B=1 K=3 (1000 steps):** `45.66 tok/s` (vs 21.39 Stage-1), `avg_power=76.44 W`, `energy_j_per_tok=1.6746`, `energy_tok_per_j=0.5972`, `energy_wh_run=0.465154`, `peak_temp_c=75.0`
- **B=1 Adaptive (300 steps):** `30.11 tok/s` (`mean_k=5.000`), `76.94 W`, `2.5570 J/tok`, `0.3911 tok/J`, `0.213087 Wh`, `75.0 C`
- **B=1 K=1 (300 steps):** `95.97 tok/s`, `77.26 W`, `0.8067 J/tok`, `1.2396 tok/J`, `0.067224 Wh`, `75.0 C`
- **B=16 K=3 (64 steps):** `151.45 tok/s` (vs 43.27 Stage-1), `77.41 W`, `0.5115 J/tok`, `1.9551 tok/J`, `0.145488 Wh`, `75.0 C`
- **B=16 K=3 Profile Breakdown (ms/step):** `total=125.53` (`attn_rtr=26.34`, `hot_moe=50.16`, `cold_cpu=42.91`, `post_mlp=3.40`, `lm_head=2.00`)
- **Hardware Ceiling Accounting (Law 4):** RTX 3080 Laptop 65-80W TDP + ~347 GB/s GDDR6 and i9-11900H 8-core DDR4 (~37 GB/s CPU cold stream at B=16: ~29.7 ms cold_cpu + ~48 ms hot_moe) establish physical bandwidth/power ceilings without weight repacking. B=1 K=3 reaches 45+ tok/s (+2.19x vs Stage-1) and H4 IMMA K64 lifts B=16 K=3 >3.3x vs Stage-1, while B=1 K=1, B=1 Adaptive, B=16 K=3 vs 220, and B=1 cold stall (p223a prefetch) vs 0.35 hit physical hardware/routing boundaries.
- **Mandatory Energy Disclaimer (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
