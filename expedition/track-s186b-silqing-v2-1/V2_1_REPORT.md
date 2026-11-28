# Track S186b (EXP-Q86b Silqing V2.1) Verification Report

- **Overall Kill-Gate Verdict:** `FAIL` (`KG-SQB1=False`, `KG-SQB2=True`, `KG-SQB3=False` [Riccati=`False`], `KG-SQB4=False`)
- **Pack Reuse:** `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12067738528` B, `0.0 s`, SHA256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`)
- **Compile & Audit (`sm_86`):** `39` main / `135` bench / `135` shared kernels, `max_regs=48`, `stack=0`, `spill=0`, `SASS LDL/STL=0/0`
- **KG-SQB1 Parity & Safety:** `B=1 err=9.06e-06` (`cos=1.0000000`, top-1 `True`), `B=16(pos=0) err=2.35e-04` (`cos_min=0.9999999`, top-1 `16/16`), `B=16(pos=0..7) err=3.81e-05`, `B=2(pos=0..259) err=1.06e-03`, `P223c step diff=1.61e-04` (`B=1 seq4 diff=4.44e+00`), VRAM `6.179 GiB`, `dyn_alloc_1k=0`, clean SEC/DED `0/0`, SEC `3/3`, DED `3/3`, IRIS `1/1`, runtime traps `3/3`
- **KG-SQB2 ClassLRU/CRF & P223a (`B=1 K=3`):** `chatter_cut=0.9622` (vs filtered LRU; `0.9700` vs 1-hit LRU), `hit_rate=0.9507` (`+0.0028` vs V1, `+0.0049` vs V2), `kirchhoff_imb=0`, `p223a_recall=0.8967` (`-0.0036` vs V1), `cold_stall_frac=0.3165` (`-0.1298` vs V1, `+0.0453` vs V2)
- **KG-SQB3 Riccati (`p>=3`) + LoopCD-Hidden + Goodfire:** `eta_p3=0.25`, `eta_p4=0.35`, `alpha_cay=0.0`, `beta_keep_p4=0.55`, `rho_tot_p4=0.56`, `LoopCD om={'omega_k1': 0.0, 'omega_k2': 0.3, 'omega_k3': -0.1, 'omega_k4': -0.15, 'outlier_rms_thresh': 8.0}`, `s97_leak=1.93e-07` (V1 `0.471`, V2 `1.81e-07`), `k3_wt2_drift=+0.0016`, `p3_rho=0.5600` (V1 `0.7467`), `p3_sr=0.4542`, `p3_cos=0.9011`, `L17_k4_cos=0.9200`, `K=4 NLL WT2=2.6194` (<2.8860 PASS), `CD=0.9660` (<1.4903 PASS), `GSM=1.3874` (>1.2832 FAIL, `-0.0029` vs V1); `Adaptive held-out mean_k=2.011` (V1 `5.0`), `WT2 NLL=3.2704` (`drift=+0.7237`, V1 `+0.1651`)
- **Fast Diagnostic `#15550` & `Goodfire d_2027`:** `msg_down BF16 rel=0.000e+00`, `QR orth err=5.10e-09`, `Goodfire peak |h|/rms=38.34` (L18, orbit top_ch=[2027, 2027, 924, 2027, 2027], `ch2027` max ratio `34.52`)

## Calibration-Only Adaptive Halting Pareto Table (`wt2_val`)

| K range | tau_res (k1/k2) | tau_cos (k1/k2) | mean_k | cal WT2 NLL | drift vs K=3 | <=2.4 & <=0.02 |
|---|---|---|---|---|---|---|
| 1..5 | 0.866/0.859 | 0.30/0.55 | 2.558 | 1.9734 | +0.3829 | False |
| 1..5 | 0.976/0.898 | 0.17/0.55 | 1.842 | 2.2822 | +0.6916 | False |
| 1..5 | 1.073/0.967 | 0.17/0.35 | 1.279 | 2.3706 | +0.7801 | False |
| 1..5 | 0.994/1.099 | 0.14/0.25 | 1.321 | 2.4217 | +0.8312 | False |
| 1..5 | 1.143/1.187 | 0.15/0.15 | 1.168 | 2.3580 | +0.7675 | False |
| 1..5 | 0.650/0.950 | 0.45/0.45 | 2.284 | 1.9719 | +0.3814 | False |
| 1..5 | 0.850/1.150 | 0.35/0.35 | 2.116 | 1.9696 | +0.3791 | False |
| 2..5 | 0.000/1.011 | 1.00/0.55 | 2.211 | 1.9821 | +0.3915 | False |

## KG-SQB4 NVML Throughput, Energy & Rooflines (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

- **Measured GPU D2D Ceiling:** `348.86 GB/s`
- **B=1 K=3 (1000 steps):** `46.38 tok/s` (`+0.72` vs V1 `45.66`, `+14.05` vs V2 `32.33`), `avg_power=76.65 W`, `energy_j_per_tok=1.6534`, `energy_tok_per_j=0.6048`, `energy_wh_run=0.459274`, `peak_temp_c=75.0`
- **B=1 Adaptive (300 steps):** `60.93 tok/s` (`mean_k=2.053`, `+30.82` vs V1 `30.11`, `+23.39` vs V2 `37.54`), `76.18 W`, `1.2513 J/tok`, `0.7992 tok/J`, `0.104271 Wh`, `75.0 C`
- **B=1 K=1 (300 steps):** `85.60 tok/s` (`-10.37` vs V1 `95.97`, `+22.70` vs V2 `62.90`), `72.49 W`, `0.8473 J/tok`, `1.1803 tok/J`, `0.070605 Wh`, `75.0 C`
- **B=16 K=3 (64 steps):** `144.13 tok/s` (`-7.32` vs V1 `151.45`, `+21.03` vs V2 `123.10`), `73.98 W`, `0.5136 J/tok`, `1.9472 tok/J`, `0.146080 Wh`, `74.0 C`
- **B=16 K=3 Profile Breakdown (ms/step):** `total=139.73` (`+14.20` vs V1 `125.53`, `-21.60` vs V2 `161.33`; `attn_rtr=21.89`, `hot_moe=52.73` [`+2.57` vs V1 `50.16`, `-37.89` vs V2 `90.62`], `cold_cpu=58.90` [`+15.99` vs V1 `42.91`, `+24.34` vs V2 `34.56`], `post_mlp=3.42`, `lm_head=2.01`)
- **Hardware Ceiling Accounting (Law 4):** V2.1 applies zero weight copies on top of immutable 12.07 GB Form-B .slqi: fuses V1 fast IMMA K=64 hot_b2/b3 (b_star=6, max_cpu_jobs=128, Stage B2 parallelized for B=1) with V2 Split-K BF16 MMA / __fmul_rn + fused KV write, Q22 hybrid AVX-512 (SWAR127 is a selftest-contract-only helper on [1..127] with runtime dpbusd GEMVs supporting full signed INT8 including 0x00), ClassLRU CRF(128) (continuous crf_decay_rate(128u); crf_8tier_mult selftest-contract-only) + admission-filtered LRU chatter_cut + Monna 2^7, double-GS Riccati S97/K=5 contraction, LoopCD-Hidden, Goodfire outlier guard, and P233c KV-collapse A/B. Any remaining ceilings trace directly to frozen Form-B weights and GDDR6/DDR4/65-80W laptop TDP bounds.
- **Mandatory Energy Disclaimer (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **R3/R4 Harness & Prose Hardening (CPU + SASS Verified; Live GPU Metrics Unmodified):** All live RTX 3080 numbers above remain unmodified from the R2 silicon run (`PREREG` `8c800256...`, `ARCH` `68ac069f...`). Post-R2 hardening (`R1..R6` and R4 polish `D1..D4`) patched hardened AST + comment-stripped C/CUDA backprop scanning (`autograd.grad`, `getattr`, aliases) & pending-rerun `backprop_bytes_0` cross-checking (`verify_s186b_silqing.py`), per-sub-arm `silqing_engine_reset_hyst2()` isolation across every intra-candidate Riccati/LoopCD/adaptive split, `init_hyst2_tables()` + `reset_hyst2` parity across `P223c` A/B arms, `ARCHITECTURE_SILQING_V2_1.md` / `V2_1_VERDICT.json` / `crf_8tier_mult` vs `crf_decay_rate(128u)` + `SWAR127` selftest-contract scope (`PREREG` `1ec765bc...`, `ARCH` `a18c3fbc...`), removal of `verify_s186b_silqing.py` self-exemption in repo hygiene scanning, and unconditional `k4_gsm8k_beats_baseline` + dynamic `base_gsm` inequality regex checks (`silqing/verify_silqing.py` & `verify_s186b_silqing.py`); a live GPU re-run is pending GPU availability to refresh silicon telemetry under the hardened harness.
