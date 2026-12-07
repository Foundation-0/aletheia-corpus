# Track S225 Stage-1 Report (`EXP-S225-KV-SHOWDOWN`): `0-bpw k_bias` x `H_8 kron Had.16.3` x `4-tok Sink` x `silistack#1 V120/V720` x `LAMQ PR#16 Paley Q_128`

- **Models:** `Qwen/Qwen2.5-1.5B-Instruct` (BF16) & `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `4.7304 bpw`, SHA-256 `b3746ebdf3a2bc68...`)
- **Model Pairing Note:** SiliQwen 2.0 (siliqwen_2.0_u1_mxfp8.slqw, 4.7304 bpw) is quantized Qwen/Qwen2.5-1.5B-Instruct (hidden=1536, 28 layers, 2 KV heads, 128 head_dim), matching Track S223 offline cache (models--Qwen--Qwen2.5-1.5B-Instruct @ 989aa7980e) and <=4.5 GiB RTX 3080 VRAM gate; Qwen2.5-3B-Instruct is absent from offline HF cache and exceeds 4.5 GiB in BF16.
- **PREREG.json SHA-256:** `76924a9e043ac74ad0295ac6d8c8bd858e8db886a1154ced2743443a914bcb83` | **Paired Outcomes SHA-256:** `f4b13bf8f940f97f419cb0c2accd3bec6775c209d930f58cfd066aeae3d12223`
- **Decision:** `FALSIFIED` (`overall_pass=False`)
- **Kill Gates:** `KG-1=False`, `KG-2=True`, `KG-3=True`, `KG-4=False`
- **Exact Geometry Proofs:** `H_8_Had16_3` & `Paley P_128` (`p=127`, non-symmetric) integer `M^T M = 128 I` flat `+-1/sqrt(128)`; `V120` `120` vertices / `14,400` `2I` closure, covering **`22.2388 deg`** vs unsound `18.0 deg` (`+23.28%` chord); `V720` exact Voronoi covering **`13.8923 deg`** vs empirical `13.5231 deg`; `C4 Table 1 = 66 B != 64 B` vs `V720 32 x uint16_t = 64 B` exact.

## 1. Held-Out Showdown Table (`WT2 L=2048`, `Passkey N=40`, `ARC-Easy N=300`, `L0..L27 SQNR`)

| Arm | Codec | `k_bias` | Sink | `Live bpw` | `WT2 PPL` | `Passkey (N=40)` | `L1024 / L2048` | `ARC-Easy` | `ARC L_ans` | `K_sig / L0 (dB)` | `V (dB)` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `bf16_kv` | `bf16` | `--` | `0` | `16.0000` | `9.708` | `100.0% (40/40)` | `100% / 100%` | `0.7700` | `-2.6378` | `--` | `--` |
| `r5_no_kbias_paley_s4_k3v2` | `scalar_rht` | `NO` | `4` | `2.5887` | `11588.137` | `0.0% (0/40)` | `0% / 0%` | `0.2400` | `-10.6341` | `-4.87 / -21.04` | `9.39` |
| `r5_no_kbias_v120_s4_kv` | `vq_v120` | `NO` | `4` | `5.7700` | `53666.126` | `0.0% (0/40)` | `0% / 0%` | `0.2467` | `-13.5586` | `-6.88 / -23.02` | `11.57` |
| `r5_wrong_kbias_s4_k3v2` | `scalar_rht` | `0-bpw` | `4` | `2.5887` | `480489.125` | `0.0% (0/40)` | `0% / 0%` | `0.2567` | `-14.2528` | `-25.78 / -41.96` | `-2.79` |
| `a1_h8had163_s0_k3v2` | `scalar_rht` | `0-bpw` | `0` | `2.5625` | `11.216` | `100.0% (40/40)` | `100% / 100%` | `0.7167` | `-2.9685` | `14.85 / 13.34` | `9.39` |
| `a1_h8had163_s0_k3v3` | `scalar_rht` | `0-bpw` | `0` | `3.0625` | `10.284` | `100.0% (40/40)` | `100% / 100%` | `0.7567` | `-2.6546` | `14.85 / 13.34` | `14.84` |
| `a2_h8had163_s4_k3v2` | `scalar_rht` | `0-bpw` | `4` | `2.5887` | `11.211` | `100.0% (40/40)` | `100% / 100%` | `0.7400` | `-2.8905` | `14.86 / 13.34` | `9.40` |
| `a2_h8had163_s4_k3v3` | `scalar_rht` | `0-bpw` | `4` | `3.0878` | `10.250` | `100.0% (40/40)` | `100% / 100%` | `0.7400` | `-2.6847` | `14.86 / 13.34` | `14.85` |
| `b1_paley_s0_k3v2` | `scalar_rht` | `0-bpw` | `0` | `2.5625` | `11.176` | `100.0% (40/40)` | `100% / 100%` | `0.7300` | `-3.1049` | `14.84 / 13.33` | `9.39` |
| `b1_paley_s4_k3v2` | `scalar_rht` | `0-bpw` | `4` | `2.5887` | `11.110` | `100.0% (40/40)` | `100% / 100%` | `0.7600` | `-2.9967` | `14.84 / 13.34` | `9.39` |
| `b1_paley_s4_k3v3` | `scalar_rht` | `0-bpw` | `4` | `3.0878` | `10.251` | `100.0% (40/40)` | `100% / 100%` | `0.7467` | `-2.7413` | `14.84 / 13.34` | `14.85` |
| `c1_v120_s0_kv` | `vq_v120` | `0-bpw` | `0` | `5.7500` | `11.818` | `97.5% (39/40)` | `95% / 100%` | `0.7633` | `-3.3074` | `11.54 / 10.66` | `11.57` |
| `c1_v120_s4_kv` | `vq_v120` | `0-bpw` | `4` | `5.7700` | `11.704` | `92.5% (37/40)` | `95% / 90%` | `0.7233` | `-2.9798` | `11.54 / 10.67` | `11.57` |
| `c2_v720_s0_64b` | `vq_v720` | `0-bpw` | `0` | `4.0000` | `10.321` | `100.0% (40/40)` | `100% / 100%` | `0.7733` | `-2.6135` | `16.20 / 14.29` | `16.26` |
| `c2_v720_s4_64b` | `vq_v720` | `0-bpw` | `4` | `4.0234` | `10.205` | `100.0% (40/40)` | `100% / 100%` | `0.7600` | `-2.7249` | `16.20 / 14.29` | `16.27` |
| `slqw_bf16_kv` | `bf16` | `--` | `0` | `16.0000` | `10.141` | `100.0% (40/40)` | `100% / 100%` | `0.7500` | `-2.6697` | `--` | `--` |
| `slqw_r5_no_kbias_paley_s4_k3v2` | `scalar_rht` | `NO` | `4` | `2.5887` | `11896.152` | `0.0% (0/40)` | `0% / 0%` | `0.2700` | `-10.5703` | `-4.86 / -21.08` | `9.39` |
| `slqw_r5_no_kbias_v120_s4_kv` | `vq_v120` | `NO` | `4` | `5.7700` | `56135.670` | `0.0% (0/40)` | `0% / 0%` | `0.2467` | `-13.5832` | `-6.86 / -23.06` | `11.57` |
| `slqw_r5_wrong_kbias_s4_k3v2` | `scalar_rht` | `0-bpw` | `4` | `2.5887` | `534330.285` | `0.0% (0/40)` | `0% / 0%` | `0.2467` | `-14.5935` | `-25.76 / -42.00` | `-2.80` |
| `slqw_a1_h8had163_s0_k3v2` | `scalar_rht` | `0-bpw` | `0` | `2.5625` | `11.984` | `100.0% (40/40)` | `100% / 100%` | `0.7200` | `-2.9790` | `14.85 / 13.31` | `9.39` |
| `slqw_a1_h8had163_s0_k3v3` | `scalar_rht` | `0-bpw` | `0` | `3.0625` | `10.831` | `100.0% (40/40)` | `100% / 100%` | `0.7600` | `-2.7963` | `14.85 / 13.31` | `14.84` |
| `slqw_a2_h8had163_s4_k3v2` | `scalar_rht` | `0-bpw` | `4` | `2.5887` | `12.005` | `100.0% (40/40)` | `100% / 100%` | `0.7367` | `-3.2116` | `14.85 / 13.32` | `9.40` |
| `slqw_a2_h8had163_s4_k3v3` | `scalar_rht` | `0-bpw` | `4` | `3.0878` | `10.768` | `100.0% (40/40)` | `100% / 100%` | `0.7267` | `-2.8844` | `14.85 / 13.32` | `14.85` |
| `slqw_b1_paley_s4_k3v2` | `scalar_rht` | `0-bpw` | `4` | `2.5887` | `11.821` | `100.0% (40/40)` | `100% / 100%` | `0.6767` | `-3.4329` | `14.84 / 13.33` | `9.39` |
| `slqw_c1_v120_s4_kv` | `vq_v120` | `0-bpw` | `4` | `5.7700` | `12.412` | `87.5% (35/40)` | `90% / 85%` | `0.7367` | `-3.1495` | `11.54 / 10.64` | `11.57` |
| `slqw_c2_v720_s4_64b` | `vq_v720` | `0-bpw` | `4` | `4.0234` | `10.715` | `100.0% (40/40)` | `100% / 100%` | `0.7433` | `-2.7275` | `16.21 / 14.34` | `16.27` |

## 2. `KG-2`: `0-bpw k_bias` Universality Across Geometries (`Paley Q_128` & `V120 600-Cell`)

| Model & Geometry | No-`k_bias` WT2 | With-`k_bias` WT2 | WT2 Reduction | No-`k_bias` PK | With-`k_bias` PK | PK Gain | Perm `p` | McNemar `p` | Pass |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| BF16 `LAMQ Paley` (`3bK/2bV s=4`) | `11588.137` | `11.110` | `99.90%` | `0.0%` | `100.0%` | `+100.0 pp` | `0.00010` | `9.09e-13` | `True` |
| BF16 `silistack#1 V120` (`5.77 bpw s=4`) | `53666.126` | `11.704` | `99.98%` | `0.0%` | `92.5%` | `+92.5 pp` | `0.00010` | `7.28e-12` | `True` |
| `SiliQwen 2.0` `LAMQ Paley` (`3bK/2bV s=4`) | `11896.152` | `11.821` | `99.90%` | `0.0%` | `100.0%` | `+100.0 pp` | `0.00010` | `9.09e-13` | `True` |
| `SiliQwen 2.0` `silistack#1 V120` (`5.77 bpw s=4`) | `56135.670` | `12.412` | `99.98%` | `0.0%` | `87.5%` | `+87.5 pp` | `0.00020` | `2.91e-11` | `True` |

## 3. `KG-3`: Honest Empirical Pareto Frontier (`V120/V720` vs `Paley` vs `H_8 kron Had.16.3`)

- **BF16 Pareto-Optimal Frontier (`bpw` vs `WT2 PPL` & `Passkey`):** `b1_paley_s0_k3v2, b1_paley_s4_k3v2, a1_h8had163_s0_k3v3, a2_h8had163_s4_k3v3, c2_v720_s4_64b` (best overall WT2: `c2_v720_s4_64b`; best `<=3.15 bpw`: `a2_h8had163_s4_k3v3`).
- **BF16 Strictly Dominated Arms:** `{"a1_h8had163_s0_k3v2": ["b1_paley_s0_k3v2"], "a2_h8had163_s4_k3v2": ["b1_paley_s0_k3v2", "b1_paley_s4_k3v2"], "b1_paley_s4_k3v3": ["a2_h8had163_s4_k3v3"], "c1_v120_s0_kv": ["a1_h8had163_s0_k3v2", "a1_h8had163_s0_k3v3", "a2_h8had163_s4_k3v2", "a2_h8had163_s4_k3v3", "b1_paley_s0_k3v2", "b1_paley_s4_k3v2", "b1_paley_s4_k3v3", "c2_v720_s0_64b", "c2_v720_s4_64b"], "c1_v120_s4_kv": ["a1_h8had163_s0_k3v2", "a1_h8had163_s0_k3v3", "a2_h8had163_s4_k3v2", "a2_h8had163_s4_k3v3", "b1_paley_s0_k3v2", "b1_paley_s4_k3v2", "b1_paley_s4_k3v3", "c2_v720_s0_64b", "c2_v720_s4_64b"], "c2_v720_s0_64b": ["a1_h8had163_s0_k3v3", "a2_h8had163_s4_k3v3", "b1_paley_s4_k3v3"]}`.
- **`SiliQwen 2.0` Pareto-Optimal Frontier:** `slqw_a1_h8had163_s0_k3v2, slqw_b1_paley_s4_k3v2, slqw_a1_h8had163_s0_k3v3, slqw_a2_h8had163_s4_k3v3, slqw_c2_v720_s4_64b` (best overall WT2: `slqw_c2_v720_s4_64b`; best `<=3.15 bpw`: `slqw_a2_h8had163_s4_k3v3`).
- **`SiliQwen 2.0` Strictly Dominated Arms:** `{"slqw_a2_h8had163_s4_k3v2": ["slqw_a1_h8had163_s0_k3v2", "slqw_b1_paley_s4_k3v2"], "slqw_c1_v120_s4_kv": ["slqw_a1_h8had163_s0_k3v2", "slqw_a1_h8had163_s0_k3v3", "slqw_a2_h8had163_s4_k3v2", "slqw_a2_h8had163_s4_k3v3", "slqw_b1_paley_s4_k3v2", "slqw_c2_v720_s4_64b"]}`.

## 4. Dual-Width Adversarial Walsh & Single-Channel Spike Stress (`9` Operators)

| Operator | `K W128` | `K BW16` | `K Real+W` | `K W-Comp` | `K Spike` | `V W128` | `V BW16` | `V Real+W` | `V W-Comp` | `V Spike` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `unrot_k3v2_ref` | `23.44` | `15.09` | `13.98` | `17.50` | `3.82` | `9.47` | `5.06` | `8.90` | `7.81` | `0.56` |
| `sylvester_h128_plain_ref` | `2.33` | `8.62` | `4.58` | `5.18` | `22.52` | `0.48` | `2.71` | `1.94` | `1.71` | `21.97` |
| `sylv_rht_h128_k3v2` | `15.65` | `14.17` | `15.27` | `15.03` | `22.40` | `9.79` | `11.65` | `9.43` | `10.29` | `22.05` |
| `h8_had163_bare_ref` | `5.91` | `10.49` | `8.37` | `8.26` | `21.60` | `2.55` | `4.16` | `4.84` | `3.85` | `21.98` |
| `a1_h8had163_s0_k3v2` | `15.26` | `14.14` | `15.04` | `14.81` | `22.63` | `9.72` | `11.52` | `9.46` | `10.23` | `22.00` |
| `paley_128_bare_ref` | `14.03` | `13.37` | `14.35` | `13.91` | `21.99` | `8.85` | `8.91` | `9.05` | `8.94` | `22.18` |
| `b1_paley_s0_k3v2` | `14.91` | `13.45` | `14.79` | `14.39` | `22.17` | `9.40` | `9.16` | `9.25` | `9.27` | `22.05` |
| `c1_v120_s0_kv` | `26.19` | `33.03` | `11.91` | `23.71` | `35.28` | `26.19` | `33.03` | `12.07` | `23.76` | `35.28` |
| `c2_v720_s0_64b` | `25.52` | `30.57` | `16.31` | `24.13` | `32.11` | `25.52` | `33.13` | `16.44` | `25.03` | `37.05` |

## 5. `R5_PRUNE_18DEG_VS_22DEG`: Live Certified Softmax Pruning Soundness Audit (`L0..L27`, `4 x 2048`)

| Model / Codebook / Bound | `Angle (deg)` | `4D Blk > Bound` | `Chord Viol (Exact Rad)` | `Cap Viol (Exact Rad)` | `Delta=6 Pruned` | `Delta=6 Retained eta` | `Delta=6 FN Keys` | `Delta=6 FN Dropped Mass (Mean/Max)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `BF16/v120/unsound_18deg` | `18.0000` | `22.505%` | `0` (`0.0000%`) | `469` (`0.0011%`) | `17.92%` | `82.08%` | `0` | `0.00e+00 / 0.00e+00` |
| `BF16/v120/exact_22p2388deg` | `22.2388` | `0.000%` | `0` (`0.0000%`) | `469` (`0.0011%`) | `8.39%` | `91.61%` | `0` | `0.00e+00 / 0.00e+00` |
| `BF16/v720/empirical_13p5231deg` | `13.5231` | `0.020%` | `0` (`0.0000%`) | `469` (`0.0011%`) | `35.45%` | `64.55%` | `0` | `0.00e+00 / 0.00e+00` |
| `BF16/v720/exact_13p8923deg` | `13.8923` | `0.000%` | `0` (`0.0000%`) | `469` (`0.0011%`) | `33.84%` | `66.16%` | `0` | `0.00e+00 / 0.00e+00` |
| `SiliQwen2/v120/unsound_18deg` | `18.0000` | `22.504%` | `0` (`0.0000%`) | `447` (`0.0010%`) | `17.81%` | `82.19%` | `0` | `0.00e+00 / 0.00e+00` |
| `SiliQwen2/v120/exact_22p2388deg` | `22.2388` | `0.000%` | `0` (`0.0000%`) | `447` (`0.0010%`) | `8.35%` | `91.65%` | `0` | `0.00e+00 / 0.00e+00` |
| `SiliQwen2/v720/empirical_13p5231deg` | `13.5231` | `0.021%` | `0` (`0.0000%`) | `447` (`0.0010%`) | `35.31%` | `64.69%` | `0` | `0.00e+00 / 0.00e+00` |
| `SiliQwen2/v720/exact_13p8923deg` | `13.8923` | `0.000%` | `0` (`0.0000%`) | `447` (`0.0010%`) | `33.70%` | `66.30%` | `0` | `0.00e+00 / 0.00e+00` |
- **Pruning Cap ULP & SLQW `k_bias` Disclosure:** Identical `Cap Viol` counts across bounds (`BF16`: `469` / `0.0011%`; `SiliQwen2`: `447` / `0.0010%`) reflect FP32 fused-`bmm` vs split-sum summation drift above `tol=1e-04` (`Chord Viol = 0`); `SiliQwen 2.0` `k_bias` is cast to `bfloat16` for BF16 weight parity (`~1 BF16 ULP` prior to FP32 RoPE separation).

## 6. Kill-Gate Audit (`KG-1..KG-4`), Hardware VRAM, & Live NVML Telemetry

- **`KG-1` (`False`):** BF16 `A2` `3bK/2bV` `WT2=11.211` (target `<= 11.45`, vs `A1` `11.216`, perm `p=0.45675`, PK `100.0%`); `3bK/3bV` `WT2=10.250` (target `<= 10.70`, vs `A1` `10.284`, perm `p=0.07799`, PK `100.0%`); `SiliQwen 2.0` `A2` `3bK/2bV` `WT2=12.005` vs `A1` `11.984` (ARC delta `+1.67 pp`), `3bK/3bV` `WT2=10.768` vs `A1` `10.831` (ARC delta `-3.33 pp`).
- **`KG-2` (`True`):** `0-bpw k_bias` universality across `Paley` & `V120` on both models + `R5_WRONG_KBIAS` failed closed (`BF16 WT2=480489.1` / PK `0.0%`; `SiliQwen2 WT2=534330.3` / PK `0.0%`).
- **`KG-3` (`True`):** Walsh gains vs plain `H_128`: `A1 H_8_Had16_3 RHT` `K=+9.64 dB` / `V=+8.52 dB`; `B1 Paley RHT` `K=+9.21 dB` / `V=+7.56 dB`; bare `Paley` `K=+8.74 dB` / `V=+7.23 dB`.
- **`KG-4` (`False`):** Overall peak VRAM **`4.515 GiB`** (`Phase 1 BF16: 4.515 GiB`, `Phase 2 SiliQwen: 4.492 GiB`, `backprop_bytes=0 B`, `alloc_after_p1=0 B`, `alloc_after=0 B`), R5/closure probes blocked **`43`** (`>= 20`).
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `telemetry_complete=False`):** **`77.96 W`**, **`0.01816 J/tok`**, **`55.08 tok/J`**, **`17.702860 Wh`**, `peak=82.0 C` (`80600` samples @ `98.6 Hz`, `3510060` tokens) -- Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
