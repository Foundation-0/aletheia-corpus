# Track S223 Stage-1 Report (`EXP-Q105f` / `S222` `SOP-22` Full-128D Unlock): `H_8_Had16_3 = (H_8 ⊗ I_16) · diag(s) · (I_8 ⊗ Had.16.3)` Full-128D Orthogonal RHT (`3bK/2bV` `2.5625 bpw` & `3bK/3bV` `3.0625 bpw`)

- **Models:** `Qwen/Qwen2.5-1.5B-Instruct` (BF16) & `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `4.7304 bpw`, SHA-256 `b3746ebdf3a2bc68...`)
- **PREREGISTRATION.md SHA-256:** `b05956c50fd4b6f57140232255bafc000c702b2efe1ec60e6b7756bb3e5a05ef` | **Paired Outcomes SHA-256:** `7656df0b9c22382163f7b6fe0fffb38942ced2b26de65bfadee64ac3eb8d3435`
- **Decision:** `PARTIAL_UNLOCK` (`overall_pass=False`)
- **Kill Gates:** `KG-1=False`, `KG-2=False`, `KG-3=True`, `KG-4=True`
- **Exact Bitwidth Accounting (`sink=0`, ZERO residual):** Primary `3bK/2bV`: **`2.5625 bpw` (`41/16`, `6.2439x`)** | Ceiling `3bK/3bV`: **`3.0625 bpw` (`49/16`, `5.2245x`)** at `L=2048` & `L=2059` | Flat spike crest: `H_8_Had16_3 = 1.0` vs S222 `Had.16.3*D*H_16 = 3.0`.

## 1. Held-Out Benchmark Summary (`WT2 L=2048`, `Passkey N=40`, Exact-Len `ARC N=300`, `L0..L27 SQNR`)

| Arm | `K/V Bits` | `Live bpw` | `WT2 PPL` | `Passkey (N=40)` | `L1024 / L2048` | `ARC acc_norm` | `ARC L_ans` | `K_sig / L0 (dB)` | `V (dB)` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `bf16_kv` | `16b/16b` | `16.0000` | `10.303` | `100.0% (40/40)` | `100% / 100%` | `0.4300` | `-3.0859` | `--` | `--` |
| `s222_blk16_had163_k3v2` | `3b/2b` | `2.5625` | `12.251` | `100.0% (40/40)` | `100% / 100%` | `0.3900` | `-3.4686` | `14.83 / 13.35` | `9.36` |
| `sylv_rht_h128_k3v2` | `3b/2b` | `2.5625` | `11.819` | `100.0% (40/40)` | `100% / 100%` | `0.4467` | `-3.2073` | `14.84 / 13.35` | `9.40` |
| `**primary_full128_h8had163_k3v2**` | `3b/2b` | `2.5625` | `11.862` | `100.0% (40/40)` | `100% / 100%` | `0.4267` | `-3.1445` | `14.85 / 13.35` | `9.40` |
| `**ceiling_full128_h8had163_k3v3**` | `3b/3b` | `3.0625` | `10.914` | `100.0% (40/40)` | `100% / 100%` | `0.4500` | `-3.1005` | `14.85 / 13.35` | `14.85` |
| `r5_wrong_inv_decoy_k3v2` | `3b/2b` | `2.5625` | `2302479.096` | `0.0% (0/40)` | `0% / 0%` | `0.2633` | `-14.8273` | `-25.72 / -41.93` | `-2.80` |
| `slqw_bf16_kv` | `16b/16b` | `16.0000` | `10.707` | `100.0% (40/40)` | `100% / 100%` | `0.4367` | `-3.1303` | `--` | `--` |
| `**slqw_primary_full128_h8had163_k3v2**` | `3b/2b` | `2.5625` | `12.614` | `100.0% (40/40)` | `100% / 100%` | `0.4100` | `-3.3362` | `14.85 / 13.33` | `9.40` |
| `**slqw_ceiling_full128_h8had163_k3v3**` | `3b/3b` | `3.0625` | `11.507` | `100.0% (40/40)` | `100% / 100%` | `0.4133` | `-3.1497` | `14.85 / 13.33` | `14.84` |
| `slqw_r5_wrong_inv_decoy_k3v2` | `3b/2b` | `2.5625` | `2404844.429` | `0.0% (0/40)` | `0% / 0%` | `0.2800` | `-14.6806` | `-25.71 / -41.97` | `-2.79` |

## 2. Per-Layer `L0..L27` Key & Value SQNR Spotlight (`WT2_eval`)

| Arm | `L0 K_sig` | `L1 K_sig` | `L7 K_sig` | `L15 K_sig` | `L27 K_sig` | `K_sig Min / Mean / Max` | `V Min / Mean / Max` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `s222_blk16_had163_k3v2` | `13.35` | `14.74` | `14.69` | `14.78` | `14.93` | `13.35 / 14.82 / 15.00` | `9.12 / 9.36 / 9.46` |
| `sylv_rht_h128_k3v2` | `13.35` | `14.72` | `14.88` | `14.87` | `14.83` | `13.35 / 14.82 / 15.03` | `9.36 / 9.42 / 9.76` |
| `primary_full128_h8had163_k3v2` | `13.35` | `14.69` | `14.90` | `14.84` | `14.79` | `13.35 / 14.83 / 15.06` | `9.37 / 9.42 / 9.69` |
| `ceiling_full128_h8had163_k3v3` | `13.35` | `14.69` | `14.90` | `14.84` | `14.79` | `13.35 / 14.83 / 15.06` | `14.81 / 14.87 / 15.10` |
| `r5_wrong_inv_decoy_k3v2` | `-41.93` | `-25.34` | `-14.20` | `-18.95` | `-5.87` | `-41.93 / -8.86 / -4.90` | `-2.99 / -2.79 / -2.61` |
| `slqw_primary_full128_h8had163_k3v2` | `13.33` | `14.69` | `14.90` | `14.84` | `14.78` | `13.33 / 14.83 / 15.05` | `9.37 / 9.42 / 9.73` |
| `slqw_ceiling_full128_h8had163_k3v3` | `13.33` | `14.69` | `14.90` | `14.84` | `14.78` | `13.33 / 14.83 / 15.05` | `14.81 / 14.87 / 15.10` |
| `slqw_r5_wrong_inv_decoy_k3v2` | `-41.97` | `-25.34` | `-14.18` | `-18.96` | `-5.90` | `-41.97 / -8.86 / -4.90` | `-3.01 / -2.79 / -2.62` |

## 3. Dual-Width Adversarial Walsh & Single-Channel Spike Stress (`3-bit K` & `2-bit V`)

| Operator (`3-bit K` / `2-bit V`) | `3b W128` | `3b BW16` | `3b Real+W` | `3b W-Comp` | `3b Spike` | `2b W128` | `2b BW16` | `2b Real+W` | `2b W-Comp` | `2b Spike` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `unrot_k3v2_ref` | `22.80` | `15.38` | `13.92` | `17.37` | `3.96` | `9.19` | `5.01` | `9.29` | `7.83` | `0.55` |
| `sylvester_h128_plain_ref` | `2.32` | `8.61` | `4.58` | `5.17` | `22.33` | `0.48` | `2.70` | `1.93` | `1.70` | `21.85` |
| `h8_had163_bare_ref` | `5.91` | `10.49` | `8.49` | `8.30` | `21.86` | `2.54` | `4.16` | `4.84` | `3.85` | `21.91` |
| `s222_blk16_had163_k3v2` | `18.70` | `22.45` | `15.36` | `18.84` | `14.20` | `13.06` | `21.34` | `10.17` | `14.86` | `11.54` |
| `sylv_rht_h128_k3v2` | `15.66` | `14.16` | `15.23` | `15.01` | `22.24` | `9.79` | `11.65` | `9.45` | `10.30` | `21.94` |
| `primary_full128_h8had163_k3v2` | `15.27` | `14.16` | `15.01` | `14.81` | `22.17` | `9.72` | `11.53` | `9.44` | `10.23` | `21.94` |

## 4. Kill-Gate Verification (`KG-1..KG-4`)

- **`KG-1` (`False`, Primary Full-128D `H_8_Had16_3` `3bK/2bV` `2.5625 bpw` on BF16):**
  - `primary_full128_h8had163_k3v2`: `WT2 PPL=11.862` (target `<= 11.85`, vs S222 Block-16 `12.251`, delta `-0.389`, perm `p=0.00010`), Passkey **`100.0%`**, ARC **`42.67%`** (vs S222 `39.00%`, delta `+3.67 pp`).
  - R5 decoy control: WT2 `p=0.00010`, Passkey McNemar `p=9.09e-13`.
- **`KG-2` (`False`, Near-Lossless `3bK/3bV` `3.0625 bpw` Ceiling & `SiliQwen 2.0` Full Stack `< 4.0 GiB` VRAM):**
  - BF16 `ceiling_full128_h8had163_k3v3` (`3.0625 bpw`, `5.22x`): `WT2 PPL=10.914` (target `<= 10.75`, perm vs 3b/2b `p=0.00010`), Passkey **`100.0%`**, ARC **`45.00%`**.
  - `SiliQwen 2.0` (Phase-2 peak VRAM **`3.567 GiB`** `< 4.0 GiB`): BF16-KV `WT2=10.707` / PK `100.0%`; Primary `3bK/2bV` `WT2=12.614` / PK **`100.0%`** / ARC **`41.00%`**; Ceiling `3bK/3bV` `WT2=11.507` (target `<= 11.20`) / PK **`100.0%`** / ARC **`41.33%`**; R5 decoy `WT2=2404844.4` / PK `0.0%` (WT2 `p=0.00010`, PK `p=9.09e-13`).
- **`KG-3` (`True`, Walsh `>= +5 dB` vs `H_128`, Spike Fix vs S222 & Real Parity vs `Sylvester H_128 RHT`):**
  - Walsh composite vs plain `H_128`: `3b K` **`+9.64 dB`** (bare `+3.13 dB`), `2b V` **`+8.52 dB`** (bare `+2.14 dB`).
  - Single-channel spike fix vs S222 (`crest 1.0 vs 3.0`): `3b K` **`+7.97 dB`**, `2b V` **`+10.40 dB`**; real parity vs `Sylvester H_128 RHT`: `WT2` delta `+0.043`, Passkey delta `+0.0 pp`.
- **`KG-4` (`True`, VRAM / Live NVML / Clean Teardown / Hygiene):**
  - Overall peak VRAM: **`3.581 GiB`** (`Phase 1 BF16: 3.581 GiB`, `Phase 2 SiliQwen: 3.567 GiB`, `backprop_bytes=0 B`, `alloc_after_p1=0 B`, `alloc_after=0 B`).
  - Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`): **`68.06 W`**, **`0.02119 J/tok`**, **`47.20 tok/J`**, **`8.573067 Wh`**, `peak=76.0 C` (`44896` samples @ `99.0 Hz`, `1456658` tokens) -- Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## 5. Passkey Depth Breakdown (`10% / 30% / 50% / 70% / 90%`) & Verification Scope

| Arm | `10%` | `30%` | `50%` | `70%` | `90%` |
|---|---:|---:|---:|---:|---:|
| `bf16_kv` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `s222_blk16_had163_k3v2` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `sylv_rht_h128_k3v2` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `primary_full128_h8had163_k3v2` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `ceiling_full128_h8had163_k3v3` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `r5_wrong_inv_decoy_k3v2` | `0%` | `0%` | `0%` | `0%` | `0%` |
| `slqw_bf16_kv` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `slqw_primary_full128_h8had163_k3v2` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `slqw_ceiling_full128_h8had163_k3v3` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `slqw_r5_wrong_inv_decoy_k3v2` | `0%` | `0%` | `0%` | `0%` | `0%` |

- **Verification Scope:** --check verifies PREREGISTRATION.md SHA-256, schema/anchors/ARM_CONFIG_TABLE, pure-Q Linear-RoPE, 128D H_8_Had16_3 bare & RHT exact integer orthogonality + flat +-1/sqrt(128) entries (spike crest=1.0), S222 128D orthogonality + non-flat spike crest, 3b/2b (41/16) & 3b/3b (49/16) bit-packing byte accounting at L=2048 & L=2059, all-arm quant_calls & raw vectors, L0..L27 SQNR + dual-width Walsh/spike stress, NVML formulas, exact McNemar + 10,000-perm KG-1..KG-4, STAGE1_REPORT.md exact byte parity, and compound-AST + recursive/ELF hygiene in pure stdlib; live GPU benchmark outcomes, SQNR, VRAM, teardown, and NVML telemetry are immutable live-GPU measurements.
