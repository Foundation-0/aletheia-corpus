# Track S219 Stage-1 Report (`EXP-Q105b` + `S216` `U-1`: `2.0625 bpw` `Sloane Had.16.3 * D * H_16` KV-Cache on `Qwen2.5-1.5B` & `SiliQwen 2.0`)

- **Models:** `Qwen/Qwen2.5-1.5B-Instruct` (BF16) & `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `4.7304 bpw`, SHA-256 `b3746ebdf3a2bc68...`)
- **PREREGISTRATION.md SHA-256:** `f16fbeea47bc864d6bf54f198a8da17eb0278911328992f96aa214e50b21cd42` | **Paired Outcomes SHA-256:** `d303d15d9c126361c57157737e2576b58c03394f732f609b66b21892b4cbee0c`
- **Decision:** `FALSIFIED` (`overall_pass=False`)
- **Kill Gates:** `KG-1=False`, `KG-2=True`, `KG-3=False`, `KG-4=True`
- **Exact Bitwidth Accounting:** `g=128`, `2-bit` Lloyd-Max codes (`32 B`) + `1` `float8_e5m2` scale (`1 B`) = **`33 B`** per `128`-dim KV head vector vs `256 B` BF16 -> **`2.0625 bpw`** (**`7.7576x`** verified live bit-packed KV compression across 100% of tokens including BOS).

## 1. Held-Out Benchmark Summary (`WT2 L=2048`, `Passkey N=40`, `ARC-Challenge N=300`, `28-Layer Real KV SQNR`)

| Arm | `bpw` | `WT2 PPL (L=2048)` | `Passkey (N=40)` | `L=1024 / L=2048` | `ARC acc_norm` | `ARC L_ans` | `Real K SQNR (dB)` | `Real V SQNR (dB)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `bf16_kv` | `16.0000` | `10.303` | `100.0% (40/40)` | `100% / 100%` | `0.4300` | `-3.0845` | `--` | `--` |
| `unrot_2bit_kv` | `2.0625` | `143991.604` | `0.0% (0/40)` | `0% / 0%` | `0.2467` | `-12.5454` | `5.10` | `8.33` |
| `sylvester_h128_2bit_kv` | `2.0625` | `38221.126` | `0.0% (0/40)` | `0% / 0%` | `0.2567` | `-9.4987` | `10.17` | `9.34` |
| `sylvester_rht_2bit_kv` | `2.0625` | `31569.915` | `0.0% (0/40)` | `0% / 0%` | `0.2500` | `-10.3780` | `9.15` | `9.35` |
| `**had163_rht_2bit_kv**` | `2.0625` | `23352.203` | `0.0% (0/40)` | `0% / 0%` | `0.2533` | `-10.0196` | `8.85` | `9.32` |
| `r5_decoy_2bit_kv` | `2.0625` | `3223435.795` | `0.0% (0/40)` | `0% / 0%` | `0.2933` | `-14.9704` | `-2.91` | `-2.79` |
| `slqw_bf16_kv` | `16.0000` | `10.707` | `100.0% (40/40)` | `100% / 100%` | `0.4333` | `-3.1344` | `--` | `--` |
| `slqw_unrot_2bit_kv` | `2.0625` | `97388.994` | `0.0% (0/40)` | `0% / 0%` | `0.2867` | `-12.6586` | `5.10` | `8.35` |
| `**slqw_had163_2bit_kv**` | `2.0625` | `33212.420` | `0.0% (0/40)` | `0% / 0%` | `0.2400` | `-10.8918` | `8.85` | `9.32` |

## 2. Adversarial Walsh-Coherent KV Stress Probe (BF16 `Qwen2.5-1.5B` Operators, `2.0625 bpw`)

| Arm | `Global Walsh-128 (dB)` | `Block-16 Walsh (dB)` | `Real-K + Walsh (dB)` | `Composite Mean (dB)` |
|---|---:|---:|---:|---:|
| `unrot_2bit_kv` | `24.92` (crest `1.14`) | `6.96` (crest `2.92`) | `9.80` (crest `2.71`) | `13.89` |
| `sylvester_h128_2bit_kv` | `0.48` (crest `11.30`) | `2.71` (crest `4.07`) | `1.70` (crest `10.12`) | `1.63` |
| `sylvester_rht_2bit_kv` | `10.05` (crest `2.35`) | `9.88` (crest `2.16`) | `9.68` (crest `2.69`) | `9.87` |
| `had163_rht_2bit_kv` | `14.72` (crest `1.92`) | `21.03` (crest `1.14`) | `9.97` (crest `2.71`) | `15.24` |

## 3. Kill-Gate Verification (`KG-1..KG-4`)

- **`KG-1` (`False`, 2-Bit RHT Rescues KV Collapse & Beats R5 Decoy):**
  - `WT2 (L=2048)` PPL degradation: `unrot_2bit_kv` `+143981.301` -> `had163_rht_2bit_kv` `+23341.901` (**`83.79%`** degradation cut, threshold `>= 50.0%`).
  - Passkey Retrieval (`N=40`): `had163_rht` `0.0%` vs `unrot_2bit` `0.0%` (**`+0.0 pp`**, McNemar `b=0/c=0`, `p=1.000000`; 10,000-perm `p=1.00000`).
  - R5 Broken/Wrong-Inverse Decoy: `WT2 PPL=3223435.80`, `Passkey=0.0%`, `had163 - R5 = +0.0 pp` (McNemar `p=1.00e+00`).
- **`KG-2` (`True`, Sloane `Had.16.3 * D * H_16` vs Sylvester `H_128` Honest Comparison):**
  - Real `Qwen2.5-1.5B` vs `sylvester_h128_2bit_kv`: `dWT2_PPL=-14868.922` (threshold `<= +0.150`), `dPasskey=+0.0 pp` (threshold `>= 0.0 pp`), real KV SQNR delta `K=-1.32 dB`, `V=-0.03 dB`.
  - Real `Qwen2.5-1.5B` vs steelman `sylvester_rht_2bit_kv` (`H_128 * D`): `dWT2_PPL=-8217.711`, `dPasskey=+0.0 pp`, real KV SQNR delta `K=-0.30 dB`, `V=-0.03 dB`.
  - Adversarial Walsh-Coherent KV Stress composite SQNR: `had163_rht` `15.24 dB` vs `sylvester_h128` `1.63 dB` (**`+13.60 dB`**, threshold `>= +5.00 dB`) and vs `sylvester_rht` `9.87 dB` (**`+5.37 dB`**); S216 unsigned 2-stage `e_k` crest `4.00` vs `had163_rht` `2.05`.
- **`KG-3` (`False`, `SiliQwen 2.0` Full `4.7304 bpw` Weight + `2.0625 bpw` KV Composition):**
  - `slqw_had163_2bit_kv` Passkey `0.0%` vs `slqw_bf16_kv` `100.0%` (retention **`0.0%`**, threshold `>= 80.0%`; `slqw_unrot_2bit_kv` `0.0%`, McNemar `p=1.000000`).
  - `WT2 (L=2048)` PPL overhead: `+33201.713` (threshold `<= +1.500`), Phase-2 `SiliQwen 2.0` peak VRAM: **`3.558 GiB`** (threshold `< 5.500 GiB`).
- **`KG-4` (`True`, VRAM / Live NVML / Clean Teardown / Hygiene):**
  - Overall peak VRAM: **`3.579 GiB`** (`Phase 1 BF16: 3.579 GiB`, `Phase 2 SiliQwen: 3.558 GiB`, `backprop_bytes=0 B`, `cuda_alloc_after_phase1=0 B`, `cuda_alloc_after=0 B`).
  - Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`): **`75.49 W`**, **`0.01616 J/tok`**, **`61.88 tok/J`**, **`5.900159 Wh`**, `peak=77.0 C` (`27798` samples @ `98.8 Hz`, `1314269` tokens) -- Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## 4. Passkey Depth Breakdown (`10% / 30% / 50% / 70% / 90%`) & Verification Scope

| Arm | `10%` | `30%` | `50%` | `70%` | `90%` |
|---|---:|---:|---:|---:|---:|
| `bf16_kv` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `unrot_2bit_kv` | `0%` | `0%` | `0%` | `0%` | `0%` |
| `sylvester_h128_2bit_kv` | `0%` | `0%` | `0%` | `0%` | `0%` |
| `sylvester_rht_2bit_kv` | `0%` | `0%` | `0%` | `0%` | `0%` |
| `had163_rht_2bit_kv` | `0%` | `0%` | `0%` | `0%` | `0%` |
| `r5_decoy_2bit_kv` | `0%` | `0%` | `0%` | `0%` | `0%` |
| `slqw_bf16_kv` | `100%` | `100%` | `100%` | `100%` | `100%` |
| `slqw_unrot_2bit_kv` | `0%` | `0%` | `0%` | `0%` | `0%` |
| `slqw_had163_2bit_kv` | `0%` | `0%` | `0%` | `0%` | `0%` |

- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, exact `Had.16.3` / `128D` integer orthogonality, exact `2.0625 bpw` bit-packing arithmetic, `paired_outcomes.json` SHA-256, exact McNemar + `10,000`-perm `KG-1..KG-4` re-derivation, `STAGE1_REPORT.md` exact byte parity, and AST/text hygiene offline in pure stdlib; live GPU scores, KV SQNR, VRAM, teardown, and NVML telemetry are immutable live-GPU measurements.
