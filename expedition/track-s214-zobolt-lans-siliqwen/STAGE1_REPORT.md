# Track S214 Stage-1 Report (`EXP-Q106c` + `PI #1` + `S210` Readout-Tail Cure)

- **Model:** `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `rot_mode=1`, `4.7304 bpw`, SHA-256 `b3746ebdf3a2bc68...`) | BF16 Ref Anchor (`S210`): `7472b74e571a3819...`
- **PREREGISTRATION.md SHA-256:** `eebac28f12257623aa212ee210c23f5d371a1fe1e5a0a25b9aec5fb74e3d5014` | **Paired Outcomes SHA-256:** `740970028ea8ca7b9202cdaf3ffbf7b265fff2481d0bce81054e9aa5985eee1e`
- **Decision:** `PARTIAL_UNLOCK` (`overall_pass=False`)
- **Kill Gates:** `KG-1=False`, `KG-2=False`, `KG-3=True`, `KG-4=True`
- **Readout-Tail Adapter Budget:** `L16..L26` (`11` layers x `4` projections `q,v,o,down`, `LoRA-XS r=6`, `d=1,584` params, `+0.000016 bpw`), `backprop_bytes=0 B`.

## 1. Held-Out Eval Summary (`N_eval=1164`: ARC-Easy `800` + ARC-Challenge `300` + S200 `64` + WT2 `32x128`)

| Arm | `acc_norm` | `acc_01` | `L_ans` | `L_margin` | `WT2 PPL` | `Pooled SNR` | `||theta||_2` | `Best Step` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `bf16_k1 (S210 ref)` | `0.6357` | `0.6521` | `-2.8123` | `-1.1956` | `23.657` | `—` | `—` | `—` |
| `bf16_k2 (S210 ref)` | `0.6564` | `0.6546` | `-2.7649` | `-1.1724` | `24.014` | `—` | `—` | `—` |
| `slqw_base_k1` | `0.6409` | `0.6392` | `-2.8263` | `-1.1981` | `25.177` | `—` | `—` | `—` |
| `slqw_base_k2` | `0.6435` | `0.6503` | `-2.8391` | `-1.1757` | `25.680` | `—` | `—` | `—` |
| `zo_1bit_rlvr` | `0.6418` | `0.6538` | `-2.8387` | `-1.1754` | `25.686` | `0.000` | `0.020` | `28` |
| `zo_lans_mezo` | `0.6426` | `0.6529` | `-2.8256` | `-1.1753` | `25.704` | `0.488` | `0.781` | `21` |
| `zo_bolt_fixed_quzo` | `0.6443` | `0.6529` | `-2.8305` | `-1.1757` | `25.710` | `1.218` | `1.166` | `28` |
| `r5_buggy_quzo` | `0.6426` | `0.6564` | `-2.8362` | `-1.1756` | `25.688` | `1.451` | `0.409` | `21` |
| `r5_shuffled_lans` | `0.6409` | `0.6546` | `-2.8354` | `-1.1757` | `25.683` | `1.645` | `0.448` | `14` |

## 2. Kill-Gate Statistical Verification (`10,000` Paired Sign-Flip Permutations)

- **`KG-1` (`False`, PI #1 Smooth `L_ans` vs 1-Bit `acc_01` & Shuffled Null):**
  - `ZO-BOLT vs ZO-1Bit-RLVR`: `d_L_ans=+0.0081` (`p=0.00010`), `d_acc_norm=+0.26 pp` (`p=0.25817`).
  - `ZO-BOLT vs Shuffled-Lans`: `d_L_ans=+0.0049` (`p=0.00010`), `d_acc_norm=+0.34 pp` (`p=0.16888`).
  - `ZO-Lans-MeZO vs ZO-1Bit-RLVR`: `d_L_ans=+0.0131` (`p=0.00010`), `d_acc_norm=+0.09 pp` (`p=0.50335`).
  - `Pooled Split-Half Gradient SNR`: `ZO-BOLT=1.218`, `ZO-MeZO=0.488`, `ZO-1Bit=0.000` (`ratio=1218250007.72x`).
- **`KG-2` (`False`, `SiliQwen 2.0` `L16..L26` Readout-Tail Loop Recovery):**
  - `Base K=2 vs Base K=1`: `+0.26 pp` (`p=0.41976`).
  - `ZO-BOLT K=2 vs Base K=1`: `+0.34 pp` (`p=0.37406`, BF16 gap recovery `0.167x`).
  - `ZO-BOLT K=2 vs Base K=2`: `+0.09 pp` (`p=0.50185`), `d_L_ans=+0.0085` (`p=0.00010`), `d_L_margin=+0.0000` (`p=0.43766`), `WT2 dPPL=+0.030`.
- **`KG-3` (`True`, Fixed `Q-RGE2` vs Upstream Same-Seed `Q-RGE1` Bug):**
  - Step-0 Paired 4-Bit Probe (`K=18`): `Q-RGE2 mean(u1.u2/d)=0.9895` (`|bias|=0.0105`) vs `Q-RGE1 mean(u1.u1/d)=1.0495` (`|bias|=0.0495`).
  - Live Post-Training: `cal_step_var Fixed=0.141257` vs `Buggy=0.141168`; held-out `d_L_ans=+0.0056` (`p=0.00010`), `d_acc_norm=+0.17 pp` (`p=0.36426`).
  - `ZO-BOLT Thm 1` Matched vs Mismatched Batch FD Variance: `matched=0.043352` vs `mismatched=59.141156` (`1364.21x` noise cut); Step-0 `SNR(L_ans)=0.188` vs `SNR(1-bit)=0.000` (`1-bit zero_frac=0.722`).

## 3. Suite Breakdown (`ARC-Easy`, `ARC-Challenge`, `S200 MCQ`)

| Arm | `ARC-Easy acc_norm` | `ARC-Chal acc_norm` | `S200 acc_norm` | `ARC-Easy L_ans` | `ARC-Chal L_ans` |
|---|---:|---:|---:|---:|---:|
| `slqw_base_k1` | `0.7475` | `0.4300` | `0.2969` | `-2.7685` | `-3.1314` |
| `slqw_base_k2` | `0.7500` | `0.4300` | `0.3125` | `-2.7767` | `-3.1483` |
| `zo_1bit_rlvr` | `0.7500` | `0.4233` | `0.3125` | `-2.7760` | `-3.1501` |
| `zo_lans_mezo` | `0.7512` | `0.4267` | `0.2969` | `-2.7610` | `-3.1416` |
| `zo_bolt_fixed_quzo` | `0.7538` | `0.4233` | `0.3125` | `-2.7683` | `-3.1426` |
| `r5_buggy_quzo` | `0.7500` | `0.4233` | `0.3281` | `-2.7735` | `-3.1479` |
| `r5_shuffled_lans` | `0.7488` | `0.4267` | `0.2969` | `-2.7724` | `-3.1477` |

## 4. Hardware Resources, Live NVML Telemetry (`KG-4`), & Scope

- **Resources:** `peak_vram_gib=4.573`, `backprop_bytes=0 B`, `cuda_alloc_after_bytes=0 B`, `total_tokens=4802500`.
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `79.37 W`, `0.00933 J/tok`, `107.19 tok/J`, `12.445850 Wh`, `peak=78.0 C` (`55764` samples @ `98.8 Hz`) — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, `paired_outcomes.json` SHA-256, 10,000-perm `KG-1..KG-4` re-derivation, `STAGE1_REPORT.md` exact parity, and AST/text hygiene offline in pure stdlib; GPU forward scores, zero-backprop trajectories, VRAM, and NVML are immutable live-GPU measurements.
