# Track S215 Stage-1 Report (`EXP-Q107a`: `U-1` `S210 LoopQuant` + `S214 ZO-BOLT` Contrastive `L_margin`)

- **Model:** `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `rot_mode=1`, `4.7304 bpw`, SHA-256 `b3746ebdf3a2bc68...`) | BF16 Ref Anchor (`S210`): `7472b74e571a3819...`
- **PREREGISTRATION.md SHA-256:** `07cc65d0359ca3f72cc5351322af60ac4762b4e622232d4c53a767401a2b4046` | **Paired Outcomes SHA-256:** `2817b7d2bf8586082dd5b697898c15adb8be4d4984c54fe18cd4cbb5917b4a63`
- **Decision:** `FALSIFIED` (`overall_pass=False`) | **`cal`-Selected Primary `L_margin` Arm:** `u1_loopquant_zobolt_lmargin`
- **Kill Gates:** `KG-1=False`, `KG-2=False`, `KG-3=False`, `KG-4=True`
- **Budget:** `LoopQuant L12..L15` (`+0.00508 bpw`, MSE cut `49.8-78.8%`, cal `H15` drift cut `+25.77%`) + Readout `L16..L26 (o, down, r=6) + lm_head (r=8)` (`d=856`, `+0.000009 bpw`, `backprop_bytes=0 B`).

## 1. Held-Out Eval Summary (`N_eval=1164`: ARC-Easy `800` + ARC-Challenge `300` + S200 `64` + WT2 `32x128`)

| Arm | `acc_norm` | `acc_01` | `L_margin` | `L_choice` | `L_ans` | `WT2 PPL` | `Pooled SNR` | `||theta||_2` | `Best Step` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `bf16_k1 (S210 ref)` | `0.6357` | `—` | `—` | `—` | `-2.8123` | `23.657` | `—` | `—` | `—` |
| `bf16_k2 (S210 ref)` | `0.6564` | `—` | `—` | `—` | `-2.7649` | `24.014` | `—` | `—` | `—` |
| `slqw_base_k1` | `0.6409` | `0.6392` | `-0.8105` | `-1.1981` | `-2.8263` | `25.177` | `—` | `—` | `—` |
| `slqw_base_k2` | `0.6435` | `0.6503` | `-0.7732` | `-1.1757` | `-2.8391` | `25.680` | `—` | `—` | `—` |
| `slqw_loopquant_k2` | `0.6478` | `0.6529` | `-0.7726` | `-1.1751` | `-2.8896` | `25.810` | `—` | `—` | `—` |
| `zo_1bit_acc01` | `0.6435` | `0.6503` | `-0.7732` | `-1.1757` | `-2.8391` | `25.680` | `0.082` | `0.000` | `0` |
| `zo_bolt_lans` | `0.6615` | `0.6572` | `-0.7713` | `-1.1729` | `-2.4799` | `25.921` | `1.836` | `6.000` | `21` |
| `zo_bolt_lmargin_base` | `0.6460` | `0.6555` | `-0.7707` | `-1.1741` | `-2.8270` | `25.583` | `0.636` | `1.017` | `21` |
| `**u1_loopquant_zobolt_lmargin**` | `0.6452` | `0.6538` | `-0.7722` | `-1.1750` | `-2.8902` | `25.770` | `0.614` | `0.245` | `14` |
| `r5_shuffled_margin` | `0.6486` | `0.6529` | `-0.7800` | `-1.1788` | `-2.8153` | `25.639` | `2.475` | `4.063` | `28` |

## 2. Kill-Gate Statistical Verification (`10,000` Paired Sign-Flip Permutations)

- **`KG-1` (`False`, Smooth Contrastive `L_margin` Unlock on `u1_loopquant_zobolt_lmargin`):**
  - `L_margin` vs `Base K=2`: `+0.0009` (`p=0.25057`); vs `ZO-BOLT (L_ans)`: `-0.0009` (`p=0.65603`); vs `ZO-1Bit`: `+0.0009` (`p=0.25627`); vs `R5-Shuffled`: `+0.0078` (`p=0.00010`).
  - `acc_norm` vs `ZO-BOLT (L_ans)`: `-1.63 pp` (`p=0.99630`); vs `R5-Shuffled`: `-0.34 pp` (`p=0.87921`); SNR vs `ZO-1Bit`: `7.52x`.
- **`KG-2` (`False`, `SiliQwen 2.0` `K=2` Loop Recovery Without WT2 Regression):**
  - `Base K=2 - Base K=1`: `+0.26 pp` (`p=0.42226`).
  - `u1_loopquant_zobolt_lmargin - Base K=1`: `+0.43 pp` (`p=0.34467`, BF16 gap recovery `0.208x`); `WT2 dPPL vs Base K=2`: `+0.091`.
- **`KG-3` (`False`, `U-1` Compositional Synergy: Arm 5 `LoopQuant + L_margin` vs Arm 4 `Base + L_margin`):**
  - Head-to-head `Arm 5 - Arm 4`: `d_L_margin=-0.0015` (`p=0.86231`), `d_acc_norm=-0.09 pp` (`p=0.63604`).
  - Exact 2x2 Factorial Synergy `(Arm5 - BaseK2) - ((LoopQuantK2 - BaseK2) + (Arm4 - BaseK2))`: `L_margin=-0.0021` (`p=0.99990`), `acc_norm=-0.52 pp` (`p=0.95500`).
- **Mechanistic Diagnostics (Step-0 & Pure `L_ans` Anchor):**
  - `ZO-BOLT (L_ans)` vs `Base K=2`: `d_L_ans=+0.3591` (`p=0.00010`), `d_L_margin=+0.0018` (`p=0.16958`).
  - Step-0 Probe (`K=18`): `ZO-BOLT L_margin` var cut `2003.3x`, `Q-RGE2` bias `0.0093` vs `Q-RGE1` `0.0612`, Step-0 SNR `L_margin=0.382` / `L_ans=2.201` / `1-bit=0.000`, `||g(L_ans)||/||g(L_margin)||=4.85x`.

## 3. Suite Breakdown (`ARC-Easy`, `ARC-Challenge`, `S200 MCQ`)

| Arm | `ARC-Easy acc_norm` | `ARC-Chal acc_norm` | `S200 acc_norm` | `ARC-Easy L_margin` | `ARC-Chal L_margin` |
|---|---:|---:|---:|---:|---:|
| `slqw_base_k1` | `0.7475` | `0.4300` | `0.2969` | `-0.7342` | `-0.9568` |
| `slqw_base_k2` | `0.7500` | `0.4300` | `0.3125` | `-0.6836` | `-0.9410` |
| `slqw_loopquant_k2` | `0.7525` | `0.4367` | `0.3281` | `-0.6856` | `-0.9420` |
| `zo_1bit_acc01` | `0.7500` | `0.4300` | `0.3125` | `-0.6836` | `-0.9410` |
| `zo_bolt_lans` | `0.7675` | `0.4467` | `0.3438` | `-0.6845` | `-0.9437` |
| `zo_bolt_lmargin_base` | `0.7525` | `0.4333` | `0.3125` | `-0.6811` | `-0.9412` |
| `u1_loopquant_zobolt_lmargin` | `0.7500` | `0.4367` | `0.3125` | `-0.6854` | `-0.9415` |
| `r5_shuffled_margin` | `0.7525` | `0.4467` | `0.2969` | `-0.6962` | `-0.9450` |

## 4. Hardware Resources, Live NVML Telemetry (`KG-4`), & Scope

- **Resources:** `peak_vram_gib=5.512`, `backprop_bytes=0 B`, `cuda_alloc_after_bytes=0 B`, `total_tokens=5180195`.
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `77.01 W`, `0.01021 J/tok`, `97.96 tok/J`, `14.688904 Wh`, `peak=77.0 C` (`67851` samples @ `98.8 Hz`) — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, `paired_outcomes.json` SHA-256, `cal`-only primary arm parity, 10,000-perm `KG-1..KG-4` & 2x2 synergy re-derivation, `STAGE1_REPORT.md` exact parity, and AST/text hygiene offline in pure stdlib; live GPU scores, LoopQuant calibration, 0-backprop trajectories, VRAM, and NVML are immutable live-GPU measurements.
