# Track S227 Stage-1 Report (`EXP-S227`: Label-Free `K=2` Quantized-Loop Covariate-Shift Cure via `0 B`-Backprop `ZO-BOLT` + `S210 LoopQuant`)

- **Model:** `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `rot_mode=1`, `4.7304 bpw`, SHA-256 `b3746ebdf3a2bc68...`) | Base: `Qwen/Qwen2.5-1.5B-Instruct` (`989aa7980e4c...`)
- **PREREG.json SHA-256:** `62f00adb9d6e2ec2da2c318d0178389b7d79cd1fa390f59f55caabf9e4befbe5` | **Paired Outcomes SHA-256:** `422903fb103572ba33411bfb6d49d92a11cc93bec17e3fe857f66141ec2379e2`
- **Decision:** `FALSIFIED` (`overall_pass=False`)
- **Kill Gates:** `KG-1=False`, `KG-2=False`, `KG-3=True`, `KG-4=True`
- **Best Label-Free Arm:** `LF_WT2_NLL` (`ARC-Easy=75.04% +/- 0.07%`, `dK2=+0.04 pp`, `p=0.50315`, `WT2=25.337`, capture=`2.4%` of `SUP_L_ANS` gain `+1.75 pp`).
- **Data Isolation:** `S210 LoopQuant (L12..L15)` (`+0.00432 bpw`, MSE cut `41.7-71.5%`, cal `H15` drift cut `+16.92%`), `d=856` readout bases, and ALL label-free ZO arms used **100% unlabeled `WikiText-2` validation text (`ZERO` task prompts, `ZERO` task labels)**.

## 1. Held-Out Evaluation Summary (Primary `ARC-Easy N=800`, Secondary `ARC-Chal N=300`, `WT2_eval 32x128`)

| Arm / 3-Seed Family | Labels | `ARC-Easy` | `d vs K2_FRZ` | `p(vs K2)` | `ARC-Chal` | `WT2 PPL` | `dWT2(K2)` | `Best ||theta||` | `Final ||theta||` | `Pooled Train SNR` | `Step-0 SNR` | `Best Val Step` | `QRGE Bias` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `K1_FROZEN` | `0` | `74.50%` | `-0.50 pp` | `—` | `42.67%` | `25.177` | `-0.502` | `0.000` | `0.000` | `—` | `—` | `—` | `—` |
| `K2_FROZEN` | `0` | `75.00%` | `+0.00 pp` | `—` | `42.67%` | `25.680` | `+0.000` | `0.000` | `0.000` | `—` | `—` | `—` | `—` |
| `K2_LQ_ONLY` | `0` | `74.88%` | `-0.12 pp` | `—` | `44.00%` | `25.605` | `-0.075` | `0.000` | `0.000` | `—` | `—` | `—` | `—` |
| **`LF_WT2_NLL`** | `0` | `75.04% +/- 0.07%` | `+0.04 pp` | `0.50315` | `43.56%` | `25.337` | `-0.342` | `1.274` | `1.297` | `0.49` | `4.765` | `7/28/28` | `0.0005` |
| `LF_SELF_KL` | `0` | `74.87% +/- 0.00%` | `-0.12 pp` | `0.71693` | `44.00%` | `25.605` | `-0.075` | `0.000` | `0.429` | `1.89` | `0.369` | `0/0/0` | `0.0003` |
| `LF_HYBRID_WT2_KL` | `0` | `74.71% +/- 0.07%` | `-0.29 pp` | `0.80142` | `43.56%` | `25.354` | `-0.326` | `1.131` | `1.149` | `1.80` | `4.773` | `21/28/21` | `0.0004` |
| `SUP_L_ANS` | `cal` | `76.75% +/- 0.66%` | `+1.75 pp` | `0.00810` | `44.33%` | `25.828` | `+0.148` | `6.000` | `6.000` | `1.52` | `—` | `21/28/28` | `0.0001` |
| `R5_NOISE_TARGET` | `0` | `61.00% +/- 1.19%` | `-14.00 pp` | `1.00000` | `43.00%` | `2777.244` | `+2751.565` | `6.000` | `6.000` | `65.04` | `—` | `28/28/28` | `0.0005` |
| `R5_K1_ADAPTED_LF` | `0` | `74.08% +/- 0.07%` | `-0.92 pp` | `0.85361` | `42.56%` | `24.941` | `-0.739` | `1.236` | `1.270` | `0.77` | `—` | `28/28/14` | `0.0005` |
| `R5_SINGLE_SEED_QRGE1` | `0` | `74.71% +/- 0.07%` | `-0.29 pp` | `0.77482` | `43.11%` | `25.375` | `-0.305` | `0.923` | `0.952` | `1.47` | `—` | `14/21/28` | `0.0392` |

## 2. Per-Seed Breakdown (`101 / 202 / 303` on Held-Out `ARC-Easy` & `WT2_eval` + Rollback Diagnostics)

| Run | `ARC-Easy` | `d vs K2_FRZ` | `ARC-Chal` | `WT2 PPL` | `dWT2(K2)` | `Accepted` | `Best Step` | `Best ||theta||` | `Final ||theta||` | `Train SNR` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LF_WT2_NLL_s101` | `75.00%` | `+0.00 pp` | `44.00%` | `25.302` | `-0.378` | `15/28` | `7` | `1.409` | `1.479` | `0.62` |
| `LF_WT2_NLL_s202` | `75.00%` | `+0.00 pp` | `43.33%` | `25.257` | `-0.423` | `17/28` | `28` | `1.038` | `1.038` | `0.23` |
| `LF_WT2_NLL_s303` | `75.12%` | `+0.12 pp` | `43.33%` | `25.453` | `-0.226` | `19/28` | `28` | `1.375` | `1.375` | `0.62` |
| `LF_SELF_KL_s101` | `74.88%` | `-0.12 pp` | `44.00%` | `25.605` | `-0.075` | `16/28` | `0` | `0.000` | `0.750` | `3.21` |
| `LF_SELF_KL_s202` | `74.88%` | `-0.12 pp` | `44.00%` | `25.605` | `-0.075` | `13/28` | `0` | `0.000` | `0.216` | `2.18` |
| `LF_SELF_KL_s303` | `74.88%` | `-0.12 pp` | `44.00%` | `25.605` | `-0.075` | `16/28` | `0` | `0.000` | `0.320` | `0.28` |
| `LF_HYBRID_WT2_KL_s101` | `74.75%` | `-0.25 pp` | `43.33%` | `25.368` | `-0.311` | `18/28` | `21` | `0.843` | `0.867` | `1.15` |
| `LF_HYBRID_WT2_KL_s202` | `74.75%` | `-0.25 pp` | `44.00%` | `25.342` | `-0.337` | `17/28` | `28` | `1.876` | `1.876` | `2.87` |
| `LF_HYBRID_WT2_KL_s303` | `74.62%` | `-0.38 pp` | `43.33%` | `25.351` | `-0.328` | `17/28` | `21` | `0.675` | `0.704` | `1.40` |
| `SUP_L_ANS_s101` | `76.00%` | `+1.00 pp` | `44.00%` | `26.209` | `+0.530` | `26/28` | `21` | `6.000` | `6.000` | `1.03` |
| `SUP_L_ANS_s202` | `77.25%` | `+2.25 pp` | `44.67%` | `25.516` | `-0.164` | `23/28` | `28` | `6.000` | `6.000` | `2.22` |
| `SUP_L_ANS_s303` | `77.00%` | `+2.00 pp` | `44.33%` | `25.758` | `+0.079` | `24/28` | `28` | `6.000` | `6.000` | `1.31` |
| `R5_NOISE_TARGET_s101` | `61.62%` | `-13.38 pp` | `42.67%` | `2574.279` | `+2548.600` | `26/28` | `28` | `6.000` | `6.000` | `49.07` |
| `R5_NOISE_TARGET_s202` | `59.62%` | `-15.38 pp` | `43.00%` | `4019.059` | `+3993.379` | `25/28` | `28` | `6.000` | `6.000` | `71.92` |
| `R5_NOISE_TARGET_s303` | `61.75%` | `-13.25 pp` | `43.33%` | `1738.395` | `+1712.715` | `25/28` | `28` | `6.000` | `6.000` | `74.13` |
| `R5_K1_ADAPTED_LF_s101` | `74.12%` | `-0.88 pp` | `43.00%` | `24.996` | `-0.684` | `18/28` | `28` | `1.613` | `1.613` | `0.94` |
| `R5_K1_ADAPTED_LF_s202` | `74.00%` | `-1.00 pp` | `42.00%` | `24.800` | `-0.880` | `18/28` | `28` | `1.256` | `1.256` | `0.56` |
| `R5_K1_ADAPTED_LF_s303` | `74.12%` | `-0.88 pp` | `42.67%` | `25.028` | `-0.651` | `19/28` | `14` | `0.840` | `0.940` | `0.81` |
| `R5_SINGLE_SEED_QRGE1_s101` | `74.62%` | `-0.38 pp` | `43.00%` | `25.392` | `-0.287` | `14/28` | `14` | `0.637` | `0.678` | `1.85` |
| `R5_SINGLE_SEED_QRGE1_s202` | `74.75%` | `-0.25 pp` | `43.33%` | `25.330` | `-0.349` | `19/28` | `21` | `1.529` | `1.575` | `0.98` |
| `R5_SINGLE_SEED_QRGE1_s303` | `74.75%` | `-0.25 pp` | `43.00%` | `25.402` | `-0.278` | `16/28` | `28` | `0.604` | `0.604` | `1.58` |

- **Validation Rollback Note (`LF_SELF_KL`):** `theta` moved during fit (`accepted_steps=16/13/16` of `28`, `final ||theta||=0.750/0.216/0.320`, `Pooled Train SNR=1.89` (Step-0 SNR=0.369)), but held-out `wt_cal_val` checkpoints did not beat step-0 (`best_val_step=0/0/0`), rolling `best_theta` back to `||theta||=0.000` (`K2_LQ_ONLY`).

## 3. Preregistered Kill Gates (`KG-1..KG-4`) & Mechanism Verification

- **`KG-1` (`False`):** `LF_WT2_NLL=False`, `LF_SELF_KL=False`, `LF_HYBRID_WT2_KL=False`.
- **`KG-2` (`False`):** Capture=`2.38%` (`+0.04 pp` / `+1.75 pp`), `LF_WT2_NLL` vs `R5_NOISE_TARGET`: `+14.04 pp` (`p=0.00010`), `R5_NOISE` `||theta||=6.000`.
- **`KG-3` (`True`):** `2x2` loop interaction (`LF_WT2_NLL` vs `R5_K1_ADAPTED_LF`): `+0.46 pp` (`p=0.20728`); matched `LF_WT2_NLL` `2x2`: `+0.46 pp` (`p=0.21558`); `backprop_bytes=0 B`, Step-0 `ZO-BOLT` var cut=`239.8x`, `Q-RGE2` bias=`0.0020` vs `Q-RGE1` `0.0359`; `LF_HYBRID` vs `R5_SINGLE_SEED_QRGE1`: `-0.00 pp` (`p=0.59544`, run bias `0.0004` vs `0.0392`).
- **`KG-4` (`True`):** `peak_vram_gib=5.472`, `cuda_alloc_after_bytes=0 B`, `r5_closure_probes=46` (`all_passed=True`), `nvml_complete=True`.

## 4. Live NVML Energy Telemetry & Verification Scope

- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `nvml_avg_power_w=77.99 W`, `energy_j_per_tok=0.009395 J/tok`, `energy_tok_per_j=106.44 tok/J`, `energy_wh_run=18.965901 Wh`, `peak=78.0 C`, `samples=86286` @ `98.6 Hz`, `throttle_mask=0x404`, `unknown_bits=0x0`.
- **Disclaimer:** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Verification Scope:** `--check` verifies `PREREG.json` SHA-256, `paired_outcomes.json` SHA-256, exact-`Q` proofs, `46` R5 closure probes, AST/text/unlisted-file hygiene, `_strict_json_eq` verdict parity, and exact `STAGE1_REPORT.md` parity offline in pure stdlib; external CLI checks (`3x -I`, `audit-check`, post-run `nvidia-smi < 50 MiB`) run separately.
