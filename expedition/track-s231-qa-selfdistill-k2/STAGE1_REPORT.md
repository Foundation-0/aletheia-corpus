# Track S231 Stage-1 Report (`EXP-Q110c`: Unlabeled QA-Prompt 4-Choice `head_logprobs` Self-Distillation on `SiliQwen 2.0 K=2`, `0 B` Backprop `ZO-BOLT`)

- **Model:** `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `rot_mode=1`, `4.7304 bpw`, SHA-256 `b3746ebdf3a2bc68...`) | Base: `Qwen/Qwen2.5-1.5B-Instruct` (`989aa7980e4c...`)
- **PREREG.json SHA-256:** `24e69a5724112bdd49ec652ea8d6e8bc68a1ca48eee4c8be8e691f16efaaca0a` | **Paired Outcomes SHA-256:** `af752b98a088d614c64eb8627728faef4da26947e37fb1b7d6461c127e50529c`
- **Decision:** `FALSIFIED` (`overall_pass=False`)
- **Kill Gates:** `KG-1=False`, `KG-2=False`, `KG-3=False`, `KG-4=True`
- **Best Zero-Label QA Arm:** `LF_QA_CHOICE_KL_WT2` (`ARC-Easy=75.08% +/- 0.26%`, `dK2=-0.42 pp`, `p=0.85891`, `WT2=24.875`, capture=`-100.0%` of `SUP_L_ANS` gain `+0.42 pp`; `R5_QA_SHUF_LABELS` capture=`-10.0%` [`-0.04 pp`]).
- **Data Isolation:** `S210 LoopQuant (L12..L15)` (`+0.00432 bpw`, MSE cut `41.7-71.5%`, cal `H15` drift cut `+16.92%`) calibrated on `WT2_cal` only; `d=856` readout bases & ALL `LF_QA_*` arms used strictly **192+64 unlabeled 4-choice `ARC-Easy` cal prompts (`ZERO` ground-truth labels, `ZERO` test access, `lf_isolation_ast_violations=0`)**.

## 1. Held-Out Evaluation Summary (Primary `ARC-Easy N=800`, Secondary `ARC-Chal N=300`, `4-Choice Letter N=796`, `WT2_eval 32x128`)

| Arm / 3-Seed Family | Labels | `ARC-Easy` | `d vs K2_FRZ` | `p(vs K2)` | `ARC-Chal` | `4c-Letter` | `4c-KL(K1)` | `WT2 PPL` | `dWT2(K2)` | `Best ||theta||` | `Step-0 SNR` | `Best Step` | `QRGE Bias` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `K1_FROZEN` | `0` | `74.38%` | `-1.12 pp` | `—` | `43.00%` | `89.07%` | `0.0000` | `25.177` | `-0.502` | `0.000` | `—` | `—` | `—` |
| `K2_FROZEN` | `0` | `75.50%` | `+0.00 pp` | `—` | `43.33%` | `88.57%` | `0.0488` | `25.680` | `+0.000` | `0.000` | `—` | `—` | `—` |
| `K2_LQ_ONLY` | `0` | `75.00%` | `-0.50 pp` | `—` | `43.33%` | `88.82%` | `0.0581` | `25.605` | `-0.075` | `0.000` | `—` | `—` | `—` |
| `LF_QA_CHOICE_KL` | `0` | `74.87% +/- 0.12%` | `-0.63 pp` | `0.94111` | `43.89%` | `88.57%` | `0.0576` | `25.557` | `-0.123` | `1.531` | `0.000` | `8/16/16` | `0.0007` |
| `LF_QA_CHOICE_ENT` | `0` | `74.83% +/- 0.40%` | `-0.67 pp` | `0.95270` | `44.11%` | `88.74%` | `0.0578` | `25.608` | `-0.072` | `1.350` | `0.705` | `8/16/16` | `0.0008` |
| **`LF_QA_CHOICE_KL_WT2`** | `0` | `75.08% +/- 0.26%` | `-0.42 pp` | `0.85891` | `43.78%` | `88.69%` | `0.0566` | `24.875` | `-0.805` | `1.138` | `0.535` | `16/4/16` | `0.0007` |
| `SUP_L_ANS` | `cal` | `75.92% +/- 0.31%` | `+0.42 pp` | `0.26007` | `44.44%` | `88.82%` | `0.0580` | `26.051` | `+0.371` | `3.859` | `—` | `8/16/16` | `0.0008` |
| `R5_QA_SHUF_LABELS` | `shuf` | `75.46% +/- 0.29%` | `-0.04 pp` | `0.55624` | `44.56%` | `88.82%` | `0.0568` | `25.906` | `+0.226` | `4.375` | `—` | `8/12/16` | `0.0009` |
| `R5_NOISE_CHOICE` | `0` | `75.29% +/- 0.29%` | `-0.21 pp` | `0.68693` | `43.89%` | `88.23%` | `0.0559` | `26.679` | `+0.999` | `6.000` | `—` | `16/16/16` | `0.0009` |
| `R5_K1_QA_ENT` | `0` | `74.38% +/- 0.00%` | `-1.12 pp` | `0.91411` | `43.00%` | `89.07%` | `0.0000` | `25.177` | `-0.502` | `0.000` | `—` | `0/0/0` | `0.0011` |

## 2. Per-Seed Breakdown (`101 / 202 / 303` on Held-Out `ARC-Easy`, `4c-Letter`, & `WT2_eval`)

| Run | `ARC-Easy` | `d vs K2_FRZ` | `ARC-Chal` | `4c-Letter` | `WT2 PPL` | `dWT2(K2)` | `Accepted` | `Best Step` | `Best ||theta||` | `Train SNR` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LF_QA_CHOICE_KL_s101` | `74.88%` | `-0.62 pp` | `43.33%` | `88.57%` | `25.567` | `-0.113` | `6/16` | `8` | `0.065` | `0.00` |
| `LF_QA_CHOICE_KL_s202` | `75.00%` | `-0.50 pp` | `44.33%` | `88.44%` | `25.531` | `-0.149` | `9/16` | `16` | `0.764` | `0.00` |
| `LF_QA_CHOICE_KL_s303` | `74.75%` | `-0.75 pp` | `44.00%` | `88.69%` | `25.572` | `-0.108` | `11/16` | `16` | `3.764` | `0.07` |
| `LF_QA_CHOICE_ENT_s101` | `75.12%` | `-0.38 pp` | `43.67%` | `88.69%` | `25.730` | `+0.050` | `8/16` | `8` | `0.596` | `0.42` |
| `LF_QA_CHOICE_ENT_s202` | `75.00%` | `-0.50 pp` | `43.33%` | `88.69%` | `25.626` | `-0.053` | `10/16` | `16` | `1.241` | `0.21` |
| `LF_QA_CHOICE_ENT_s303` | `74.38%` | `-1.12 pp` | `45.33%` | `88.82%` | `25.468` | `-0.212` | `9/16` | `16` | `2.215` | `0.00` |
| `LF_QA_CHOICE_KL_WT2_s101` | `75.00%` | `-0.50 pp` | `44.00%` | `88.57%` | `24.852` | `-0.828` | `9/16` | `16` | `1.002` | `0.34` |
| `LF_QA_CHOICE_KL_WT2_s202` | `74.88%` | `-0.62 pp` | `44.33%` | `88.69%` | `24.959` | `-0.721` | `13/16` | `4` | `1.271` | `0.00` |
| `LF_QA_CHOICE_KL_WT2_s303` | `75.38%` | `-0.12 pp` | `43.00%` | `88.82%` | `24.813` | `-0.867` | `10/16` | `16` | `1.141` | `0.13` |
| `SUP_L_ANS_s101` | `75.62%` | `+0.12 pp` | `45.67%` | `89.07%` | `25.863` | `+0.183` | `15/16` | `8` | `3.384` | `2.12` |
| `SUP_L_ANS_s202` | `75.88%` | `+0.38 pp` | `43.33%` | `88.69%` | `26.153` | `+0.473` | `12/16` | `16` | `2.191` | `1.94` |
| `SUP_L_ANS_s303` | `76.25%` | `+0.75 pp` | `44.33%` | `88.69%` | `26.137` | `+0.457` | `15/16` | `16` | `6.000` | `1.44` |
| `R5_QA_SHUF_LABELS_s101` | `75.12%` | `-0.38 pp` | `45.33%` | `88.94%` | `25.830` | `+0.150` | `14/16` | `8` | `3.459` | `0.86` |
| `R5_QA_SHUF_LABELS_s202` | `75.62%` | `+0.12 pp` | `44.33%` | `88.94%` | `25.727` | `+0.047` | `14/16` | `12` | `4.469` | `1.93` |
| `R5_QA_SHUF_LABELS_s303` | `75.62%` | `+0.12 pp` | `44.00%` | `88.57%` | `26.162` | `+0.482` | `14/16` | `16` | `5.197` | `1.42` |
| `R5_NOISE_CHOICE_s101` | `75.12%` | `-0.38 pp` | `43.67%` | `88.19%` | `26.287` | `+0.608` | `16/16` | `16` | `6.000` | `2.67` |
| `R5_NOISE_CHOICE_s202` | `75.12%` | `-0.38 pp` | `45.33%` | `88.69%` | `27.655` | `+1.975` | `16/16` | `16` | `6.000` | `2.21` |
| `R5_NOISE_CHOICE_s303` | `75.62%` | `+0.12 pp` | `42.67%` | `87.81%` | `26.093` | `+0.414` | `16/16` | `16` | `6.000` | `1.09` |
| `R5_K1_QA_ENT_s101` | `74.38%` | `-1.12 pp` | `43.00%` | `89.07%` | `25.177` | `-0.502` | `16/16` | `0` | `0.000` | `0.00` |
| `R5_K1_QA_ENT_s202` | `74.38%` | `-1.12 pp` | `43.00%` | `89.07%` | `25.177` | `-0.502` | `14/16` | `0` | `0.000` | `0.00` |
| `R5_K1_QA_ENT_s303` | `74.38%` | `-1.12 pp` | `43.00%` | `89.07%` | `25.177` | `-0.502` | `16/16` | `0` | `0.000` | `0.03` |

## 3. Preregistered Kill Gates (`KG-1..KG-4`) & Mechanistic `S217` vs `S227` Resolution

- **`KG-1` (`False`):** `LF_QA_CHOICE_KL=False` (Step-0 SNR=`0.000`, Step-0 KL=`0.0452` nat), `LF_QA_CHOICE_ENT=False` (Step-0 SNR=`0.705`, Step-0 H=`0.1617` nat), `LF_QA_CHOICE_KL_WT2=False` (Step-0 SNR=`0.535`).
- **`KG-2` (`False`):** `ARC-Easy` capture of `SUP_L_ANS` (`+0.42 pp`): `LF_QA_CHOICE_KL_WT2`=`-100.00%` (`-0.42 pp`), `R5_QA_SHUF_LABELS`=`-10.00%` (`-0.04 pp`); `LF_QA_CHOICE_KL_WT2` vs `R5_NOISE_CHOICE`: `-0.21 pp` (`p=0.71353`), `R5_NOISE` `dK2=-0.21 pp` (`||theta||=6.000`); `LF_QA_CHOICE_KL_WT2` vs `R5_QA_SHUF_LABELS`: `-0.37 pp` (`p=0.78372`).
- **`KG-3` (`False`):** `backprop_bytes=0 B`, Step-0 `ZO-BOLT` var cut=`144.5x`, `Q-RGE2` bias=`0.0064` vs `Q-RGE1` `0.0330`, `lf_isolation_ast_violations=0`; `2x2` loop interaction (`LF_QA_CHOICE_ENT` vs `R5_K1_QA_ENT`): `-0.67 pp` (`p=0.95200`); `LF_QA_CHOICE_KL_WT2` vs `R5_K1_QA_ENT`: `-0.42 pp` (`p=0.85721`).
- **`KG-4` (`True`):** `peak_vram_gib=5.786`, `cuda_alloc_after_bytes=0 B`, `r5_closure_probes=92` (`all_passed=True`), `nvml_complete=True`.

## 4. Live NVML Energy Telemetry & Verification Scope

- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `nvml_avg_power_w=78.17 W`, `energy_j_per_tok=0.008256 J/tok`, `energy_tok_per_j=121.12 tok/J`, `energy_wh_run=18.589585 Wh`, `peak=76.0 C`, `samples=84347` @ `98.5 Hz`, `throttle_mask=0x404`, `unknown_bits=0x0`.
- **Disclaimer:** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Verification Scope:** `--check` verifies `PREREG.json` SHA-256, `paired_outcomes.json` SHA-256, exact-`Q` proofs, `92` R5 closure probes, AST backprop & label-isolation hygiene, `_strict_json_eq` verdict parity, and exact `STAGE1_REPORT.md` parity offline in pure stdlib; external CLI checks (`6x -I`, `audit-check`, post-run `nvidia-smi < 50 MiB`) run separately.
