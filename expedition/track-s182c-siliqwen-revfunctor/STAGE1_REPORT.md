# Track S182c (`EXP-Q77`) Stage-1 Report — **`SiliQwen 1.0`**

- **Verdict:** `KILL_FALSIFIED` (`passed=['KG-SQ2']`, `killed=['KG-SQ1', 'KG-SQ3']`)
- **GPU Peak / Budget:** `6026.0 MiB` (`< 6656 MiB`), `0` SECDED syndromes, `+0 B` sidecar, `0 B` backprop, `total_wall_s = 681.0 s`
- **Energy Claim:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED`

## 1. Matched Arms Comparison (`128`-CD Test / `64`-GSM8K Test / `16x256`-WT2)

| Arm | Base | CD GT NLL | CD Pass@1 | GSM8K Gold NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Q0_Shipped_45bpw` (`S175f`) | QuadLPT | 0.53489 | 0.0703 | 0.64160 | 0.0781 | 2.64225 | 14.0448 |
| `Q0_Raw_A16` | Raw BlockH4 | 0.55608 | 0.0938 | 0.63874 | 0.0938 | 2.67771 | 14.5517 |
| `Q1a_Gauge_Only_A16` | G1..G4 | 0.55087 | 0.0703 | 0.63681 | 0.1094 | 2.67664 | 14.5361 |
| `Q1_Gauge_Calib_A16` | G1..G4 + s_g* | 0.53912 | 0.0547 | 0.64507 | 0.1250 | 2.67106 | 14.4553 |
| `Q2_Baseline_L10_23_QO` (3-seed mean) | Q0_Raw | 0.53069 | 0.0938 | 0.63875 | 0.0938 | 2.67935 | 14.5756 |
| `Q3_SiliQwen_Full` (3-seed mean) | Q1_Gauge | 0.52291 | 0.0521 | 0.64306 | 0.1146 | 2.67761 | 14.5504 |

## 2. Marginal Decomposition
- **Step-0 Reverse Functor (`Q1 - Q0`):** CD NLL `-0.01696`, GSM NLL `+0.00632`, WT2 PPL `-0.0964` (`+0 B`, `0` ES steps).
- **Flagship Marginal ES+Valves Lift (`Q3 - Q1`):** CD NLL `-0.01621`, GSM NLL `-0.00201`, WT2 PPL `+0.0951`.
- **Baseline ES Lift (`Q2 - Q0`):** CD NLL `-0.02539`, GSM NLL `+0.00000`, WT2 PPL `+0.0239`.
- **Total Flagship Advantage (`Q3 - Q2`):** CD NLL `-0.00778`, GSM NLL `+0.00431`, WT2 PPL `-0.0252`.

## 3. Staged Artifact (`upload_authorized=false`)
- Staged at `$HOME/hf-releases/staging-siliqwen-1.0` (`effective_bpw = 4.9522`, `model_safetensors_sha256 = 937c9b5f142925aaf9e46446aec8d48ce46f590fb2ee821225013d0dddc4590c`).
