# Track S190 (`EXP-Q88b`) — Operational Unlock of Weight-Cloud Geometry (`SiliTrain` & `SiliQuant`)

- **Overall Stage-1 Disposition:** **`KILL_FALSIFIED`**
- **PREREG SHA-256:** `efdefe1f7a7b46153a95b4e837cc0d498428e35bb3db6ca7bd62a69fa51a4573`
- **Verdict SHA-256:** `65f0ed3e8fb85e7160053d81d238d37c6dc08afd503f2e3951e766931f9198f9` (`payload=9454f26ba7164b89...`)
- **Invariants:** `backprop_bytes=0`, `syndrome_errors=0`, `oob_groups=0`, `elapsed=764.7 s`
- **Energy Provenance:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## 1. Kill-Gate Scorecard

| Gate | Threshold | Measured | Verdict |
|---|---|---|---|
| **`KG-S190-A`** (Gram-Cellular ES vs Iso & Rand) | `>= 2/3` benchmarks `Delta_NLL <= -0.005`, `p < 0.05` | `0/3` (`0 < (FAIL) 2`) | **`KILL_FALSIFIED`** |
| **`KG-S190-B`** (Gram-Cellular EF `A_16` Output SQNR) | `>= +0.25 dB` vs contig, `>= +0.10 dB` vs Rand-EF | `+4.5444 dB` (>= `+0.25`), `+0.0370 dB` (< (FAIL) `+0.10`) | **`KILL_FALSIFIED`** |

## 2. Experiment A — Zero-Backprop ES on `Qwen2.5-1.5B-Siliquant-4.5bpw` (`L10..L26` `q/o/down_proj`)

- **Step-0 L26 `down_proj` SNR:** `Isotropic=5.0044e-01` (`cos=+0.0004`), `Random_Block=5.1012e-01` (`cos=+0.0033`), `Gram_Cellular=5.0219e-01` (`cos=-0.0001`)
- **NVML (`100 Hz`):** `avg_power=79.36 W`, `J/tok=0.015487`, `tok/J=64.57`, `Wh=7.81219`, `samples=34990 (98.7 Hz)`

| Benchmark | Base NLL | Isotropic ES | Random-Block ES | Gram-Cellular ES | `Delta` vs Iso (`p`) | `Delta` vs Rand (`p`) | Gate |
|---|---:|---:|---:|---:|---|---|---|
| WT2 Held-Out | 2.65727 | 2.65784 | 2.65613 | **2.65840** | `+0.00056` (`p=0.7055`) | `+0.00226` (`p=0.9991`) | FAIL |
| GSM8K Held-Out | 0.63782 | 0.63641 | 0.63784 | **0.63601** | `-0.00040` (`p=0.4226`) | `-0.00184` (`p=0.0011`) | FAIL |
| Countdown Held-Out | 0.59894 | 0.58944 | 0.58385 | **0.58663** | `-0.00281` (`p=0.0003`) | `+0.00278` (`p=0.9999`) | FAIL |

## 3. Experiment B — Activation-Weighted Correlated `A_16` (`4.0 bpw`) Error-Feedback Rounding

| Model | Scheme | Output SQNR All (dB) | Output SQNR S188-Subset (dB) | Live `WT2` NLL | Live `WT2` PPL |
|---|---|---:|---:|---:|---:|
| `qwen25_1p5b` | `Dense_BF16` (ref) | — | — | 2.62898 | 13.860 |
| `qwen25_1p5b` | `Control_A_Contig_BH4` | 18.8112 | 19.6774 | 2.84830 | 17.258 |
| `qwen25_1p5b` | `Control_A_Contig_Had163` | 18.8036 | 19.6797 | 2.82862 | 16.922 |
| `qwen25_1p5b` | `Control_B_Random_Block_EF` | 22.5991 | 26.3821 | 2.70170 | 14.905 |
| `qwen25_1p5b` | `Treatment_C_Gram_Cellular_EF` | 22.6045 | 26.4353 | 2.70324 | 14.928 |
| `gemma4_e2b_it` | `Dense_BF16` (ref) | — | — | 5.44077 | 230.619 |
| `gemma4_e2b_it` | `Control_A_Contig_BH4` | 20.4289 | 20.9843 | 5.25047 | 190.657 |
| `gemma4_e2b_it` | `Control_A_Contig_Had163` | 20.4206 | 20.9134 | 5.09807 | 163.706 |
| `gemma4_e2b_it` | `Control_B_Random_Block_EF` | 25.6559 | 27.3049 | 5.25389 | 191.310 |
| `gemma4_e2b_it` | `Treatment_C_Gram_Cellular_EF` | 25.7244 | 27.4588 | 5.34042 | 208.599 |

- **NVML `qwen25_1p5b` (`100 Hz`):** `avg_power=9423139146.41 W`, `J/tok=0.095857`, `tok/J=10.43`, `Wh=2.61754`, `samples=15039 (15039000000.0 Hz)`
- **NVML `gemma4_e2b_it` (`100 Hz`):** `avg_power=14724686790.46 W`, `J/tok=0.149787`, `tok/J=6.68`, `Wh=4.09019`, `samples=23517 (23517000000.0 Hz)`
