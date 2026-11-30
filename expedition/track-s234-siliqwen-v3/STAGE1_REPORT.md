# Track S234 Stage-1 Report: SiliQwen-3.0 (`ahrazzle/SiliQwen-3.0`)

- **Model:** `Qwen/Qwen2.5-1.5B-Instruct` (`989aa7980e4cf806f80c7fef2b1adb7bc71aa306`)
- **Reused `.slqw v2`:** `siliqwen_2.0_u1_mxfp8.slqw` (`912714688` B, SHA-256 `b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564`)
- **Bartleby Config-Drift Guard:** `PASS` (`19` upstream fields exact-matched)
- **Decision:** `HONEST_PARTIAL_KILL_GATE_DISCLOSURE`
- **Kill Gates:** `KG-SW3-1=True`, `KG-SW3-2=False`, `KG-SW3-3=True`, `KG-SW3-4=False`, `KG-SW3-5_in_script=True`

## 1. Quality, Needle, & ARC-Easy Summary (`0-bpw k_bias` + `H_8 x Had.16.3` / `V720-64B`)

| Arm | KV BPW | `WT2` PPL (`L=2048`) | `GSM8K` NLL | Passkey (`N=40`) | `ARC-Easy` (`N=300`) |
|---|---:|---:|---:|---:|---:|
| `bf16_bf16_kv` | `16.0000` | `9.708` | `1.3236` | `40/40 (100.0%)` | `77.00%` |
| `slqw_bf16_kv` | `16.0000` | `10.140` | `1.3303` | `40/40 (100.0%)` | `75.33%` |
| `slqw_h8had163_3b3b` | `3.0625` | `10.847` | `1.3135` | `40/40 (100.0%)` | `75.00%` |
| `slqw_h8had163_3b2b` | `2.5625` | `12.041` | `--` | `40/40 (100.0%)` | `70.67%` |
| `slqw_v720_64b` | `4.0000` | `10.779` | `--` | `40/40 (100.0%)` | `75.33%` |
| `slqw_r5_no_kbias_3b3b` (`k_bias_mode="none"`: unseparated, `b_k` folded directly into quantized KV without 0-bpw separation) | `3.0625` | `26464.503` | `--` | `0/40 (0.0%)` | `--` |
| `slqw_r5_wrong_kbias_3b3b` | `3.0625` | `64368.240` | `--` | `0/40 (0.0%)` | `--` |

## 2. Bare-Metal `sm_86` CUDA Parity, Static Arena, & Matched `100 Hz` NVML

- **CUDA-vs-Python `.slqw` Parity (`3b3b`):** `B=1 cos=0.905509` (`top1=54/64`), `B=16 cos=0.953302` (`top1=768/1024`), `16x64 |dNLL|=0.032682` (`last cos=0.976616`)
- **CUDA-vs-Python `.slqw` Parity (`bf16`/`3b2b`/`v720`):** `B=1 cos=0.996911` / `0.951766` / `0.980076`
- **Static Arena (`3b3b`):** `B=1 @ 128K = 1686.44 MiB` (`live 2076.06 MiB`), `B=16 @ 32K = 3744.44 MiB` (`live 4134.06 MiB`), `0 B` dyn alloc (`1,000` steps)
- **Throughput (`3b3b` vs `bf16`):** `B=1 t=128`: `187.90` vs `203.01 tok/s`; `B=16 t=128`: `1263.09` vs `1434.90 tok/s`; `B=1 t=16384`: `45.28` vs `80.75 tok/s`
- **Energy Telemetry (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
