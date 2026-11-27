# Live RTX 3080 NVML Energy & Thermal Telemetry — Flagship Releases

- **GPU:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`sm_86`, sole GPU occupant)
- **Timestamp (UTC):** `2026-11-27T22:11:59Z`
- **Provenance Tag:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED`
- **Measurement Method:** `100 Hz` NVML (`libnvidia-ml.so.1`) INA3221 rail trapezoidal integration + concurrent `100 ms` `nvidia-smi` sampling (`power.draw`, `temperature.gpu`, `clocks.sm`) + `nvmlDeviceGetTotalEnergyConsumption` raw counter cross-check.

> **Disclaimer:** *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

> **GA104M Counter Calibration Note:** Calibrated on this RTX 3080 Laptop GPU (GA104M): nvmlDeviceGetTotalEnergyConsumption exhibits persistent idle/offset counter drift relative to the INA3221 hardware rail (nvmlDeviceGetPowerUsage / nvidia-smi power.draw). Both 100 Hz INA3221 trapezoidal rail integration (cross-checked with 100 ms nvidia-smi) and raw nvmlDeviceGetTotalEnergyConsumption deltas are reported.

| Model | Regime | `tok/s` | `avg_W` | `peak_W` | `total_J` | `J/token` | `tok/J` | `start_C` | `peak_C` | `sm_MHz` | `nvidia-smi` `100ms` `avg_W` | Raw Counter `avg_W` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **SiliQwen 1.0 (Qwen2.5-1.5B siliquant-hf-v1, 1.36 GB)** | B=1 Eager transformers.generate (128 tok) | `69.12` | `74.07` | `79.76` | `137.61` | `1.07511` | `0.93` | `62` | `65` | `1642` | `74.065` | `81.55` |
| **SiliQwen 1.0 (Qwen2.5-1.5B siliquant-hf-v1, 1.36 GB)** | B=1 StaticCache + CUDA Graph (384 tok) | `79.84` | `78.00` | `80.04` | `375.66` | `0.97827` | `1.02` | `65` | `68` | `1552` | `78.007` | `81.11` |
| **SiliGemma 1.0 (Gemma-4-E2B Form B Stage-2 sm_86)** | B=1, K=1 CUDA Graph (g32, 800 steps) | `134.60` | `73.49` | `79.84` | `436.99` | `0.54624` | `1.83` | `62` | `70` | `1612` | `72.54` | `79.43` |
| **SiliGemma 1.0 (Gemma-4-E2B Form B Stage-2 sm_86)** | B=1, K=2 CUDA Graph (g32, 600 steps) | `106.29` | `79.80` | `79.92` | `451.21` | `0.75201` | `1.33` | `70` | `71` | `1615` | `79.797` | `79.01` |
| **SiliGemma 1.0 (Gemma-4-E2B Form B Stage-2 sm_86)** | B=16, K=1 CUDA Graph (g32, 320 steps) | `869.32` | `79.87` | `80.02` | `470.62` | `0.09192` | `10.88` | `71` | `72` | `1389` | `79.873` | `78.64` |
| **SiliGemma 1.0 (Gemma-4-E2B Form B Stage-2 sm_86)** | B=16, K=2 CUDA Graph (g32, 256 steps) | `694.43` | `79.90` | `80.11` | `471.39` | `0.11509` | `8.69` | `72` | `72` | `1386` | `79.897` | `81.89` |
| **HoloSphere-V5 6L (Hoisted Woodbury + dp4a sm_86)** | B=1 CUDA Graph (12000 steps) | `1887.04` | `47.05` | `69.49` | `298.87` | `0.02491` | `40.15` | `69` | `69` | `1710` | `46.963` | `49.40` |
| **HoloSphere-V4 15M (Monarch-2 sm_86, 8.90 MB real ckpt)** | B=1 CUDA Graph (16-step capture, 12,288 tok) | `2141.86` | `43.43` | `46.70` | `249.27` | `0.02029` | `49.30` | `65` | `66` | `1710` | `43.299` | `47.81` |

## Artifact Digests

- `SiliQwen 1.0` `model.safetensors` SHA-256: `7b89e915890abe105433f7d9cb73ecdee641a6fc3ebcf73c0914be434205f699`
- `HoloSphere-V4 15M` `model.safetensors` SHA-256: `aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3`
