# Stage-1 Report: track-s238-tbe-bf16x (`EXP-S238-TBE-BF16X`)

- **Verdict:** `KILL_FALSIFIED` (`overall_pass=False`)
- **PREREG SHA-256:** `83662a2a6772378b0f0a004af819734cfd08671e79eb6bd04c72ec257d5a63d2`
- **NVML Scope:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` — *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

## Kill Gates

| Gate | Result | Summary |
|---|---|---|
| `KG-TB-1` | `PASS` | `0` bit mismatches across 530 sampled BF16 tensors (caps 120/120/290) + 65,536-pattern CPU selftest |
| `KG-TB-2` | `FAIL` | Aggregate `TBE=1.2656x` (>=1.35x), `bf16x=1.2876x` (>=1.25x) |
| `KG-TB-3` | `FAIL` | `sm_86` max regs `47/48`, spill `0 B`, `LDL=0/STL=0`, min GEMV speedup `0.6754x` |
| `KG-TB-4` | `PASS` | ASan+UBSan `stderr=0 B`, R5 controls `41` (>=30), `3x -I` parity `True`, source hygiene `True` |

## Real Flagship BF16 Compression Results (Sampled Tensors)

| Model | Tensors | Raw (MiB) | `bf16x` Ratio | `TBE` Ratio | Raw Tiles (%) | Bit Diffs |
|---|---:|---:|---:|---:|---:|---:|
| `Inkling-2-Mini` | 120 | 1154.97 | 1.3049x | 1.0859x | 1.33% | 0 |
| `Gemma-4-E4B` | 120 | 94.06 | 0.9958x | 2.2833x | 95.32% | 0 |
| `Qwen2.5-0.5B` | 290 | 942.29 | 1.3045x | 1.5037x | 1.64% | 0 |

## `sm_86` 48 KiB 3-Stage `cp.async` Ring GEMV vs Raw BF16

| Shape `(M x K)` | Raw (ms) | `bf16x` (ms) | Speedup | Raw BW (GB/s) | `bf16x` Eff BW (GB/s) | Max Diff | NVML Power Raw / `bf16x` (W) |
|---|---:|---:|---:|---:|---:|---:|---|
| `16384x4096` | 0.3745 | 0.5544 | 0.6754x | 358.4 | 242.1 | 0 | 42.2 / 79.6 |
| `32768x2304` | 0.4149 | 0.6108 | 0.6793x | 363.9 | 247.2 | 0 | 47.8 / 79.6 |

## Law-4 Honest Transfer Table (`Silqing` / `SiliKernels` / `SiliQuant`)

| Operator | Transfers Directly to `sm_86`? | Honest Scope / Obstruction |
|---|---|---|
| `bf16x` `8x32` 12-bit tiles | Yes (`embed_tokens`, `lm_head`, BF16-KV) | Bit-exact (`0` ULP); `sm_86` ring GEMV is `~0.68x` vs raw BF16 due to 4-bit nibble unpack ALU overhead |
| `GeoRefine TBE` | Storage/PCIe/HF checkpointing only | Measured `1.2656x` lossless on sampled tensors (below `1.35x` `KG-TB-2` threshold); sequential Huffman decode is CPU/PCIe-side, not random-access GEMV |
