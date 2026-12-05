# `sili-vertical` Live End-to-End 3-Pass Laptop-8GB Telemetry

> **Hardware / Energy Disclaimer:** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

- **Archive:** `siliqwen4_b2.slqw` (`14.6689 GiB`, `K=1 LoRA=True`, `KV=packed_q5`)
- **Load Time:** `13.008 s` | **Hot VRAM Experts:** `184/256` | **Hot Hit Rate:** `68.80%`
- **Warm Decode Speedup vs 0.15 tok/s Pure-Python Baseline:** **`75.19x`** (`11.278 tok/s`)
- **Warm vs Cold Speedup:** `1.044x` decode / `2.169x` cold TTFT penalty
- **Bottleneck Classification:** `FILE_BACKED_WARMUP`

| Pass | `majflt` | `minflt` | `VmRSS (MiB)` | `Peak VRAM (GiB)` | `SM MHz` | `Mem MHz` | `Power (W)` | `Temp (C)` | `Throttle` | `TTFT (ms)` | `Decode tok/s` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| Pass 1 (Cold `FADV_DONTNEED`) | 161236 | 98258 | 2287.9 | 6.9890 | 1506.7 | 6001.0 | 42.87 | 68 (max 68) | `0x404` | 2933.43 | **10.806** |
| Pass 2 (Warm Cache, Cool GPU) | 0 | 3377 | 2288.2 | 6.9890 | 1656.9 | 6001.0 | 63.37 | 70 (max 70) | `0x404` | 1352.33 | **11.278** |
| Pass 3 (Thermally Soaked `<85C`) | 0 | 2274 | 2288.3 | 6.9890 | 1687.3 | 6001.0 | 70.44 | 76 (max 78) | `0x404` | 1339.36 | **11.952** |

- **3-Pass Token Parity:** `pass1==pass2==pass3: True` (`32` new tokens)
- **Post-Teardown VRAM:** `torch.cuda.memory_allocated()==0 B`, `nvidia-smi=207 MiB`
- **Generated Text (Pass 2):** `<think>The user asks about the D4 lattice as an effective 4-dimensional vector quantizer for neural network weights. Let me think carefully.

D4 lattice`
