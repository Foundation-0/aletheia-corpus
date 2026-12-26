---
license: apache-2.0
base_model: Qwen/Qwen4-35B-A3B
language:
- en
tags:
- qwen4
- bfloat16
- pruning
- reasoning-core
- zero-sgd
- research
---

# Qwen4-35B-A3B — 2.96B Reasoning Core Prototype (Pure BF16, Zero PLE)

> **⚠️ EARLY RESEARCH PROTOTYPE (`U17D_1_Raw32K`):** Our earlier `<3B` pure-BF16 zero-SGD Reasoning Core prototype (`2.961B` parameters, `36` layers, **zero quantization**, **zero SGD**, and **zero `20.5B` PLE table**). Archived here for full reproducibility alongside our newer [`5.9B` MLX Reasoning Core](https://huggingface.co/parkingsoman/Qwen4-35B-A3B-5.9B-Reasoning-Core-MLX) and [`Programmable Cartridges Pack`](https://huggingface.co/parkingsoman/Qwen4-35B-A3B-Programmable-Cartridges-MLX).

## Audited Highlights

- **Size:** `2.961B` pure BF16 (`5.65 GB` single `.safetensors` file, zero PLE table)
- **Cold Apple M5 Metal Speed & Memory:** `26.2 tok/s` (`59.0 tok/s` 3-agent swarm), `6.04 GB` peak RSS, `det_err = 0.0`, `no_dc = 0.0`
- **Trivia Stripping:** `0/13` memorized trivia leaks (`Irred = 0.789`, `OB = 0.927`, `EOS = 1.000`, `3/6` Socratic, `OOD6 PASS`)
- **Known Limits:** Earlier architecture (`PLE=OFF`, reduced core vocab) — does not match our newer `5.9B` MLX core on multi-turn coding/tool benchmarks (`0/69` on strict `trace_study` coding/logic battery).

## Download & Verify

```bash
hf download parkingsoman/Qwen4-35B-A3B-3B-Reasoning-Core-BF16 --local-dir qwen4-3b-core
```

See exact reproduction & Apple Silicon cold-verification instructions in [ParkingSoman/Cale_Experimentation/prototypes/qwen4-3b-reasoning-core/](https://github.com/ParkingSoman/Cale_Experimentation/tree/main/prototypes/qwen4-3b-reasoning-core).
