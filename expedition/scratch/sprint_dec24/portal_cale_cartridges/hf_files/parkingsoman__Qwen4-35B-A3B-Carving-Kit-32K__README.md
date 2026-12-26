---
license: apache-2.0
base_model: mlx-community/Qwen4-35B-A3B-oQ3e-mtp
tags:
- mlx
- qwen4_moe
- pruning
- programmable-pruning
- zero-sgd
- research
---

# Qwen4-35B-A3B — 32K Carving Starter Kit (`~3.3 GB`, Zero Vault Build!)

Precomputed **compact 32K activation vault + 40-layer consumer pullback Grams** for [`Cale_Experimentation`](https://github.com/ParkingSoman/Cale_Experimentation), shrunk **17×** from the raw `54 GB` research vault (`~14–40 min` build) down to **`~3.3 GB`** with **100% bit-exact parity** on `fit_mode="base"` carving!

Contains **only** quantized numeric activation statistics (`int8` `x_q`, `fp16` scales, top-8 router indices/weights, per-neuron base energy scores, and `fp16` pullback Grams) — **zero raw text** and **zero eval overlap**.

## 1-Command Setup (Skip the 30-Minute Vault Build!)

From the root of [`Cale_Experimentation`](https://github.com/ParkingSoman/Cale_Experimentation):

```bash
hf download parkingsoman/Qwen4-35B-A3B-Carving-Kit-32K \
  --local-dir labs/decomposition/out/neuron_tree/nt_fast
```

Then immediately carve your own `6B` specialist (`~1–4 min` on a `24 GB+` Mac) or `99.5%`-deleted Micro-Jev classifier (`~1–2 min`):

```bash
cd labs/decomposition
out/fast/env/bin/python -Bu -m hyperlab.smorgasbord.carve path/to/my_task.json
```

See the full human & coding-agent guide in [`prototypes/CARVE_YOUR_OWN.md`](https://github.com/ParkingSoman/Cale_Experimentation/blob/main/prototypes/CARVE_YOUR_OWN.md).
