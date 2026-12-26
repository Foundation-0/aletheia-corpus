# Inkling-2-Mini Stage 1 · LPI-352 / LPI-353 · RTX 3080 Laptop 8 GiB

**KILL.** S‑01 decoded at 6.8373 tok/s, below the 10 tok/s gate. Nothing staged or uploaded.
Text only, original NVFP4/MXFP8, 48 applications, 16 retained IDs per physical layer. No resident expert streaming.
Three Python and three prose texts per split, no shared calibration/eval token eight-grams. Random seed 353.

| Arm | Python NLL / PPL (206 tokens) | Prose NLL / PPL (159 tokens) | Prefill / decode tok/s | Peak GiB |
|---|---:|---:|---:|---:|
| Hybrid | 0.509287 / 1.664 | 2.297509 / 9.949 | 6.352 / 2.032 | 5.317 |
| S‑01 | 1.505837 / 4.508 | 7.393181 / 1,624.867 | 123.873 / 6.837 | 5.315 |
| Random | 4.603474 / 99.831 | 7.177946 / 1,310.214 | 171.778 / 7.619 | 5.298 |
| Magnitude | 4.658185 / 105.445 | 7.054282 / 1,157.806 | 180.819 / 7.886 | 5.298 |

S‑01 beat both Python nulls but lost on prose. Held-out route coverage was 49.26% / 11.65%, entropy 5.761 / 5.624 bits.
Hybrid matched all-cold logits exactly across 365 held-out positions and a separate 17-position cached replay.
A3 changed 0 of 6,401,856 tested prefix logits. Native FP32 scaling matched all 1,048,576 positions. Additive LogPower-Pos differs.
One 32-token prefill and 16 greedy decode steps per arm. S‑01 decode used 50.506 W, 7.3869 J/tok, 0.13538 tok/J and 0.032831 Wh.
Main run NVML peak 5.413 GiB including A3, 67 °C, 1.38655 Wh. Laptop thermals and sensor lag affect short samples.
K-06 guarded, offline, no downloads, paid compute or pushes. Both exits had 0 PyTorch bytes and 2 MiB in nvidia-smi.
Three exact-Q modes byte-identical. No new weights. The project already contained 236 weight-format candidates, unchanged.
[Architecture and methodology](inkling2_s01/INKLING2_S01_ARCHITECTURE_AND_BUDGET.md) · [Measurements](inkling2_s01/INKLING2_LIVE_VERDICT.json)
Verdict SHA-256 `bb2bd9c6086a0516be40f6a85fea6c9594bf98a071bbdcd83c32a52097afdfc1`
