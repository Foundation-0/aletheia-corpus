# Dory 2.0 4B on the RTX 3080 Laptop GPU (8 GiB)

**LUT4 + W8 Protected** won with the lowest KL among eligible models. Six down projections use W8. `model.safetensors` is 2947072704 bytes. SHA-256 `fdebde35d5d4942e4af790c4214005f9f4501c494e5aea45311981dba134c098`.

WikiText-2 raw test used 301,616 targets and four loops. The controls use the first 16,384 targets. Each row compares with BF16 on matching targets. Fused IH-4 shares the Tier 2 score because only single-token decode changes. Each decode series reports medians and memory maxima over three 128-token repeats after warmup. Wh covers one repeat.

| Model | Windows | PPL | ΔPPL | KL from BF16 (nats/token) | Top-1 agreement (%) |
|---|---:|---:|---:|---:|---:|
| BF16 | 590 | 15.59194696941693 | +0.0 | 0.0 | 100.0 |
| Tier 2 IH-4 | 590 | 16.295641373436897 | +0.7036944040199664 | 0.08355257822004264 | 85.98615458065885 |
| Fused IH-4 (shared) | 590 | 16.295641373436897 | +0.7036944040199664 | 0.08355257822004264 | 85.98615458065885 |
| Gaussian LUT4 | 590 | 16.186223309454128 | +0.5942763400371973 | 0.06356409450681665 | 87.41877088748608 |
| LUT4 + W8 Protected | 590 | 16.095821807884555 | +0.5038748384676239 | 0.055418970577166944 | 88.31892207309957 |
| BF16 | 32 | 14.122039066984094 | +0.0 | 0.0 | 100.0 |
| Reference LUT, unrotated down | 32 | 16.564816769792476 | +2.4427777028083817 | 0.3716086395759547 | 70.745849609375 |
| Reference LUT, signed H64, three refits | 32 | 14.54172913671652 | +0.4196900697324253 | 0.06480602812348453 | 87.554931640625 |
| Gaussian LUT4, RMS only | 32 | 14.806172253319362 | +0.6841331863352682 | 0.07155116901396154 | 87.1826171875 |
| LUT4 + W8, three shared layers | 32 | 14.586377574181558 | +0.46433850719746417 | 0.05666234082457079 | 88.812255859375 |

| Series | Model | tok/s | PyTorch peak MiB | NVML peak MiB | W (`nvml_avg_power_w`) | J/tok (`energy_j_per_tok`) | tok/J (`energy_tok_per_j`) | Wh/run (`energy_wh_run`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Primary | BF16 | 8.783728566146173 | 6641.62841796875 | 7175.1875 | 62.5194052233562 | 7.107649493572362 | 0.14069348817838118 | 0.2527164264381284 |
| Primary | Tier 2 IH-4 | 6.048938611475997 | 2837.12060546875 | 3369.1875 | 79.83673178361872 | 13.199446108143588 | 0.07576075479281177 | 0.4693136394006609 |
| Primary | Fused IH-4 | 8.752127560760973 | 2813.2919921875 | 3369.1875 | 63.89188588032884 | 7.300154783709941 | 0.13698339687693575 | 0.25956105897635345 |
| Primary | Gaussian LUT4 | 6.168861644435624 | 2814.17138671875 | 3373.1875 | 42.790935347252145 | 6.645478078440614 | 0.15047826329368522 | 0.23628366501122183 |
| Primary | LUT4 + W8 Protected | 13.01773027505853 | 2945.9296875 | 3473.1875 | 74.65246591091734 | 5.73467604056512 | 0.17437776657763143 | 0.20389959255342646 |
| Interleaved | BF16 | 7.993962290681002 | 6641.62841796875 | 7175.1875 | 59.53618759300257 | 7.447644288040633 | 0.13427064469308664 | 0.2648051302414447 |
| Interleaved | Tier 2 IH-4 | 6.038904530051313 | 2837.12060546875 | 3371.1875 | 79.82313451172269 | 13.224180395172418 | 0.07561905313731633 | 0.47019308071724153 |
| Interleaved | Fused IH-4 | 9.190175685511235 | 2813.2919921875 | 3371.1875 | 70.96233972983578 | 7.721543326066269 | 0.12950778850443218 | 0.2745437627045784 |
| Interleaved | Gaussian LUT4 | 13.344350985539302 | 2814.17138671875 | 3375.1875 | 75.46759564313618 | 5.69165067655274 | 0.1756959547991216 | 0.2023698018329863 |
| Interleaved | LUT4 + W8 Protected | 13.890146138514314 | 2945.9296875 | 3475.1875 | 76.7204490959408 | 5.523372348344982 | 0.18104881165573403 | 0.19638657238559937 |

Uncontrolled laptop measurements at 100 Hz. NVML records board-level instantaneous GPU power telemetry, not wall-plug total system energy. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

Reload matched chat, losses on 2,608 targets and 128 decode tokens. CUDA allocations after cleanup were 0 bytes. Post-exit `nvidia-smi` read 2 MiB. README `verify_apros_gate.py --dupes --strict` 0/0 PASS. `audit.sh` WEIGHTS=0 added.
