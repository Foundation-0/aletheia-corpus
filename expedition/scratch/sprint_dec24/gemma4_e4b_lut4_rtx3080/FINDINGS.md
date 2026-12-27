# Gemma 4 E4B IT on the RTX 3080 Laptop GPU (8 GiB)

Selected LUT4 + selective W8 for `google/gemma-4-E4B-it`. Gaussian LUT4 failed the KL check.
Selection requires lower full-test PPL and KL than IH-4, at least 97% of its median rate, at most 103% of its median J/token and at most 5.8 GiB peak NVML during decode.

| Model | Targets | PPL | ΔPPL vs BF16 | KL from BF16 (nats/token) | Top-1 (%) |
|---|---:|---:|---:|---:|---:|
| BF16 | 292282 | 87.34382839334958 | +0.0 | 0.0 | 100.0 |
| IH-4 | 292282 | 94.67852811576654 | +7.334699722416957 | 0.3027856603623606 | 78.00754066278458 |
| Gaussian LUT4 | 292282 | 82.17384549204763 | -5.16998290130195 | 0.42508647969320623 | 74.3083734201901 |
| LUT4 + selective W8 | 292282 | 86.39214355867762 | -0.9516848346719655 | 0.05947906901771709 | 90.09483991487673 |
| BF16 | 16384 | 78.25083099370279 | +0.0 | 0.0 | 100.0 |
| IH-4 | 16384 | 81.93483215153869 | +3.684001157835894 | 0.31160726610541345 | 78.21044921875 |
| Gaussian LUT4 | 16384 | 74.87141644424275 | -3.379414549460037 | 0.4307812008521287 | 73.974609375 |
| LUT4 + selective W8 | 16384 | 77.9183732681174 | -0.33245772558538533 | 0.06326789982862041 | 90.087890625 |
| Unrotated LUT4 | 16384 | 79.98243071561858 | +1.731599721915785 | 0.9089924835082182 | 63.848876953125 |
| BF16 | 255 | 79.6465587572348 | +0.0 | 0 | 100.0 |
| IH-4 | 255 | 98.16254448730876 | +18.515985730073965 | 0.3421151336767815 | 74.90196078431373 |
| Gaussian LUT4 | 255 | 69.72290337551668 | -9.92365538171812 | 0.4744940070163231 | 67.45098039215686 |
| LUT4 + selective W8 | 255 | 72.34979966829029 | -7.296759088944512 | 0.08569997289200565 | 89.01960784313725 |

| Model | tok/s | PyTorch peak MiB | NVML peak MiB | W | J/token | tokens/J | Wh/run |
|---|---:|---:|---:|---:|---:|---:|---:|
| IH-4 | 30.814570424474876 | 2665.2880859375 | 3269.1875 | 78.82340123404215 | 2.5579912407747094 | 0.3909317530333456 | 0.09095079967198967 |
| Gaussian LUT4 | 38.70884661900704 | 2666.3447265625 | 3279.1875 | 78.8098391177213 | 2.0372435621098197 | 0.4908593251188755 | 0.07243532665279359 |
| LUT4 + selective W8 | 40.339142122427425 | 3499.44921875 | 4099.1875 | 78.84463695031624 | 1.9427301555922933 | 0.5147395262905791 | 0.06907484997661488 |

WikiText-2 raw test uses 571 windows with BOS 2. The 16,384-target rows cover the first 32 windows. The 255-target rows replay the v2 dialogue. Decode shows medians across three interleaved runs of 128 steps and the highest memory use. The per-layer lookup table stays in pinned host memory.

Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)
NVML samples GPU board power at 100 Hz. Wall-plug system energy was outside the measurement. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

- Gaussian LUT4 SHA-256 `cbe46e317c77fa8bb9c6e9c775a6b42cd0ff24800a2b18f84a64ad6a182e5dc4`
- LUT4 + selective W8 SHA-256 `cc8f76de231789fe530e5b5741d9040ecddea0ea6f7ec65d4cb622caff5ac66a`
- Receipt SHA-256 `34f5633a05335baf6afe5098cbafdb411bd21d902783a4452d662afab4bdd373`
