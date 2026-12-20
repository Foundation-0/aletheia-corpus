# W6-A · LPI-207 / LPI-209 · CPU offline · seeds 0,1
Each depth cell gives CE / Acc / cos / radial corr / cross / growth. The last row scales both writes during training.

| L | AdamW | Muon |
| --- | ---: | ---: |
| 2 | 0.426 / 0.773 / 0.243 / 0.097 / 0.321 / 1.582 | 0.426 / 0.770 / 0.208 / 0.384 / 0.405 / 3.979 |
| 4 | 0.426 / 0.772 / 0.225 / 0.121 / 0.354 / 2.808 | 0.426 / 0.772 / 0.157 / 0.283 / 0.343 / 8.693 |
| 8 | 0.426 / 0.773 / 0.225 / 0.181 / 0.413 / 4.204 | 0.426 / 0.772 / 0.190 / 0.266 / 0.392 / 16.762 |
| 12 | 0.434 / 0.770 / 0.208 / 0.211 / 0.411 / 5.223 | 0.426 / 0.773 / 0.190 / 0.214 / 0.371 / 25.749 |
| 12 (1/√L) | 0.426 / 0.773 / 0.181 / 0.143 / 0.457 / 3.027 | 0.426 / 0.772 / 0.200 / 0.324 / 0.410 / 9.179 |

| L=4 | CE | Copy | Re/Im | r_eff | sv_top/med |
| --- | ---: | ---: | ---: | ---: | ---: |
| AdamW | 0.4262 | 1.0000 | 5.0967 | 7.5169 | 17.3181 |
| Muon | 0.4262 | 1.0000 | 2.6963 | 14.5443 | 2.1842 |
| SGD+Mom | 0.4361 | 0.9893 | 3.2383 | 8.3546 | 14.6905 |

Matched O,V norms 3.84 and mean step .144478. Adam / Muon / momentum directions give Re/Im 20.766 / 2.265 / 61.736, CE .4272 / .4262 / .4288.
Q1 T4 · E[(p+q)²]/E[p²+q²]=1+cross. All 152 pooled layer cosines and crosses positive. Depth-only transition FALSE_BEDROCK_SUSPECT.
Q2 T4 · Active spectrum from ΣVᵀU. Scalar norms cancel. Rank alone insufficient. Universal 7×/1.9× law FALSE_BEDROCK_SUSPECT.
R4 PASS · -I -B / -I -O -B / -I -B -W error · 42.755 / 47.605 / 43.784 s · byte-identical · 0 bare asserts.

SHA-256 [script](scripts/probe_w6a_depth_phase_and_spectral_law.py) `b028844208b9fdced934d9dd943fd9613e58c8ff4b8a01d7c0dc1d37fab272a2`  
SHA-256 [JSON](w6a_results.json) `5687c01f20ff5a13930ba03c2c7ac15ff7ca3c6610e8774a849061d1fa4abac6`  
SHA-256 [report](REPORT_W6A_DEPTH_PHASE_AND_SPECTRAL_LAW.md) `9a2f04c1b5912fd0cdd35671db9b05abf87037c3cfd1b3909009657e0cb8e2c3`
