# W2-B receipt — full scan complete; MXFP8 interpretation provisional
Group | pooled shift | norm ratio | cosine | angle | flip | mean expert Gini
Pre L0–5 | 0.743763 | 1.011135 | 0.726515 | 43.4050 | 0.837792 | 0.052438
Core L6–17 | 0.705627 | 1.009951 | 0.753547 | 41.1014 | 0.827479 | 0.087257
Post NVFP4 L18–19 | 0.608768 | 1.007861 | 0.816177 | 35.2961 | 0.801522 | 0.118207
Exit MXFP8 L20–23 | 0.563278 | 1.007125 | 0.842507 | 32.5942 | 0.956055 | 0.139600
T1: low/high nibble L0 expert 0 sums equal by symmetry; order not independently validated.
NVFP4: E2M1 + E4M3 scale + amax/denominator; no weight_scale_2. MXFP8: row-32 UE8M0 provisional; config says [32,32].
Cross expert L0 sampled 8192 coords: diagonal 0.722864, max off-diagonal 0.045590, 128/128 row maxima; permutation p=1.99996e-05.
Expert 0 w13 Δ effective ranks L0/6/12/20/23: 1267.69/1328.23/1345.62/1379.45/1384.68.
BF16 Δ effective ranks L6 controller/L5 attn/L6 attn/L8 controller: 61.46/335.62/329.09/59.77.
p core/pre=0.0300394; core/post-NV=0.0106198; MX/NV=7.99984e-05.
p controller/expert=0.000379992; controller/router=0.000739985; router/expert=1.99996e-05.
L0 sampled tangent mean pair cosine 0.0000341, sign-flip p=0.387281; shared rotations not identified.
Nulls exploratory; layer exchangeability assumed; depth/format confounded; no causal exit-gate claim.
R4 PASS: byte-identical three modes on L0/6/12/20/23 and identical to full-run selected rows.
Full output created <86.8 s after pre-launch log creation; observed mid-run HWM 48,608 KiB, final peak unmeasured.
SHA-256 decoder d4a9e6a564accfc523bc387bd3f2e21c540eb03b33ed69eee2eea4835cf21d8d
SHA-256 full JSON af2d104e45401ad0ee3add81c29c6179f33825bd350e6d2953f6b41a1400e120
SHA-256 summary a0d4a45f508ee58594d2a9feeb7ef3ececee9a0ec3ab0d4e3da729e224597283
SHA-256 geometry 9be196fdbdc586bd1cc8e1f6a01906ddffb1754dda33f4864e1ab5f3a96d7f3d
SHA-256 R4 each 8a2b5f9acfbbeee2dd103d5d00796da55a545f238f0c0bfb32b95602c1f82a6c
SHA-256 report 27e28cb894ce97759ea7875d2531b7fa0f60fb664eb60dbcb212f9c6be591d4d
