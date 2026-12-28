Both kernels in `serial.cu` at `9069d29637770f472ac5eb86444209176ffd596b` matched all 245,936 FP32 words with zero differing bits on our RTX 3080 Laptop GPU (`sm_86`, driver `615.78.08`, `nvcc` `13.4.92`). Addition and fused multiply-add by one each gave the same bits in three runs per build.

We compared every word with the PR’s integer oracle, an independent exact calculation and the M1 Max scalar and GPU addition recordings. For the M1 Max FMA and matrix paths, all 1,200 raw words per path matched. For the other 244,736 words per path, the witness gives seven panel hashes and row counts. All 28 hashes and counts across the four paths matched.

For `{-1,-2}`, we got 858 distinct rows over all 18 starts and 757 on multiples of four. Both kernels also reproduced the collisions for all 724 minimal obstructions over their full comparison windows. The Gaussian LUT4 pair 3860 and 5144 in units of 1/4096 commuted in both signs at all 13,511 starts per sign.

<details>
<summary>Build flags and SHA-256 digests</summary>

```
-O2 -ftz=false -fmad=false -prec-div=true --gpu-architecture sm_86
-O2 -ftz=false --fmad=true -prec-div=true -arch=sm_86
-O2 -arch=sm_86
```

Each build kept 32 `FADD` instructions in the add kernel and 32 explicit `FFMA` instructions in the other. Multiplication by one is exact here.

| Data | SHA-256 |
|---|---|
| M1 Max witness JSON | `e5248b864745d560890dc554b9e3a1d76d968e8fec7b22046510d4839298e900` |
| 245,936 little-endian words in runner order without padding, shared by both kernels, both oracles and both full recordings | `06f4419e1f8f156c920e5d5fab24402be154e10f56d64791567970c7d5ba1547` |

The panel hashes use the runner’s concatenated lowercase hex rows.

| Letters | SHA-256 |
|---|---|
| `-5,-7` | `80829af0df880651ef5d8a90134b1cf7aa44c1c9939c431488029e1c63071289` |
| `-3,-5` | `b8faca51b0d5946bd9fd1a997ee267b6ae71433c8c784003582995526245639d` |
| `-3,-7` | `aee7af2bd5347757d740058d78582d3882fc904dce328e9c15f8fed00c50ad1e` |
| `-1,-2` | `6abf1ed93b25d28b47312ec77a38c78360b129a5e521f8529113a39d1bb7b962` |
| `-2,-4` | `d8b9fed36383f18ac5ebbda8c2760fcd605ea5b80e5f4b31dae5cdcc0ca5b9bc` |
| `1,2` | `41f758157480c79eb158f058db5bd1953ba41b1eb71a43f7a645b2111bf745b3` |
| `3,5` | `b6876f591330ce3b62dd63b3a7543b0de35b9fc6622cd293147bf15996c373ec` |

</details>

Are the raw FMA and matrix rows available for a direct comparison of the remaining words?
