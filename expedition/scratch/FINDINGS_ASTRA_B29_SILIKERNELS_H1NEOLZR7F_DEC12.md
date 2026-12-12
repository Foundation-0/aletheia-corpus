# SmolLM2-135M CPU kernel findings
[PR #28](https://github.com/Moissanite-Labs/silikernels/pull/28) · [methods](https://github.com/Moissanite-Labs/silikernels/blob/feat/monarch-veriroute-phi2-kv/monarch_veriroute_phi2/README.md) · [measurements](https://github.com/Moissanite-Labs/silikernels/blob/feat/monarch-veriroute-phi2-kv/monarch_veriroute_phi2/results.json)
CPU-only offline BF16→FP32, all 30 layers, WikiText-2, 32×128 tokens, 4,064 labels. FP32 PPL 37.89682.
Peak RSS across scoring and diagnostics 1,139,156 KiB (1.086 GiB). WEIGHTS=0. No root build changes.
Exact rational replay covered all 224 block shapes, with byte-identical output under three isolated modes.
Monarch covers all blocks. The cyclic half-block shift reaches two. Some coordinates can still cancel.
Worst spike crest gains over shift at 576/768/1536D were 2.86× / 2.13× / 2.91×.
576D Monarch measured 3.02 Mvec/s vs 2.35 padded, using 576 vs 1,024 coordinates.
Rotation gate OBSTRUCTION. At 4 bits KL was 0.02647 vs 0.02510 shift, PPL 40.09 vs 39.58.
At 8 bits KL improved to 0.00269 vs 0.00506 but SQNR fell. Matched code precision costs more bytes when padded.
Exact quartic constants are 8 for φ₂ and 18 for med3. The older 108 is a loose bound.
Temporal WIN vs med3 on K/V MAE and RMSE. Full-rank and block-mean V OBSTRUCTION vs centered KV.
At 2 bits centered / φ₂ / med3 PPL was 58.48 / 195.73 / 659.66. At 3 bits it was 40.65 / 127.40 / 422.12.
Neither complex frame restored recall. DPCM improved mean V RMSE but increased PPL.
Padé WIN near zero, OBSTRUCTION globally. Error at 0.5 rad was 0.00004276 rad, reaching 0.001 at 0.94669942 rad.
Half-turn reduction cut maximum swept phase error from 3.141438 to 0.011375 rad.
3,072 real keys at layer 15, 2,048 slots, 1,024 age evictions and reuses, zero stale IDs or rebuilds.
128 probes, 35.159 µs search P99, 79.64% full R@16, 84.38% surviving R@16, 25.34% mass-weighted recall.
Returned mass 15.76% vs ideal 68.13%. Reverse KL 2.3112 nats, conditional KL 0.01324, forward KL infinite.
Strict C11/AVX2, ASan/UBSan and eight-reader TSan passed. The live TSan replay matched IDs and payloads.
Exact FP64 dot matched Fraction on 1,536 vectors. Compact CRT guard rejects the 60th maximal product.
Commit 145b6c1. All 23 GitHub checks passed, including the [new CPU workflow](https://github.com/Moissanite-Labs/silikernels/actions/runs/49027354716).
