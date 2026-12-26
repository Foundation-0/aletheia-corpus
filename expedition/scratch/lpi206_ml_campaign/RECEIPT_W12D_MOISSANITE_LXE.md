# W12-D2 receipt — partial synthesis, 2026-12-20

- 131 repos inventoried: 33 had PR/branch metadata fetched, 98 skipped/not excavated; `exo` explicitly skipped.
- Trace: 144/144 JSONL records parsed, 55 tool outputs; this does not establish exhaustive evidence review.
- Saved: 156 open PR records, 232 merged records sampled, ~423 branch names; not all bodies or branch contents audited.
- Pagination gaps: `weft` actually 67 open PRs; `siliquant` 159 and `weft` 128 branches, vs 100 each saved.
- Nine catalog rows: 2 provisional `NET_NEW_ENTRY`, 5 `UPGRADE_EXISTING_ENTRY`, 2 `BLOCKED_OR_DUPLICATE`; not organization-wide counts.
- Already submitted lxe #25: Hamming group-ball and cathedral; excluded.
- Ranked leads below are **open PR, source-reported results**, draftable only with explicit unmerged-source caveats and further review:
- E8 glue decoder: PPL 40.38288 vs 55.29721; [siliquant #149](https://github.com/Moissanite-Labs/siliquant/pull/149); `cpu-kernels`.
- RoPE bias: PPL 21926.249 → 14.242, BF16 10.303; [siliquant #142](https://github.com/Moissanite-Labs/siliquant/pull/142); `kv-cache`.
- Packed E8Y: 1.59–1.72× resident BF16 CPU; [siliquant #151](https://github.com/Moissanite-Labs/siliquant/pull/151); `gemm-gemv`.
- Rotated K8V4: 2.204–2.309× BF16 long-context attention; [silikernels #38](https://github.com/Moissanite-Labs/silikernels/pull/38); `kv-cache`.
- PC-WSC Q4_K: PPL 12.4370 vs RTN 13.0963; stock imatrix 12.3454; [siliquant #153](https://github.com/Moissanite-Labs/siliquant/pull/153); `quant-calibration`.
- Dual-projection: 2.42–2.84× BF16 at B=1; [silikernels #35](https://github.com/Moissanite-Labs/silikernels/pull/35); `gemm-gemv`.
- E15 LDLQ: 179.57 PPL vs FP32 37.89682; [silikernels #27](https://github.com/Moissanite-Labs/silikernels/pull/27); `quant-calibration`.
- Full caveats, hashes, dedup paths, batching and inventory gaps are in the report; no benchmark reruns or external writes.
