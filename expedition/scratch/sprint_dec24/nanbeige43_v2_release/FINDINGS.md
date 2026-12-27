# Nanbeige4.3-3B SphereMap-v2 on RTX 3080 Laptop GPU
**Tier 1 LUT4 — HOLD.** PPL rose 114.14%. It answered `17 + 25 = 32` and emitted five consecutive newlines after `x * x`.
**Tier 2 IH-4 — HOLD.** PPL fell 7.90%. It answered 42 and returned `x * x`. Three consecutive newlines tripped the inherited repeat check. The math answer drifted into prompt commentary.
I used a 10% PPL increase as a local review threshold and retained the Dory/Spark three-prompt checks. Neither tier was uploaded.
`Nanbeige/Nanbeige4.3-3B@1839e48bbb22c1991b1b7ff53122a26d981fc82d` • Apache-2.0 per upstream README, standard licence text supplied • 4,169,800,704 parameters • 8,339,601,408 BF16 bytes.
Transformers 5.24.0 required custom code. The pinned modules ran offline with 4.57.1 in release-local deps. Each pass reused 22 layers and applied the same final RMSNorm.
All three traces matched across 44 distinct KV slots and identical positions per pass. RoPE θ 120000000, limit 524288. Long context, ANE and Metal were untested.
Four SOP-13 raw passages, 239 predictions, BOS 166100, reset per passage, ≤8 logit rows per chunk. BF16 streamed 6 layers. [Upstream replay](metrics/bf16_replay.json) matched NLL exactly.

| Arm | Payload GiB | Mean SQNR dB | PPL | Top-1 % | KL from BF16 | Logit RMSE |
|---|---:|---:|---:|---:|---:|---:|
| BF16 | 7.76685905456543 | — | 176.4534600418483 | — | — | — |
| Tier 1 LUT4 | 2.5386028587818146 | 20.65376251426829 | 377.8539092096267 | 37.65690376569037 | 2.67244876678048 | 3.015933298057293 |
| Tier 2 IH-4 | 2.538602828979492 | 22.63680738606316 | 162.50708117489106 | 69.0376569037657 | 0.3725179973746005 | 1.1408596824113728 |

| Arm | Prefill tok/s | Decode tok/s | NVML W | J/tok | tok/J | Wh | Peak allocated MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| BF16 | 28.28325509961037 | 2.3821634956885385 | 38.25724274162542 | 16.12728091195184 | 0.062006732905539305 | 0.21503041215935784 | 6626.6494140625 |
| Tier 1 LUT4 | 72.91715905718034 | 6.498098728939462 | 79.0803416697418 | 12.268297695837198 | 0.08151090108771274 | 0.16357730261116263 | 2799.87744140625 |
| Tier 2 IH-4 | 74.44837248214704 | 6.107059884973038 | 79.81254374308514 | 13.101831977668056 | 0.07632520411683574 | 0.17469109303557406 | 2789.0556640625 |

NVML board energy covers 48 generated tokens including prompt prefill time. These uncontrolled laptop samples do not establish efficiency. BF16 timing includes host transfers.
Both decoders matched all 4,169,662,464 W4/W8 values per tier. SQNR averages 154 W4 matrices including SwiGLU gate projections and two untied W8 tables. All 45 shared norms stayed BF16.
Lowest SQNR was 19.2994 dB at L21 down_proj and 22.3359 dB at L2 k_proj respectively. [Receipt and per-tensor scores](metrics/nanbeige43_v2_eval_receipt.json).
NaN = 0, Inf = 0. Successful GPU runs ended with 0 allocated bytes and POST_EXIT_VRAM_MIB=2. Highest sampled board use including BF16 replay was 7581.1875 MiB.
3× R4 SHA-256 `0b915a109b2b5580787b3190689cc00a3740bb458726bc541813f187b6519664`.
[WEIGHTS=0](metrics/weights_check.json) in this directory. The 988 pre-existing extension matches in expedition retained identical paths, sizes and mtimes.
Full traces and both checksummed tiers are under `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/`. Rerun with `./run_nanbeige43_v2_gpu.sh eval`.
