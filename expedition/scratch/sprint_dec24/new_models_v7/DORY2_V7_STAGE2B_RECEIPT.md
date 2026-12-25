# LPI-353 · Dory 2.0 4B CrystalSpec v7 · Stage 2B
**A KILL · B KILL · No checkpoint staged.** Offline local RTX 3080 Laptop, K-06 guarded. No downloads, uploads, paid runs or pushes.

## A · Exact verification passed, fixed-suite speed failed
All six arms matched 192/192 fixed IDs plus 96/96 extra IDs. Both controls reproduced Stage 2.
One M=K+1 graph per cycle with per-loop KV cursor rollback and GDP/conv prefix history. All 12 audited prefixes matched every state and logit byte.
Batched cuBLAS changed BF16 results. Two auxiliary products use independent rows inside the graph. W4/W8 projections remain batched.
Four fixed prompts, 188 timed tokens. Sequential k=4 ran at 54.58 and 53.91 tok/s, pooled 54.24. Prior Stage-1B recorded 57.58.
- A1 pointer, K=2 / 3 / 4, reached 39.81 / 32.04 / 27.29 tok/s.
- A2 pointer with native k=2 on misses reached 47.09 / 43.21 / 38.10 tok/s. K=2 emitted 2.00 tokens/cycle and needed 2.30 to break even.
- A2 K=2 reached 56.26 tok/s on counting, code and repetition vs 54.02 pooled, and 43.98 on reasoning and WT2 vs 54.24 pooled.
- A2 K=2 fixed suite including prefill used 86.05 W, 2.175 J/decode token, 0.460 token/J and 0.11359 Wh. Decode phase peaked at 3.974 GiB and 80 °C.
Laptop temperature, ambient conditions, fan curve and power limits can change NVML readings.

## B · Serialized GiB and WT2 PPL at 256 / 512 / 1024
Stage-1B reproduced 6.7952 / 6.2828 / 8.2949. Its adapted mixed checkpoint uses W8 embedding and head, 2.8404 GiB excluding the unused MTP sidecar.
Fresh BF16-source arms use BF16 embedding, W8 per-row head, 3.62 MiB pinned and no FWHT. AWQ used 64 × 128 C4 tokens with zero shared eval 16-grams.
- Q1 symmetric g128, 2.718 GiB, 7.3505 / 6.8227 / 8.9352.
- Q2 asymmetric g64/g128, 2.777 GiB, α=.50 gave 7.3706 / 6.6350 / 8.7635 and α=.75 gave 7.6768 / 6.9797 / 9.0971.
- Q3 W8 conditioning and AWQ g128, 2.821 GiB, α=.50 gave 7.5321 / 6.7063 / 8.9278 and α=.75 gave 8.0043 / 6.9946 / 9.2944.
- Conditioning matrices total 164.7M. W8 on the additional 1.432B repeated mixer weights took 3.476 GiB and gave 7.2496 / 6.5324 / 8.7587.
No candidate matched all four prompt PPLs. A3 changed zero prefix logits at 16 / 256 / 1024 for every arm. Q2 α=.50 PPL deltas were +.08536 / +.01633 / +.03288.
All phases ended at 0 allocated bytes and 2 MiB post-exit. Three CPU modes matched byte-for-byte. Workspace inventory unchanged at 236 pre-existing files, zero Dory weights.
[Verdict and traces](dory2_v7_stage2b/STAGE2B_VERDICT.json) · [Method and rerun](dory2_v7_stage2b/README.md) · [CPU verifier](dory2_v7_stage2b/verify_stage2b_exact.py)
