# Hone-X • ASTRA M2 • 2026-12-11
Local main `916998529ae92d39ca453522af1313c2ea9acd68` in astra-m2-honex. Clean, no remote, push or PR. Full records in RESULTS.md and results/.
For byte v, g swaps adjacent wires at v mod 4. P′=g∘P, I′=I∘g⁻¹. Deposit m=⌊v/4⌋ mod 5 with c=I′(m). Move old points x′=g(x). Check I′P′=id, P′(c)=x′.
For A then B, pull B’s shadows through I_A, push A’s points through P_B and take the newest 8. Associative, O(log T) scan depth, 35 B carried online.
z=Q(Σ E[v]⊙G[age,x]/128), then two int8 residual blocks and 3 shared steps zₖ₊₁=Q(z₀+b+Rzₖ/64), R ternary. Only 30.55% settled at step 3.
Lean 4.36.0 Pure Init, 64/64 literal [], 0/16 dead Prop, 0/169 unused data, locked single-thread lake build and leanchecker --fresh HoneXCore RC=0.
Exact integer wire norm, all prefixes, bounded slot composition, marker certificates and AND/NOT compiler B₀=4, Bₖ₊₁=4Bₖ+12. No gradient guarantee. [TC⁰ exclusion is conditional](https://aclanthology.org/2024.tacl-1.30.pdf#page=10).
CPU only, 120 fits, peak 370.52 MiB, seeds 17/61/103, same batches, AdamW, validation picks .003/.008. Main params within 2%, useful forward MACs within 2.73%, S₅ controls within 4%.
Final-state accuracy % as RoPE / Hone-X. Train T=16, 600×32 words. Test n=768 per column except 192 at 4096. +rule supplies exact operation semantics.
|Task|16|64|256|1024|4096|
|---|---:|---:|---:|---:|---:|
|S₅ +rule|3.12/100|0.52/100|0.13/100|1.56/100|2.08/100|
|S₅ learned gates|3.12/68.23|0.52/67.06|0.13/66.67|1.56/66.67|2.08/66.67|
|S₅ learned bijection|3.12/79.69|0.52/67.19|0.13/67.32|1.56/67.58|2.08/66.67|
|Parity +rule|55.34/100|50.78/100|50.39/100|50.39/100|—|
|Sum mod 5 +rule|27.34/100|20.18/100|20.44/100|18.62/100|—|
|Bounded brackets +rule|98.96/100|41.41/100|42.97/100|41.28/100|—|
|4-key recall +rule|99.87/100|35.29/100|28.26/100|23.83/100|—|
|4-key recall raw|99.87/69.14|35.29/68.49|28.26/69.27|23.83/70.70|—|
|Moving markers +rule|44.40/100|22.40/100|17.58/100|19.53/100|—|
Law-4 • RoPE also scores 100% with the S₅ rule and wins short raw recall. Two learned 605 B tables pass 600/600 transitions for all lengths. Seed 61 fails [4,0]. Shuffled moving markers score 19.66% at 256.
Tiny Shakespeare, 60,384 held-out bytes, 1,400×16×32 train. RoPE/HX params 80,112/80,160, MACs 70,752/70,272, BPB 2.8083/2.7502. Stationary HX wins at 2.7338. Byte readout sees 8 positions.
C11 -O3 -march=native, i9-11900H, 1 thread, median of 5, all logits. FP32 RoPE vs int8 HX, so speed reflects both architecture and arithmetic.
L=16/64/256/1024/4096 • RoPE tok/s 150853/123531/76335/30600/8617, KV 768L B, peak RSS 2.930→5.992 MiB.
L=16/64/256/1024/4096 • HX tok/s 440426/429429/420039/393717/411563, state 35 B, peak RSS ≤2.383 MiB, model 83,488 B.
-I -B, -I -O -B, -I -B -W error identical. Zero bare asserts. R5 rejected 11/11 + 3 stale states. C/Python 24,574 prefixes and 1,048,576 HX logits bit-exact. RoPE max |Δ| 8.40e−5 or less.
SHA-256 • SHA256SUMS `9451a5cede02edc983d25f3da959665bd737cfc7056e6fef63c7b9f0adf444c7`
HoneXCore.lean `c97d6d279a55423aa76bb2dbde32db1e4d2a851b7572e9506dff4359c9b9df78`
RESULTS.md `61af9ca982a22e701cae31ca86493c790edb054d5390a1e03399f35fea09b1a3`
edge.json `f7c76172b3ce2411abb3225d4779c0c80621b571367f219bbbdf7d8481923f61`
parity.json `f6d74b006d5629ea6d7bfeb8cfd572ada0d56e0e9c552ab567023ce5795feadc`
r5.json `a1ae9045679158f16256f3741b1c23cd01c41f36f48db338ae8f94f8a91d8f98`
