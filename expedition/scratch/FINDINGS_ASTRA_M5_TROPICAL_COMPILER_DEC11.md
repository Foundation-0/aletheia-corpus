# Astra M5 · Wave 3D-2 · Exact tropical folding · 11 Dec 2026
Local `[REDACTED_SECRET:unix_home_path]/Projects/astra-m5-tropical-compiler` · commit `6cc8c61e9e77ef42e15c62ea41140e75f3fca8d4` · no remote, push, PR, Lean, Lake or paid API.
Replay with `python3 -I -B verify.py` and `sha256sum -c SHA256SUMS`. See RESULTS.md, cases.csv, pareto.svg and timings.json.
27 Adam ReLU parents, 16×16 hidden, 3 seeds each on 2D ellipse, 8D strokes and 16D envelope, plus 54 pruned and fine-tuned baselines.
Raw box [−128,128]ᵈ, weight scale 32. Dead uses s = +1, active −1. A in the folding identity indexes active units.
`λ ≥ 0, λᵀ A = s aᵀ, λᵀ r + s b ≤ 0  ⇒  s(aᵀv + b) ≤ 0.`
`W2[:,A] (W1[A,:] x + b1[A]) = (W2[:,A] W1[A,:]) x + W2[:,A] b1[A].`
With A v ≤ r on each covering case, max |Δ| = 0 everywhere on the real box versus each quantized parent. Int64 C11 is exact on its input grid.
Nine models per regime, correct / 18432, dead + active / 288. MACs count nonzero edges. Bytes count 32-bit coefficients and biases. CPU ns average seed medians.
| Training | Bound | Correct | Dead + active (%) | MACs | Bytes | CPU ns/sample | Speed |
|---|---|---:|---:|---:|---:|---:|---:|
| Vanilla | IBP | 17789 | 0 + 4 (1.39%) | 3607→3631 | 15616→15696 | 127.01→127.55 | 0.996× |
| Vanilla | Linear | 17789 | 1 + 4 (1.74%) | 3607→3614 | 15616→15624 | 127.01→126.77 | 1.002× |
| Vanilla | LP + splits | 17789 | 3 + 4 (2.43%) | 3607→3578 | 15616→15472 | 127.01→125.33 | 1.013× |
| L1 | IBP | 17967 | 41 + 65 (36.81%) | 1487→1440 | 7136→6524 | 48.84→47.48 | 1.029× |
| L1 | Linear | 17967 | 41 + 65 (36.81%) | 1487→1440 | 7136→6524 | 48.84→47.48 | 1.029× |
| L1 | LP + splits | 17967 | 41 + 65 (36.81%) | 1487→1440 | 7136→6524 | 48.84→47.48 | 1.029× |
| Margin | IBP | 17724 | 49 + 94 (49.65%) | 3173→1840 | 13880→7976 | 91.72→62.70 | 1.463× |
| Margin | Linear | 17724 | 49 + 94 (49.65%) | 3173→1840 | 13880→7976 | 91.72→62.70 | 1.463× |
| Margin | LP + splits | 17724 | 49 + 94 (49.65%) | 3173→1840 | 13880→7976 | 91.72→62.70 | 1.463× |
100% replay, 763/763 eliminations, 774/774 dual leaves, 1728 primal/dual optima. All 608 remaining units cross zero. Planar census agreed on 288/288 units.
GCC C11 `-O3 -march=native` and UBSan clean, 17,678,328 comparisons each, 105 kernels, ≥102,560 inputs each including all corners and the complete 2D grid.
R5 killed 920/920 mutants. Byte-identical stdout under `-I -B`, `-I -O -B`, `-I -B -W error`. Zero bare asserts. CUDA disabled. Peak child RSS 181244 KiB, largest sampled job tree 228288 KiB.
Law 4 · IBP/linear/root LP/split LP found 253/254/254/256 stable units. Synthetic 8D tents at depths 3 and 4 hit 128 splits, stayed unknown. No global minimality claim.
L1 had 74 zero outgoing columns. Margin sped up 9/9, but L1 was faster overall. Shared-host median relative IQR 12.53%. Small speed gains are uncertain.
Folded margin (2D) and L1 (16D) reached the measured frontier. Width-8 pruned L1 dominated 8D at 6073/6144 and 32.32 ns. Pruning can change outputs.
SHA-256 `RESULTS.md` `18d6ffd21af7d8e54aae0e6e38f8eca7f5ce50b14e46e6a07a83f6f309002396`
SHA-256 `SHA256SUMS` `4d9b2f0bc72cee0acec46332266cc6abbc5e95ad368f87774306c7bc8c86b22d`
SHA-256 `metrics/proofs.sha256` `3eb80fa827b73ef20f04d35a8300dc0ed815b108d0c54b2ee3070e1116ab3711`
SHA-256 `timings.json` `98dbe5e4fc11d34212dd0749e4844c659636a41709f599be5cfe53d7ad595ef1`
SHA-256 `metrics/replay.txt` `e858aae15f851a92504c422375b6e7e3bda2ff9bca28c8a40c39af1be6d0deb9`
