# Hone-X v3 · 24-byte state · 12 Dec 2026
[PR #11](https://github.com/Moissanite-Labs/hone/pull/11) updated in place on `feat/hone-x-v3` · [19cc8ad019ee5ec108a3d28adf146e9f1e216d1d](https://github.com/Moissanite-Labs/hone/commit/19cc8ad019ee5ec108a3d28adf146e9f1e216d1d)
HX03 loses every prefix after `ABCDEFGIL`. Nine writes are necessary to cover nine cells. The prior 99.12% measured complete overwrites in 128-byte windows.
HX04 carries 7 recent + 9 last writes + 5 immutable header bytes + 2 mask bytes + 1 modular sum. New CLI runs use HX04. Existing HX03 files retain their logits.

| [Paired CPU study](https://github.com/Moissanite-Labs/hone/blob/19cc8ad019ee5ec108a3d28adf146e9f1e216d1d/studies/persistence.md) | HX04 | Controls and gate |
|---|---|---|
| Recall at 128 | 11,988/12,000 (99.90%) | HX03 and FIFO 25%, EMA 30.108%, lead +69.792 pp |
| Recall at 4,096 | 11,981/12,000 (99.842%) | HX03 and FIFO 25%, EMA 24.992%, lead +74.842 pp |
| All four attacks at 4,096 | 2,987/3,000 | Shuffled labels 3,101/12,000 (25.842%) across variants |
| C update p95 | 4.4988 ns | Original 6.2356 ns, −27.85% |
| C decode median / p95 | 3,202.5205 / 3,298.2822 ns | Repacked HX03 3,228.4331 / 3,290.6462 ns, −0.80% / +0.23% |
| Erasure | No universal reset | Lengths 1–64 checked, all 65,536 sum transitions verified |
| CPU Inductor 2.15.0 | 1 graph, 0 breaks per loss and step | Exact FP32/BF16 logits, max gradient gap 1.12e−8 |

Three seeds, 21,360 parameters per arm, four-way header queries, random bytes, reset, permutations and 64 forged bytes. Worst robust score 98.9%, minimum per-attack lead +67.3 pp.
Any common suffix preserves filled header differences and unequal sums. Later swaps can collide. Paired Tiny Shakespeare cost +0.005154 bits/byte over HX03.
**Δ³ OBSTRUCTION** at matched Nyquist gain 2. Energy fell 77.92% vs Δ¹ 79.36%, Δ² 78.84%, EMA 79.60%. All suppressed alternation 2.20068×.
Clean settling took 12.8906 steps (+2.61%) vs raw 12.5625 and Δ² 10.0781. Clean error at 16 was 0.004975 vs Δ² 0.001681.
**Ashby OBSTRUCTION** on 256 shifts. Recovery 6.640625 steps vs adaptive 4.058594, Huber SGD 26.746094, EMA 18.488281. Ratio 1.63619× missed ≤0.5×.
No-shift RMSE in the same order was 0.204675, 0.254973, 0.268234, 0.268626 σ, all ≤0.30. Neither controller shipped.
Isolated pytest `-I -B`, `-I -O -B`, `-I -B -W error` each passed 79 and skipped two GPU workers. Portable UBSan 15/15. Study verifier passed.
CPU only, 1,240.5 MiB measured suite peak under a 1,370 MiB cgroup limit. Clean committed tree `aletheia audit-check --safety-scan` PASS, 87 files, 0 secrets, host paths, bare asserts, caches or safety findings. WEIGHTS=0.
[CPU CI](https://github.com/Moissanite-Labs/hone/actions/runs/49009418133) passed on PyTorch 2.8.0, 2.11.0 and 2.15.0. [Formal CI](https://github.com/Moissanite-Labs/hone/actions/runs/49009418240) passed.
