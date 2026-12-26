# CrystalSpinor-1 L6 split-channel test

**Both targets met on average.** L6 minus L4 on the recall gap was +47.917 pp. L6 minus L2 on T3 OOD was +20.703 pp.

**Two of three seeds cleared both targets.** The recall gaps for 101, 202 and 303 were +96.0938, +91.0156, +1.5625 pp. Seed 303 reached 99.22% T3 OOD while its R1 was only 8.98%.

RTX 3080 Laptop GPU · seeds 101, 202, 303 · 1,200 updates each · 29,491,200 new train tokens · 813,700 parameters · $0 cloud

Three-seed FP32 means at K=4. Δ1024 is 1024 minus 256 bpb. Gap is R1 minus Perm. Max ‖g‖ is the worst pre-clip norm.

| Arm | tok/s | 256 bpb | 1024 bpb | Δ1024 | R1 | Perm | Decoy | Gap pp | T3 OOD | λ | OOR | NaN/Inf | Max ‖g‖ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L3 RoPE | 300,440 | 2.9009 | 3.8416 | +0.94074 | 12.89% | 7.94% | 5.99% | +4.948 | 35.29% | +0.0350 | 0 | 0 | 11.166 |
| L4 | 183,667 | 2.7634 | 2.7684 | +0.00500 | 22.40% | 7.42% | 6.25% | +14.974 | 36.46% | -0.8297 | 0 | 0 | 8.976 |
| L2 | 208,501 | 2.9044 | 2.8926 | -0.01179 | 6.77% | 6.77% | 6.77% | +0.000 | 72.79% | -0.6253 | 0 | 0 | 22.675 |
| L1 | 186,556 | 2.8548 | 2.8528 | -0.00197 | 5.99% | 6.77% | 6.25% | -0.781 | 39.71% | -0.8461 | 0 | 0 | 17.446 |
| **L6 Split-Channel** | 143,625 | 2.9219 | 2.9240 | +0.00210 | 69.27% | 6.38% | 6.77% | +62.891 | 93.49% | -0.7937 | 0 | 0 | 17.093 |

Against RoPE, L6 changed 1024 bpb by -0.9176, the recall gap by +57.943 pp and T3 OOD by +58.203 pp.

Mean λ for total / A / B was -0.7937 / -0.8608 / -0.9385. Three CPU modes and E0–E5 passed. Changing B’s gamma left A’s keys, queries and reads bit-exact. The audit found 0 OOR in 547,260,659,364 audited values and 0 nonfinite observations.

Live R_stick was 0.385% nearest, 0.299% truncate and 0.355% feedback. W8A8 changed 1024 bpb by +0.00010.

367.8 s wall, NVML peak 1679 MiB, 75.87 W mean, 7.682 Wh including evaluation, 0.9377 mJ per train token. Teardown measured 0 B allocated and 0 B reserved before worker exit. NVML 2 → 2 MiB (0 MiB change), 0 compute PIDs.

[Report](crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md) · [Verdict](crystalspinor_v0/L6_SPLIT_VERDICT.json)
