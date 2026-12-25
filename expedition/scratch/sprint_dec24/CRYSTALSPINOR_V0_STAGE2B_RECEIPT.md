# CrystalSpinor-0 Stage-2B • PARTIAL

G1 FAIL · G2 FAIL · G3 FAIL · G4 FAIL · G5 FAIL · exit_control FAIL

E0 PASS · E1 PASS · E2 PASS · E3 PASS · E4 PASS · E5 PASS

RTX 3080 Laptop GPU • 15 runs • 18,000 updates • 147,456,000 training tokens • $0 cloud

L1 − RoPE averaged -0.04609 bpb at 256 and -0.98880 at 1024. L1’s prefix gap was -0.781 pp.

Three-seed means at K=4. λ averages T1–T3. OOR and nonfinite counts are sums. Gradient norms precede clipping.

| Arm | Steps | tok/s | 256 bpb | 1024 bpb | Δ1024 | R1 | Perm | Gap pp | T3 OOD | λ | OOR | NaN/Inf | Mean max ‖g‖ | Worst ‖g‖ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 1200 | 186,556 | 2.8548 | 2.8528 | -0.00197 | 5.99% | 6.77% | -0.781 | 39.71% | -0.8461 | 0 | 0 | 10.3 | 17.45 |
| L2 | 1200 | 208,501 | 2.9044 | 2.8926 | -0.01179 | 6.77% | 6.77% | +0.000 | 72.79% | -0.6253 | 0 | 0 | 16.89 | 22.68 |
| L3 | 1200 | 300,440 | 2.9009 | 3.8416 | +0.94074 | 12.89% | 7.94% | +4.948 | 35.29% | +0.0350 | 0 | 0 | 10.41 | 11.17 |
| L4 | 1200 | 183,667 | 2.7634 | 2.7684 | +0.00500 | 22.40% | 7.42% | +14.974 | 36.46% | -0.8297 | 0 | 0 | 6.972 | 8.976 |
| L5 | 1200 | 186,108 | 2.8730 | 2.8698 | -0.00316 | 6.25% | 6.51% | -0.260 | 64.45% | -0.9498 | 0 | 0 | 11.71 | 13.59 |

Raw L4 matched 1/9 and 1/9. Post-hoc L4 matched 2/9 and 1/9 at 0.05 and 0.02 respectively, requiring both λ < 0.

Exit condition numbers for seeds 101/202/303 were 1.0000 / 1.0000 / 1.0000 for L1 and 2.0445 / 2.0025 / 1.9781 for L5.

0 OOR / 3,002,294,009,100 audited values. 0 nonfinite observations.

Live stuck rates were 0.32% nearest, 0.25% truncate and 0.30% feedback. Feedback minus nearest at 1024 was +0.00036 bpb and -0.033 pp recall across 12 PCS runs.

Wall 1210.97 s against <1,000 s. NVML peak 1639 MiB, mean 77.75 W, 26.071 Wh, 0.6365 mJ/train token, 1571.1 train tok/J including evaluation.

Strict campaign teardown FAILED • PyTorch 512 B allocated, 2,097,152 B reserved before exit • NVML 2 → 2 MiB, 0 compute PIDs.

The separate cleanup recheck reached 0 B allocated and reserved. The measured campaign remains PARTIAL with hard failures on recall, bytes and depth stability.

See [the report](crystalspinor_v0/CRYSTALSPINOR_V0_STAGE2B_REPORT.md) and [measurement JSON](crystalspinor_v0/STAGE2B_VERDICT.json).
