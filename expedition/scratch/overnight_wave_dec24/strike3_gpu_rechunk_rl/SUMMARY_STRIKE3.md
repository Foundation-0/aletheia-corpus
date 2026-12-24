# Strike 3 | RTX 3080 Laptop 8 GiB | H4 clean
KG-ML-1 FAIL on both corpora, including the four-level repair. Five paired seeds. BPB order is flat, Layer 1, Layer 2, reversed.
Grammar 1.01529493 / 0.98829751 / 0.99148656 / 0.98816097. L2 savings vs L1 −0.00318905 and vs reversed −0.00332559.
CPython 3.24701582 / 2.73252572 / 2.68666518 / 2.67645177. L2 savings vs L1 +0.04586054 and vs reversed −0.01021341.
SOP-25 repair L2 / reversed scored 0.99101942 / 0.98824576 on grammar and 2.66849135 / 2.65723296 on code. Null gate required +0.01.
A used 171,136 parameters, 6,681,526,272 dense FLOPs/step × 320 = 2,138,088,407,040 per fit, 60 fits. Pointwise, routing and optimiser costs excluded.
A NVML 2,406 samples, 77.154627 W, 0.000075075838 J/input, 13,319.864652 inputs/J, 2.60102743 Wh, 6.320977 ms/step inclusive.
KG-ML-2 PASS in 8/8 seeds. Order is vanilla, clip, gate, both. Final P(any lap) 0.99425679 / 0.99424851 / 0.00070731 / 0.00065422.
Wrong inversions 15,039/144,971 / 0/145,184 / 64,467/287,099 / 0/247,852. Exact checks 254/256 raw binary, 0/6,561 clipped ternary.
True return −2.967245 / −2.967202 / 0.744088 / 0.744122 of 0.75. Mean hack probability fell 1,519.75× raw to both, worst seed 1,261.85×.
B NVML 230 samples, 26.914242 W, 0.000005792398 J/decision, 172,640.059017 decisions/J, 0.09118057 Wh, 1.588040 ms/step inclusive.
A/B peaks in MiB were 211.593262/1.053711 allocated, 298/2 reserved and 811.1875/495.1875 sampled device. Both exited at zero allocated bytes. Post-run device 2 MiB.
Both used K-06 with 10 GiB minimum, idle GPU, 900 s timeout and verdict fsync before teardown. Independent three-mode audits matched.
PR targets include Moissanite-Labs/silitok for byte NLL and causal controls, Foundation-0/quotient-lp-bounds for LP witnesses and Foundation-0/math0 for the sign regression.
SHA-256 receipts follow. SHA256SUMS also covers this summary, checks and raw traces.
baf5fb8841b2997e55e2befe3831bc01ff25ea4308db0367d3d84938e31cab6a  exp_layer2_rechunking.py
b92d30ca33928a57ad0ef40f4a2d0d83cf88f8dc44e293ef79ac55d603ec82c5  exp_quotient_gate_vs_clip.py
6059b9157573ec884e3a29553d24e05ef5e9ce3cf894a12beda711fbd4726a58  strike_runtime.py
9d810bce535f593775595a0ace98db2fdc7d22ddff75c04ac90a2c6831a01b25  run_guarded.sh
c72bb439ebabfcedbf0728205234f99e8f325ab8b8d44c7e4032e17b5a333a57  STAGE1_VERDICT.json
5aa79a39a49fb89f57394d95b0cdac81deac0e9dfe73034dcb3571291251c43c  SOP27_WHY_PEEL_STRIKE3_GPU.md
e6760384c3cb4a554ba4a7fcddc5c7450209d9abaf11c4d077512a2b5f494867  cartography/frontier_portals.md
