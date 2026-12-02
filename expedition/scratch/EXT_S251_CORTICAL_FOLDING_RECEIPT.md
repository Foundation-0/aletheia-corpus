# EXT S251 — CORTICAL-FOLDING QUANT — STAGE-1 RECEIPT (N0 by default; surviving N1-candidate: O4 GI design rule, pending Stage-2 prior-art sweep)

1. Track: `$HOME/Projects/expedition/track-s251-cortical-folding-quant/` — EXACT_OPERATORS_AND_PRIOR_ART.md, exact_folding_oracle.py, bench_cortical_folding_stage1.py, STAGE1_RESULTS.json, STAGE1_REPORT.md.
2. Oracle (pure-stdlib exact-Q, 0 floats/0 numpy, 0 bare asserts by AST): exit 0 under `-I -B`, `-I -O -B`, `-I -B -W error`; 16/16 checks PASS incl. 6 R5 adversarial controls, 0 trivial self-throws (O1 invariance; O3 exhaustive partitions; O4 safety/obstruction/capacity over Q).
3. Bench (CPU-only, seeds 0-4, disjoint cal/test, matched nulls): exit 0 under `-I -B` and `-I -B -W error`, byte-identical outputs; peak RSS 302.7 MiB (<=1.5 GiB), runtime 56.7 s.
4. KILL_GATE H1 (Van Essen tension folding, MLP d=512/1024, G=64, 1.58/2.0/3.0 bpw): **FALSIFIED** — vanessen_bh beats strongest N0 baseline in 2/15 cells, mean margin -0.491 dB; co-activation increment -0.001 dB (inactive; obstruction O-C: degenerates to N0 scale-sorting, which itself is worth ~+14 dB over RTN at 2.0 bpw). Fusion itself exact: 0.000 bpw / 0.000 ns (oracle-verified).
5. KILL_GATE H2 (Biot self-avoidance & polymicrogyria, 2D/4D serpentine VQ @ 2.0 bpw/dim): **PASS** — codebook-image jump: safe (GI<=1) max 0.00% (both dims) vs unsafe (GI>=1.3) min 41.09% (2D, GI 2.28) / 5.31% (4D, GI 1.34); marginal 1.56% at GI=1.06; noisy-SQNR argmax at GI<=1 under both ball and Gaussian noise; O(L) far-jumps up to 51.70% at GI 4.18.
6. KILL_GATE H3 (Bok/Zador companding @ 2.0 bpw, d=2/4): **FALSIFIED** — Bok 2.463 / 6.482 vs H-blind scalar Lloyd-Max 2.172 / 5.414 (H-weighted distortion; obstruction O-Z: high-rate asymptotics invalid at 4 levels/axis). Stage-2 follow-up: retest at higher rate.
7. Overall: H1 FALSIFIED | H2 PASS | H3 FALSIFIED — reported as measured; two obstructions (O-C, O-Z) documented as genuine findings, no smoothing, no gate loosening.
8. sha256: efa3ed4d6758cf8da109c1a8566b9ed83c70a280635bc81c6672a01aa976bbbe EXACT_OPERATORS_AND_PRIOR_ART.md
9. sha256: 1c7f51627b64c4e6db4af0f2bcfc6be48d19d5e6e7afbbf06d2a746a2043e7f0 exact_folding_oracle.py
10. sha256: 2cc80d6bb027381bbdb46e373209161ca177025147c4d5ab669d5dd4c2292bc5 bench_cortical_folding_stage1.py
11. sha256: 0e88cc28ba7fbbbd0cc6dffb62fa44a56cc4f00839700feb04f1477457ce8aa1 STAGE1_RESULTS.json
12. sha256: 3cc6be1eff2919ee12d747e2e5154accc1d8f141b3e429af691adcb653ac1281 STAGE1_REPORT.md
