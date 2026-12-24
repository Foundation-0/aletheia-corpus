# MoE Router-Flip Asymmetric Quantization Reversal
Clean-room exact int and Fraction verification, deterministic.
Theorem 1 residual identity and asymmetric gap bound: PASS.
Theorem 2 margin cliff preservation and flip witness: PASS.
Theorem 4 depth cascade L=1..8 monotone match drop: PASS.
Sym Q1 match 1/1 roll-train L1 0/1.
Asym Q2-Q1 match 0/1 roll-train L1 70509/1600.
Sym Q2 match 1/1 roll-train L1 0/1.
True error Q1 141061/3200 versus Q2 43/3200.
Error ratio Q1 vs Q2 141061/43 exceeds 3.
Asym match below 13/20 at depth 6 with 100 of 100 flips.
Depth match sequence 1/2, 0/1, 0/1, 0/1, 0/1, 0/1, 0/1, 0/1.
Checks passed 2619 of 2619.
Verdict PASS. Cert SHA256 in receipt file.
