# W12-A · LPI-210 · Peel 5 · 20 December 2026
[Report and reproduction](SOP27_WHY_PEEL_W12A_NONLINEAR_SUM_AND_MEDIATION.md) · [Probe](scripts/probe_w12a_nonlinear_sum_and_mediation.py) · [Results](w12a_results.json)

Guarded offline CPU FP32, 12 GiB minimum. All five checkpoint hashes verified. Native greedy replay 215/215.
R4 wall including guard startup, in seconds — `-I -B` 104.782, `-I -O -B` 105.631, `-I -B -W error` 90.596.
Three byte-identical files by cmp and SHA-256, 4,265,644 bytes. AST Assert count 0.
JSON SHA-256 `83bf18dd2a82f82a3f5f33bc0d4bfb8ced2d19b0387894d1c0e552c4b1d134d7`
Probe SHA-256 `10cf92ba8a02c6d16157f55d8e8c1e6dba4f843045629fecbf364ea772f4b90f`

- P1 · B/I largest jump at MLP h23 (23/28), +.20107/+.21156. Peak y27 .35526/.36998. Exit .29967/.31767.
- P2 · Exit held-out NL Q/B/I/S/H 21/30/30/5/3 of 36. Ceiling 33. B/I ADD residual → raw SUB 6/7 at h23, depth-adjusted p 1/501.
- P2 · SUB one-hot fit saturates. With zero-anchor contrasts both ways, B/I best ADD→SUB 6/7 each, SUB→ADD 11/28 and 13/28.
- P3 · B/I NL h15 0/0, h23 26/23, y27 38/40 of 42. Both y27 controls zero. Mean margins +3.427/+3.912 nats.
- P4 · B/I ADD native 34/35, final-only 33/35, equals-only 32/33, prefix-only 21/26, all 19/17, matched all 24/29.
- P4 · All-position deletion SUB 5/7 each. Exit U .21632/.22876 versus matched .22773/.21073.
- T4 · CERTIFIED_BEDROCK for late causal steering. FALSE_BEDROCK_SUSPECT for universal equals-only necessity.
- T4 · OPEN_BOUNDARY for abstract magnitude mediation. Late answer-token steering remains an explanation.
