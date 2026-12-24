# W13-A · LPI-210 · Peel 6 · 20 December 2026
[Report and recipe](SOP27_WHY_PEEL_W13A_CHANGED_CODE_AND_PREFIX_Q.md) · [Probe](scripts/probe_w13a_changed_code_and_prefix_q.py) · [JSON](w13a_results.json)
Guarded offline CPU FP32, 12 GiB minimum, five pinned checkpoints. Paired numbers follow B and I.
R4 guard-inclusive wall times — `-I -B` 638.959 s, `-I -O -B` 565.152 s, `-I -B -W error` 540.790 s.  
All three runs match byte for byte. All three pairwise `cmp` checks passed and `sha256sum` agreed. 3,833,629 bytes. AST Assert count 0.  
JSON SHA-256 `4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54`  
Probe SHA-256 `bbdf8ebac8053750a3a67d1c2fb7120061c591f1774a965f945ca1ffd4168d2a`

- E1 · Full/disjoint SUB 35/32, restricted to 2–8 gives 28/25. Disjoint h23 jumps +.30332/+.32483. ADD +.20107/+.21156.
- E1 · y27 ADD→disjoint 23/25 and 22/25, reverse 28/28 both. All four depth-adjusted tails 1/501.
- E2 · Native words 71/71 each. h23 WORD_SUB 30/48 of 150, orthogonal 0/0, wrong 1/1. Word margins +6.421/+8.762 nats, digit +6.033/+8.277.
- E2 · WORD_ADD 52/68 of 168. No digit hijacks. The h23 five→seven word test fails 8/8 in each. Reverse DIGIT_SUB 111/104 of 150 at h23 and 150/150 each at h25.
- E3 · Rank 6 at h23. Digit ADD 34→6 and 35→9. Word ADD 36→20 and 36→21. Disjoint digit 32→25 and 32→27, rescue 7/7 and 5/5.
- E4 · ADD prefix 21/26, operands 21/29, all 19/17, middle all 19/23. All four strictly below eight controls on count, Δ log P and h23 U.
- E4 · Middle all h23 U .20484/.21315. Prefix disjoint SUB stays 32/32 each, Q rises 20→27.
- T4 · CERTIFIED_BEDROCK for the shared h23 jump, bidirectional decoding and cross-code steering, selective ablation and rescue, and B/I ADD prefix sensitivity.
- T4 · FALSE_BEDROCK_SUSPECT for universal h23 timing, digit-only takeover, universal necessity or rescue, and the middle-operand-only explanation.
- T4 · OPEN_BOUNDARY for a unique abstract magnitude mediator and the causal path from prefix opposition through h23.
