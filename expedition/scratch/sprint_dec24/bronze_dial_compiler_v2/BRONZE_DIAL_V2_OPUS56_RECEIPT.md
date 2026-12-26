# Bronze Dial v2 receipt (claude-opus-5-6, 2026-12-26)

**Outcome: error target met, zero-reversal target missed. Lean file not yet checked.**

- G1 PASS: Law S held-out median error **0.938 %** on 186 probes (Step-0B planner 6.896 %). Worst 6.394 % at N=120 B=6 lag 6.
- G2 FAIL: **2/404** reversals, lag 5 against lag 6 at N=96 and N=120, B=6. Predicted gaps 0.02 % and 0.14 %, measured 3.09 % and 3.23 % the other way.
- G3 FAIL: 843-kernel sweep median 2.354 % (limit 2 %), 0/829 reversals. Full-drain batches cause it.
- Closed-form Law T (secondary, 3 constants): 0.706 % and 0/384, but it ties 6 pairs that differ by 3 to 7 %. Fails on full-drain batches.
- Leave one N out: 0.954 % median. Permutation nulls: best of 2,000 is 24.1 %, p = 0.0005.
- The holdout was unused in fitting but not blind: its raw medians were seen before the law was designed.
- Theorem 1: exact optimum, monotone in B, knee at ceil(L/g) = ceil(322.69/64.15) = 6. Drain is 31.93 bytes/cycle.
- Theorem 2: full warp conflict-free iff odd stride. Even pitch needs one padding word per row or one ALU op per access.
- C++20 header: 1,518/1,518 recorded programs reproduced, 576/576 mutants rejected, sm_86 compile has literal waits only.

**Corrections to the brief**
- 23.096 vs 85.201 is 32-way bank serialization, not XOR issue cost. The XOR runs before the clock starts, and at stride 32 XOR wins.
- B_sat = 6 is a bandwidth-delay product. 512-byte tiles improve up to depth 8, so it is not a six-group queue.
- 3.602x is against full-drain waits. Against naive copies it is 3.123x.

Lean: 0 `sorry`, core only, **never elaborated**. Next: `lean BronzeDialQueueTheorem.lean` on v4.36.0, then check the axiom list.
R4 3/3 modes identical, stdout sha256 `ec5d295041f1090151b0b88f59293a83b301812d04da0b339b4dd5a2f6a79a4e`.
GPU runs 0, `lake build` 0, pushes 0. Details in THEOREM_AND_BENCHMARK_REPORT.md.
