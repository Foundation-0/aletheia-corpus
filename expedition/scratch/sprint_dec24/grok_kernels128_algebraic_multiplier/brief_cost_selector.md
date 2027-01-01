# Worker: k128-cost-selector (Swarm AG — Experiment 2: Cost-Model Representation Selector & Real Workloads)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi494_weft104_bayt43_kernels103_128/raw_t0/kernels_128_body.md` FIRST!

## Your Mission (Experiment 2 of `kernels#128`)
1. Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_kernels128_algebraic_multiplier/arithmetic_cost_selector.py` (deterministic, R4 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, <15s):
   - **Analytical + Empirical Cost Model** taking a workload specification `(algebra, N, K, M, target_bits, reuse_steps, signed, device_profile)` and automatically choosing:
     - Representation (`real_fp64`, `real_int8`, `packed_algebra_fp64`, `karatsuba_exact`, `split_int8_rns`, `zorn_mod256`, `wide_rns_64/128/180/256`),
     - Minimal exact modulus pool (accounting for exact accumulator ceiling $N \cdot d \cdot B_{\max}^2 < 2^{31}$ or $2^{53}$),
     - Packing strategy (cold one-shot vs amortized persistent pack).
   - **Explicit Negative Control (`R` ordinary real arithmetic):** Prove the selector routes ordinary real arithmetic to standard real GEMM (`FP64`/`INT8`) and identifies exact crossover thresholds $(N^*, \text{bits}^*, \text{reuse}^*)$ where algebraic split-RNS DOES vs DOES NOT beat the strongest fixed baseline!
   - Evaluate automatic selection vs EVERY best fixed representation across a grid of 40+ workloads (reporting exact win/loss/tie counts and regret!).
2. **Two Concrete End-to-End Demonstrations (Matched Output Semantics & Bit-Exact Verification!):**
   - **Workload 1 (Scientific Exact Linear Algebra):** Exact certified Schur-complement / Gram block update $S = D - C A^{-1} B$ over exact integers/rationals (connecting directly to `kernels#126` & Buckmaster-style exact certificates) at `64/128/180`-bit precision — compare naive multiprecision vs exact split-FP64 vs selector-chosen RNS!
   - **Workload 2 (Geometric / Spinor Neural Layer):** Small structured `Cl(0,6)` ($\mathrm{Spin}(6)$) and Hurwitz quaternion linear layer (`y = W x + b`, batch of tokens, matched bit-exact semantics!) — strictly distinguish faster structured layer execution from ANY claim about model quality or general transformer throughput (explicitly noting zero model training claimed!).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_kernels128_algebraic_multiplier/KERNELS_128_DECISION_REPORT.md` with comparison tables (including negative results!) and a concise decision: **what wins, by how much, at which dimensions and precisions, and what prevents extrapolation**!
