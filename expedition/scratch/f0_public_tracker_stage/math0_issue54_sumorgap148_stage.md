# Staged Public Tracker Draft — `Foundation-0/math0#54` (`SumOrGap154Tighten.lean`, `|P|+|Q| = 148 < 154`, `q = 149 < 157`)

> **HOLD / PRIVACY GATE:** Do NOT post to public `Foundation-0/math0#54` until `studies/f0-pure-math-frontier/strike1_sum_or_gap/` clears independent blinded audit (`0 P0 | 0 P1`).

---

## Draft Comment for `Foundation-0/math0#54` (Post-Blinded-Audit Only)

Tightened the Find et al. (`arXiv:1304.0513`) Question 1 wire-overhead witness below `154` and lowered the minimal projective-plane prime crossover below `157`, proved end-to-end in Pure-`Init` Lean 4.36.0 (`SumOrGap154Tighten.lean`, `306/306` public theorems, literal empty axiom footprint `[]`, `leanchecker --fresh` passing, zero Mathlib):

- **New 24-rectangle disjoint partition of `watsonB ⊗ watsonB`:** achieves `|P| = 63`, `|Q| = 85`, `|P| + |Q| = 148` (strictly below the `154` clean-room partition by `6` wires per `N` and below the `157` reference by `9` wires per `N`), certified across all `625` cells (`225` ones covered once, `400` zeros untouched, `0` overlaps) alongside an axiom-free score-`643` proof of `rank_SUM(watsonB) = 5`, universal `PG(2, p)` incidence and `K_{2,2}`-freeness, and the constructive cylinder-cut lower bound directly on `SumCircuit`.
- **Minimal prime crossover reduced from `q = 157` (`N = 24,807`) to `q = 149` (`N = 22,351`, `5 N = 111,755`):** because `148 = 4 × 37` is not a prime power and `149` is prime, the strict separation holds universally for every prime `q ≥ 148` with certified `q = 149` wire bounds `83,771,548 < 83,816,250` (unequal gap `44,702 = 2 N_149`, ratio `1874/1875`) and `1,872,377,869,348 < 1,873,377,003,750` (equal-size gap `999,134,402 = 2 N_149^2`).
- **Enlarged `q = 157` separation (`10x` reference gap):** at `q = 157` (`N = 24,807`), the upper bound drops to `97,739,580 < 97,987,650` (unequal gap `248,070 = 10 N_157`; equal-size gap `6,153,872,490 = 10 N_157^2`, ratio `394/395`).
