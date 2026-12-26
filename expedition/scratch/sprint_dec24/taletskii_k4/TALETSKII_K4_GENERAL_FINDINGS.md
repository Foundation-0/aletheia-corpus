# Taletskii k = 4 and General-k Hard-Core Fugacity Frontier Findings

- **Status:** CPU-only (`0` GPU), `GeneralTaletskiiFugacity.lean` (`Lean v4.33.1` + Mathlib, `10/10` headline theorems strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`, `0` `decide +kernel`, `lean -DwarningAsError=true` `12.65s` `0` err/warn, `leanchecker --fresh` `110.89s` PASS), `verify_taletskii_general_k.py` (`7/7` suites + `6/6` planted faults, `3x R4` stdout `1d7875f6e84d`, `0` bare asserts/floats).

## 1. Prior-Art Baseline (`N0`, Zero Novelty Claimed)
- Taletskii (Sbornik 214, 2023; arXiv:2305.01577): `D_k <= i` (equality iff `k`-regular) for `k = 1, 2`; `D_4 < i` for outerplanar graphs.
- Jalil (`taletskii-k-dominating-counterexamples`): disconnected `K_{k+2} U K_2` disproves all `k >= 4` at `lam = 1`; single connected `K_8` + 2 leaves (`n=10, D_6=37 > 33=i`) at `k = 6`; `k = 3` and connected `k = 4, 5` left open.
- `Foundation-0/math0#352`: proved `k = 3` and `0 <= r <= 3` via `t = 11/9`, plus Python-only finite fugacity certificates at `m=4` (`lam=13/100`) and `m=5` (`lam=1/50`).

## 2. General-k Hard-Core Fugacity Law (Lean-Verified `N1/N2` Candidate)
- **Universal Independence Lower Bound (`hc_ind_lower_bound`):** For ALL finite simple graphs `G[S]` and ALL `lam >= 0`, `Z_I(G, S; lam) >= (1 + lam)^|S| * (1 + lam^2/(2(1+lam)))^{-2|E|}`, proved in 3 lines via min-degree deletion and Bernoulli `(1 - lam/(1+lam))^d >= 1 - d*lam/(1+lam)` (constant `2` is asymptotically sharp on `K_2`).
- **Universal General-k Weighted Counting Lemma & Comparison (`hc_weighted_counting_lemma`, `hc_demand_bound`, `hc_demand_comparison`, `hc_uniform_taletskii`, `hc_k_dependent_set_bound`):** Setting `t = (1 + lam^2/(2(1+lam)))^{k+1}`, for ALL `k >= 1`, ALL `0 <= r(v) <= k`, and ALL `0 < lam <= 2 / ((k+1)(k+2))`: `t^{sum r} Z_D(G, r; lam) <= t^{2|E|} Z_I(G; lam)` (strictly when any `d(v) < r(v)`), yielding `Z_D <= Z_I` with equality iff `d(v) = r(v)` everywhere whenever `2|E| <= sum r(v)`. Needs only `c_x = 0` deletion or the all-`c >= 1` base (zero allowance-1 branching).
- **Matching Universal Upper Bound (`hc_upper_bound_counterexample`):** For ALL `k >= 4`, `G_k* = k K_{k+2} U (k+2) K_1` (`n = (k+1)(k+2)`, exact `2|E| = k*n`) strictly violates `Z_D <= Z_I` at `lam = 2 / ((k-1)(k-2))` (verified in Lean for all `k >= 4` and brute-force `2^15` on `2K_6 U 3K_1` at `lam = 1/3`: `196/9 > 64/3`).
- **Exact Sharp Asymptotic Phase Law:** For EVERY `k >= 4`, `2 / ((k+1)(k+2)) <= lam_c^{var}(k) <= lam_c^{unif}(k) <= 2 / ((k-1)(k-2))`, pinning `lim_{k -> inf} k^2 * lam_c^{var}(k) = lim_{k -> inf} k^2 * lam_c^{unif}(k) = 2`.

## 3. Exact Structural Jump `k = 3 -> k = 4` (`lam = 1`, `restoration_ceiling_collapse_m3_to_m4`)
- At `lam = 1`, the allowance-1 quartic `P_{2,0}(t) = 4t^4 - 3t^3 - 2t - 1 = 0` (`r_{2,0} ~ 1.221912`) and `K_4` unit-allowance floor `(11/5)^{1/4} ~ 1.217883` are constant for all `m >= 2`.
- Meanwhile the restoration ceiling `t_hi(m) = (1 + 2^{-(m-2)})^{1/2}` (binding at `j = m - 2`) crosses `(11/5)^{1/4}` sharply between `m = 3` (`(3/2)^2 = 9/4 > 11/5`, window `+0.002833`) and `m = 4` (`(5/4)^2 = 25/16 < 11/5`, negative window `-0.103878`), staying `<= 25/16 < 11/5` for all `m >= 4`.
- At `k = 4`, disconnected failures occur strictly below average degree `4`: `5K_6 U 8K_1` (`n = 38`, `avg = 75/19 < 4`, `D_4 = 5,153,632 > 4,302,592 = i`).

## 4. Connected Counterexamples (`k >= 5` Settled; Connected `k = 4` Open Obstruction)
- **All `k >= 6` Connected (`connectedCliquePendant_connected`, `connected_counterexample_k_ge_6`):** `K_{k+2}` + pendant `K_2` (`n = k + 4`, diameter `<= 3`, `2|E| = k^2 + 3k + 6 <= k*n`, `D_k = (k^2 + 5k + 8)/2 > 3k + 8 = i`, gap `(k^2 - k - 8)/2 >= 11`, beating Jalil's `k = 6` gap `+4` with `+11` on `10` vertices).
- **Explicit Connected `k = 5` (`n = 19`, `verify_taletskii_general_k.py` Suite 4):** 2-block 6-regular ring `Ring(2*(K_7 - e))` + pendant `K_{1,4}` (`n = 19, m = 47, 2|E| = 94 < 95 = 5*19`, exact `2^19 = 524,288` brute force: `D_5 = 1,359 > 1,245 = i`, gap `+114`).
- **Connected `k = 4` Open Rate Obstruction (Suite 6):** Isolated `K_6` beats connected `K_{1,4}` (`(22/7)^2 > 17/2`), yet every connected 5-regular / bridged `K_6` surplus block drops strictly below connected deficit gadgets (`Ring(2*(K_6 - e))`: `420/57 < 17/2`; `2K_6 + bridge`: `(484/48)^6 < (17/2)^7`; caterpillar `1.1988`). Whether any non-modular connected graph violates `D_4 <= i` at `avg <= 4` remains cleanly open (external `qwen4-max` timed out at `180s` without producing a valid witness; exact brute force corrected a draft double-count on `2K_6 + bridge`).
