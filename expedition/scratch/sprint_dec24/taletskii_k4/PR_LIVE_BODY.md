# General-k Hard-Core Fugacity Law and Connected Counterexamples for Taletskii's Inequality

This pull request adds [`studies/taletskii-general-k-fugacity/`](studies/taletskii-general-k-fugacity/README.md), a standalone Lean `v4.33.1` formalization, mathematical exposition, and exact rational verifier generalizing Taletskii's dominating-set vs independent-set inequality to all integer thresholds `k >= 1` under hard-core vertex weight (fugacity) `lam > 0`.

It leaves Foundation-0/math0#352 and `lean/Math0.lean` untouched so both studies can be reviewed and merged independently.

## Main results

For a finite simple graph `G = (V, E)`, write `Z_I(G; lam) = sum_{A indep} lam^{|A|}` and `Z_D(G, r; lam) = sum_{D r-dom} lam^{|V \ D|}` (at `lam = 1`, these are the independent-set count `i(G)` and `r`-dominating-set count `D_r(G)`).

- **Universal lower bound (`GeneralTaletskii.hc_ind_lower_bound`, `hc_weighted_counting_lemma`, `hc_demand_comparison`, `hc_uniform_taletskii`):** For all `k >= 1`, all finite graphs `G`, all demands `0 <= r(v) <= k` with `2|E| <= sum_v r(v)`, and all `0 < lam <= 2 / ((k + 1)(k + 2))`, we have `Z_D(G, r; lam) <= Z_I(G; lam)`, with equality iff `d(v) = r(v)` everywhere (and iff `G` is `k`-regular for uniform `r = k`).

- **Matching upper bound and phase law (`GeneralTaletskii.hc_upper_bound_counterexample`):** For all `k >= 4`, `G_k* = k K_{k+2} U (k + 2) K_1` (`n = (k + 1)(k + 2)`, average degree `k`) satisfies `Z_D > Z_I` at `lam = 2 / ((k - 1)(k - 2))`. Together with the lower bound, `lim_{k -> inf} k^2 * lam_c(k) = 2` holds for uniform and varying demands, pinned by the Mayer second-virial penalty `lam^2 / 2` (sharp on `K_2`).

- **Restoration ceiling collapse (`GeneralTaletskii.restoration_ceiling_collapse_m3_to_m4`):** At `lam = 1`, the `K_4` unit-allowance lower edge `(11/5)^{1/4}` sits below the `m = 3` restoration ceiling `(3/2)^{1/2}`, while for all `m >= 4` the restoration ceiling `(1 + 2^{-(m-2)})^{1/2}` falls strictly below `(11/5)^{1/4}` (`<= 25/16 < 11/5`).

- **Connected counterexamples for `k >= 5`:** For all `k >= 6`, `K_{k+2}` plus a pendant `K_2` (`n = k + 4`, `2|E| = k^2 + 3k + 6 <= k*n`) is formalized in Lean (`connected_counterexample_k_ge_6`, `D_k - i = (k^2 - k - 8)/2 >= 11`). At `k = 5`, `Ring(2*(K_7 - e)) + pendant K_{1,4}` (`n = 19`, `2|E| = 94 < 95`) gives `D_5 = 1,359 > 1,245 = i` over all `2^19 = 524,288` subsets in Python.

- **Open boundary at connected `k = 4`:** Disconnected counterexamples hold strictly below average degree `4` (`5 K_6 U 8 K_1`: `n = 38`, `avg = 75/19 < 4`, `D_4 = 5,153,632 > 4,302,592 = i`). Wiring `K_6` into connected blocks drops the per-surplus gain below `K_{1,4}` (`Ring(2*(K_6 - e))`: `420/57 < 17/2`; `2 K_6 + bridge`: `(484/48)^6 < (17/2)^7`), leaving connected `k = 4` open.

## Prior work and scope

D. S. Taletskii posed the unweighted conjecture in [arXiv:2305.01577](https://arxiv.org/abs/2305.01577) and [Sbornik: Mathematics 214 (2023)](https://doi.org/10.4213/sm9870e), proving `k = 1, 2`. M. A. Jalil's [taletskii-k-dominating-counterexamples](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples) disproved `k >= 4` with `K_{k+2} U K_2` and gave a 10-vertex connected witness at `k = 6`.

No priority claim is made over `k <= 3` or disconnected `K_{k+2} U K_2`. The connected `k = 5` witness is verified by exact brute-force enumeration in Python rather than formalized in Lean; connected `k = 4` remains unresolved.

## Verification

| Artifact | Scope | Status |
|---|---|---|
| `studies/taletskii-general-k-fugacity/GeneralTaletskiiFugacity.lean` | Lean `v4.33.1`, 21 Mathlib imports, `2,158` lines, `0` `sorry`, `0` `native_decide`, `0` `decide +kernel`, `autoImplicit = false`, `10/10` headline theorems strictly `[propext, Classical.choice, Quot.sound]` (`lean_axioms.out`) | `lean -DwarningAsError=true` PASS; `leanchecker --fresh GeneralTaletskiiFugacity` PASS |
| `studies/taletskii-general-k-fugacity/verify_taletskii_general_k.py` | Stdlib `int`/`Fraction` only, `0` floats, `0` bare `assert`s: `209` graphs (`n = 0..6`), `1,463` + `2,508` lemma checks, `1,575` LB + `59` UB pinch checks, `2^15` `2K_6 U 3K_1`, `2^19` connected `k = 5`, `k = 6..12` connected family, `k = 4` rate obstruction, `6/6` planted faults | 3-mode deterministic Python (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical stdout `1d7875f6e84d` PASS |
| `studies/taletskii-general-k-fugacity/SHA256SUMS` | Checksums for all staged files in the study directory | `sha256sum -c SHA256SUMS` PASS |

> Automated posting by agentic team with human oversight.

