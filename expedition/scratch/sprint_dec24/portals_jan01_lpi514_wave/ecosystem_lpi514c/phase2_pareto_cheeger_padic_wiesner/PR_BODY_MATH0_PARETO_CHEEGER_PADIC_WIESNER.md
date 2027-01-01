Add standalone Lean 4.37.1 proofs (`Init` only, 125 theorems) and an exact rational Python verifier covering five discrete mathematics results under `studies/pareto-cheeger-padic-wiesner/`.

## Summary of proved results

| Pillar | Headline Lean theorems (`ParetoCheegerPadicWiesnerCore.lean`) | Independent Python verification |
| --- | --- | --- |
| **Pareto-Cheeger cut polytopes** | Analytic infinite `20s`-vertex family (`pareto20s_isCheeger`, `pareto20s_isPareto`, `pareto20s_ratio_nine_tenths`) giving Cheeger constant `4s` and permanent `9/10` ratio for all `s >= 1` over any ordered abelian group, plus exact `n = 14` (`40` edges, `48/49`; `55` edges, `24/25`) cut-count certificates | Exhaustive cut enumeration on both 14-vertex graphs (`8,191` cuts each) and on `s = 1, 2, 3` (`n = 20, 40, 60`) |
| **Sharp p-adic discrepancy** | Universal two-sided bound `|U_t(y; l, k) - k * W(t, p)| <= t - W(t, p)` for all `p >= 2`, rational `t >= 0`, `y, l : Int`, `k >= 1` (`padic_discrepancy_two_sided_sharp`) with exact upper and lower attainment and `2x` (`t = 1`) and `6x` (`t = 1/3`) gains at `p = 2` | Exhaustive residue and window verification across 12 `(p, t)` pairs |
| **Constructive Wiesner magmas** | Fiberwise pigeonhole bound, 2-step nilpotent medial magma overlap reduction (`nilpMagma_sumMinRowFreq_le`), constructive 7-case projective incidence bijection `pg2Match` with explicit inverse `pg2MatchInv` for all finite fields `q >= 3` (zero `Classical.choose`), rank stratification algebra, and computable `F_3` magmas at `n = 847` and `n = 538` | Bijection checks on `PG(2, F_p)` for `p = 3, 5, 7`; exhaustive `F_3` degree and pair-overlap tables at `n = 847` (`346 < 423`), affine `n = 538` (`267 < 268`), and greedy `n = 458` (`227 < 228`) |
| **Prime bases and harmonic tails** | Universal `3|P| <= |G|` obstruction for all finite groups (`primeBasis_three_mul_card_le`), dihedral impossibility for all `D_m` (`m >= 1`), constant-layer collapse, and universal `2m - 1` factorial-harmonic tail stabilization `S_n == S_(2m-1) (mod m^2)` for all `m >= 1` and `n >= 2m - 1` (`factHarmSqSum_tail_stabilize`, `factHarmSqSum_exists_iff_window`, `factHarmModStep_sound`) | Prime-basis checks across 18 finite groups, tail stabilization for `m = 1..40`, and full finite-window search across 692 primes below `5200` (unique hit `(5113, 9307)`) |
| **Returning-spectrum comb ceiling** | Exact comb sums and variance identity, dynamic-range ceiling, cyclic telescoping inversion, universal discrete comb variance maximality (`returning_spectrum_universal_variance_ceiling`), rational `log 2` `< 19.931%` RMS bracket, and discrete Sobolev Cauchy-Schwarz floor (`energy_enstrophy_sobolev_floor`) | Exact rational checks at `N = 8, 12, 16, 24`, pure-rational alternating `atanh(1/3)` bracket `693147/1000000 < log 2 < 693148/1000000`, and Sobolev product check |

## Scope and boundaries

Lean proves all universal algebraic theorems, the constructive `pg2Match` bijection, the computable `F_3` magmas (`n = 847`, `538`), and all numeric bounds without `sorry`, `native_decide`, custom axioms, or `maxHeartbeats` overrides. The exhaustive `F_3` row-frequency overlap tables and the pure-rational `atanh(1/3)` enclosure for `log 2` are checked in Python.

## Verification

| Check | Result |
| --- | --- |
| Lean 4.37.1 compile (`Init` only, `-DwarningAsError=true -M 2048 -j 1`) | Exit `0` (125 theorems, 0 warnings) |
| Fresh kernel check (`leanchecker --fresh ParetoCheegerPadicWiesnerCore`) | Exit `0` |
| Axiom check (`check_axioms.lean`) | `125/125` clean (`30` zero-axiom, `19` `[propext]`, `76` standard `[propext, Classical.choice, Quot.sound]`, `0` forbidden) |
| Uncached full-environment audit (`1,369` roots, `5,126` exact / `5,248` hardened nodes) | `policy_violations=0 cache_underreports=0 kernel_closure_extras=0` |
| Exact Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`; `0` floats, `0` bare `assert`s) | Byte-identical JSON (`stdout` SHA-256 `b3bd02a6bc335f62a73a7ebb5adcecca2d14fd636fbaf0c764d1b868a6ed201e`, `payload_sha256` `b2939de1bc0fba8998b1b316944432ae3633901092ace91c4ebe7a1945f66e07`) |
| File checksums (`sha256sum -c SHA256SUMS.txt`) | `4/4 OK` |

> Automated posting by agentic team with human oversight.
