# LPI-284B-R2 | Verge-ACO prototype and 20-seed ablation benchmark

**Verdict: PARTIAL.** `verge_aco_full` beats all five baseline solvers (random, greedy retry and the three canonical ACO arms) on Suites 1-3 after Holm correction. Only orbit anti-pheromone earns its place on all three. Leverage routing helps on the proof-DAG family, does nothing detectable on RREF, and hurts on LDL^T. ACS local evaporation has no detectable effect anywhere. A few-line non-ACO reference that enumerates unrefuted orbit keys (`ref_orbit_tabu`) is never significantly worse than the full solver when the keys are sound, and is significantly better on Suite 2 and on the hub-success check. The gain comes from the symmetry quotient, not from the ants.

## Setup

- 20 paired seeds. One evaluation is one exact oracle call. Every solver gets the same budget per instance: the total number of candidates over all layers. Unsolved runs count at the full budget.
- **S1**: polynomial identity recipes with m = 4, 6, 8. There are m^2 near-proofs in one S_m x S_m orbit, one wrong definition and one correct recipe. The good slot persists between layers half the time.
- **S2**: two Q_MM-style and two Q_WCS-style pencils per seed. A candidate ray fixes r, and it succeeds only if M(r) is PSD by exact LDL^T. Keys are orbits under the computed signed automorphism group.
- **S3**: three 7x9 sparse matrices per seed, each with exactly one 3-column circuit. Keys are Gram matrices up to signed permutation.
- **S4a**: the same geometry as S1 (m = 4, 6), S2 and S3, with verdicts randomly permuted. This makes the orbit keys deliberately unsound.
- **S4b**: S1 geometry with the whole hub orbit correct and the two singletons wrong.
- Test: exact two-sided paired sign-flip over all 2^20 assignments (smallest attainable p = 2/2^20), with Holm over one family of 50 comparisons against `verge_aco_full`. Exact enumeration replaces the sampled B+1 form.
- Parameters were fixed before the first run and not tuned afterwards.

## Median evaluations (IQR) [solved/runs]

| Solver | S1 | S2 | S3 | S4a null | S4b hub |
|---|---|---|---|---|---|
| random_null | 715.5 (689-808) [32/60] | 275.5 (197-322) [11/20] | 252 (168-252) [9/20] | 731 [45/80] | 19 [60/60] |
| verge_greedy_retry | 828 (828-828) [60/60] | 302.5 (298-307) [20/20] | 214 (192-218) [20/20] | 420 [80/80] | 18 [60/60] |
| aco_scalar_mmas | 593.5 (476-649) [46/60] | 267.5 (161-322) [13/20] | 230 (162-252) [12/20] | 695.5 [51/80] | 19 [60/60] |
| aco_hcf_acs | 457 (408-545) [50/60] | 206 (171-277) [18/20] | 230.5 (158-252) [11/20] | 694 [50/80] | 19 [60/60] |
| aco_physarum_flow | 828 (828-828) [0/60] | 322 (322-322) [0/20] | 252 (252-252) [2/20] | 796.5 [26/80] | 18 [60/60] |
| verge_aco_no_antipher | 120 (90-136) [60/60] | 322 (322-322) [3/20] | 229.5 (143-252) [12/20] | 686.5 [49/80] | 24.5 [60/60] |
| verge_aco_no_leverage | 128 (111-147) [60/60] | **80.5** (57-91) [20/20] | 49 (43-76) [20/20] | 667 [52/80] | 19 [60/60] |
| **verge_aco_full** | **49.5** (44-52) [60/60] | 125.5 (113-136) [20/20] | **44** (41-57) [20/20] | 670.5 [46/80] | 22 [60/60] |
| *aux_no_hcf* | 74.5 | 105.5 | 43.5 | 702 | 22 |
| *aux_no_acs* | 50 | 116.5 | 40 | 742 | 23 |
| *ref_orbit_tabu (not ACO)* | 46 | 79.5 | 35.5 | 874 [2/80] | 19 |

Bold marks the best of the eight ranked solvers on S1-S3. Per-instance medians, all 50 p-values and per-seed totals are in `BENCH_RESULTS_LPI284B.json`.

## Operator tags

Each operator is judged by removing it from the full solver. The saving is mean evaluations; positive means the operator helps.

| Operator | S1 | S2 | S3 | S4b hub |
|---|---|---|---|---|
| orbit_antipheromone | +66.0, p=9.5e-5 **SURVIVES_HOLM** | +182.3, p=9.5e-5 **SURVIVES_HOLM** | +149.9, p=2.1e-4 **SURVIVES_HOLM** | +2.6, p=0.0027 **SURVIVES_HOLM** |
| leverage_electrical_flow | +79.7, p=9.5e-5 **SURVIVES_HOLM** | -45.4, p=1.7e-4 **DESTRUCTIVE_INTERFERENCE** | +11.4, p=0.57 DECORATIVE_KILL | -3.0, p=0.0030 **DESTRUCTIVE_INTERFERENCE** |
| hcf_mirror_ascent | +30.1, p=0.0011 **SURVIVES_HOLM** | -17.4, p=0.044 **DESTRUCTIVE_INTERFERENCE** (borderline) | -5.6, p=1 DECORATIVE_KILL | +0.3, p=1 DECORATIVE_KILL |
| acs_local_evap | +1.1, p=1 DECORATIVE_KILL | +1.1, p=1 DECORATIVE_KILL | -6.2, p=0.70 DECORATIVE_KILL | +1.9, p=0.55 DECORATIVE_KILL |

All p-values are Holm-adjusted. On S4a all four operators are DECORATIVE_KILL. That tag means no effect was detected with 20 seeds; it does not prove the effect is zero.

`exact_oracle_firewall` gets no efficiency tag because it saves no evaluations. It is a soundness gate: every solved run replayed through a separate exact checker, and every tampered certificate in the self-test was rejected.

## Controls

- **Scrambled null.** The full solver shows no significant advantage over random (p=1), so the S1-S3 gains are not a harness artefact. It is significantly worse than greedy retry, which samples without replacement. Orbit tabu collapses to 2/80 solved, so a wrong key is far more dangerous for hard exclusion than for clamped repulsion.
- **Hub success.** When the crowded orbit holds the answer, the full solver loses to random, greedy, all three canonical ACO arms, the no-leverage ablation and orbit tabu.
- **Leverage without anti-pheromone** solves only 3/20 on S2, against 11/20 for random. Full support, where the S2 answers sit, has the most sign patterns, and leverage divides that multiplicity away.

## Agreement with Theorem 1

With no positive trail and no slot transfer, 400 replicates per cell match the exact means; |z| is at most 1.56 over 12 cells. The no-leverage means come from the hitting-time formula in the theory verifier.

| m | scalar (theory / observed) | no_anti | no_leverage | full |
|---|---|---|---|---|
| 4 | 72 / 71.15 | 24 / 23.19 | 25.32 / 25.44 | 12.90 / 13.17 |
| 6 | 228 / 231.86 | 48 / 48.51 | 50.37 / 50.53 | 19.79 / 20.15 |
| 8 | 528 / 528.64 | 80 / 78.26 | 83.39 / 84.93 | 26.72 / 26.65 |

## Wall-clock

Routing costs 48-86 us per evaluation for the full solver on S1-S3 against about 1 us for greedy. The oracle costs 147-477 us per call on S1, 434 us on S2 and 78 us on S3. Building an S3 key costs 63 us per candidate, close to the oracle itself. Multiplying these through suggests the full solver saves time on S1 and S2 but **not on S3** (roughly 23 ms against 17 ms for greedy). That is an estimate from per-call averages, not an end-to-end timing.

## Limits

- **S2 does not need search.** Taking the candidate with the largest Rayleigh ratio solves 80/80 layers in one evaluation, and Verge's own multimode loop already converges in one step on its three shipped pencils. S2 tests the search operators; it is not a case for replacing the current loop.
- Instances are synthetic and small, and S1 is the family the theorem was written for. Greedy's sparse-first or cheap-first order is deceptive on S1-S3 by design.
- Every routing graph is source-hub-ports with parallel edges, where the Kirchhoff solve reduces to a closed form (checked against an exact Laplacian solve). Deeper graphs are untested.
- Physarum is one untuned variant with length = 1 + cost, so it locks onto the deceptive cheap edges. Its result does not cover the whole method class.
- Trails are 24-bit fixed-point integers that only order candidates. Certificates use exact `int`/`Fraction` only.

## Recommendation

Add sound orbit keys to Verge first and enumerate unrefuted classes directly. Keep clamped repulsion for cases where key soundness is uncertain. Make leverage routing opt-in for spaces known to have failure hubs, and drop ACS local evaporation.
