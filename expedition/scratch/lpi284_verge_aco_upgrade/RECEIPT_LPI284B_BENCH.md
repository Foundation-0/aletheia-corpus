# RECEIPT LPI-284B-R2 | Verge-ACO benchmark
**Verdict: PARTIAL.** Full Verge-ACO beats all 5 baselines on S1-S3 (Holm p <= 0.003), but a simple non-ACO orbit enumeration matches or beats it whenever keys are sound.
20 seeds, equal budgets, exact 2^20 sign-flip p, Holm family of 50. Cells: median evals [solved/runs].

| Solver | S1 DAG | S2 LDL^T | S3 RREF | S4a scrambled | S4b hub-success |
|---|---|---|---|---|---|
| random_null | 715.5 [32/60] | 275.5 [11/20] | 252 [9/20] | 731 [45/80] | 19 [60/60] |
| verge_greedy_retry | 828 [60/60] | 302.5 [20/20] | 214 [20/20] | 420 [80/80] | 18 [60/60] |
| aco_scalar_mmas | 593.5 [46/60] | 267.5 [13/20] | 230 [12/20] | 695.5 [51/80] | 19 [60/60] |
| aco_hcf_acs | 457 [50/60] | 206 [18/20] | 230.5 [11/20] | 694 [50/80] | 19 [60/60] |
| aco_physarum_flow | 828 [0/60] | 322 [0/20] | 252 [2/20] | 796.5 [26/80] | 18 [60/60] |
| verge_aco_no_antipher | 120 [60/60] | 322 [3/20] | 229.5 [12/20] | 686.5 [49/80] | 24.5 [60/60] |
| verge_aco_no_leverage | 128 [60/60] | 80.5 [20/20] | 49 [20/20] | 667 [52/80] | 19 [60/60] |
| verge_aco_full | 49.5 [60/60] | 125.5 [20/20] | 44 [20/20] | 670.5 [46/80] | 22 [60/60] |
| *ref_orbit_tabu (unranked)* | 46 [60/60] | 79.5 [20/20] | 35.5 [20/20] | 874 [2/80] | 19 [60/60] |

- **SURVIVES_HOLM:** orbit_antipheromone (S1, S2, S3, S4b); leverage_electrical_flow (S1 only); hcf_mirror_ascent (S1 only).
- **DECORATIVE_KILL:** acs_local_evap (all suites); leverage on S3; HCF on S3 and S4b; all four operators on S4a.
- **DESTRUCTIVE_INTERFERENCE: YES.** Leverage on S2 (p=1.7e-4) and S4b (p=0.003); HCF on S2 (p=0.044, borderline).
- **Firewall:** soundness gate, no efficiency tag; all solved runs replayed, all self-test tampers rejected (941 checks).
- **Theorem 1:** 12/12 means agree with theory (400 replicates each, |z| <= 1.56). **S2 caveat:** Rayleigh-first solves 80/80 layers in 1 eval.
- `verge_aco_proto.py` sha256 `6f916bec38ef91d3c16c0a4f6362e8209d43ea285bf34a42f66d152586be8819`
- `bench_verge_aco_obstructions.py` sha256 `02ec190f4d263272a66cb7445cd30da1cb98cecc67d850adccf4b6f1f94280cc`
- **R4 PASS**, stdout identical under `-I -B`, `-I -O -B`, `-I -B -W error`; zero bare asserts:
  proto `1de93e0b0e2d5b78d08b02d21ff546b822cb451a87d038a1a3926d1c8faa3a52`
  bench `a1ed443fb2db3f740f8edbcf7370df9cebad389ddd499a19119019bd813b961d`
