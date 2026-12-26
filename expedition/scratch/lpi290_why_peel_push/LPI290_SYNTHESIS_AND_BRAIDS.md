# LPI-290 Synthesis: Five Pilot Why-Peels, Five Portfolio Bridge Pushes, and Cross-Cluster Braids

Date: 2026-12-22
Status: All five clusters (C1-C5) plus PR #310 Corollary 2 ship completed, R4 3-mode verified, and hygiene audited.

## 1. Blinded Adversarial Audit (Cluster 5, `gpt-6.3-astra`)
- Claim 1 (`D_2(G) <= 2 N^2 / k^2` for odd girth >= `2k + 1`): **PASS, N1**. Improves Komlos (1997) section 3 explicit coefficient from `2e ~ 5.4366` down to `2`. Rigor catches: cancel `s_0 > 0` before AM-GM; the pilot's universal half-density remark fails for root twins.
- Claim 2 (weighted rank-3 Spectral Turan `K_4`-free witness): **PASS, provisional N2**. Exact Gram bound `466042/696303 > 2/3`; exact Sturm-isolated 40-digit top-3 spectral ratio `0.6700261238694162651655908747486736620665... > 466042/696303 > 2/3`. All 330 four-sets checked (`omega = 3`), 3/3 tampers rejected.
- Artifacts: `c5_blinded_audit/AUDIT_REPORT_CLAIMS12.md` (`30c618fe0e4f`), `c5_blinded_audit/independent_audit_claims12.py` (`b3db3e768e0e`), R4 stdout `c736b6e10423`. Read-only snapshot cleaned post-verdict.

## 2. Cluster 1: Odd-Girth Constants, Cut-System Redundancy, Erdos #23, and Sparse Halves (`gpt-6.3-astra`, compliant handoff)
- **Pilot #1 (Uniform odd-girth constant C < 2):** Pair-reversal T4 argument proves strictly better uniform bound `D_2(G) <= (1152/577) N^2 / k^2 < 2 N^2 / k^2` (all 18 rational LPs checked), and weaker base gives `D_2(G) <= 2 N^2 / (k + 4/5)^2`.
- **Bridge #1 (Affine ball rows on `k=5` / 4-colour wall):** Parity decomposition proves ball-row redundancy in the closed cut system (461 orbits, 12 rows, reversed controls rejected). Reduced `C_14` fibre reaches `1/98` (extra cut gives `5/686`). Five-colour `1/121` independently re-verified (1,359 orbits, 190 tight, 234 pivots, 10 mutations rejected).
- **Pilot #4 (Erdos #23 6-point probe, 1,031 orbits):** Exact Clebsch witness (`3/64 = 0.046875`) blocks `1/22` and `2/47` (unrestricted `2/51` rejected). Exact unlock: add the labelled price-variance equality to exclude the Clebsch mixture before raising point count.
- **Pilot #5 + Bridge #2 (Odd-girth-7 sparse halves vs bipartite deletion):** Cycle quotient (75 tight of 246 tuples); zero violations in 384 weighted/uniform tests through 14 vertices (max `1/98`); 5-point padded LP bracketed in `[2/75, 1/32]` (fails `1/60`); exact T4 volume correction shows an isolated vertex defeats naive transfer.
- Artifacts: `c1_odd_girth/WHY_PEEL_ODD_GIRTH_CLUSTER.md` (`cf6d780b7a5c`), `verify_cluster1_exact.py` (`3454d0596db3`), `check_sym.c` (`3906a2807052`), R4 stdout `ff6d30a03e59`.

## 3. Cluster 2: Weighted Spectral Turan and Verge Copositivity Bridge (`pure claude-opus-5-6`, 30 turns, 0 fallbacks)
- **Pilot #2 pushed to `n_min <= 9` and higher `omega`:**
  - `omega = 3`: minimal order drops from `11` to `9` (`194766224/292146085` in Lean; `21153253411616/31727930590809 = 0.666708 > 2/3`). Best `n = 10` ratio rises to `6760457467824/10084301791405 = 0.670394` (compact `30027/44911` in Lean). `n <= 5` ruled out by proof; `n = 6..8` float sweep only.
  - Higher cliques broken using only rank-3 vectors in `Z^3`: `omega = 4` (`n=13`: `3596541599306/4782870540603`; `n=14` compact `28133/37472` in Lean, best `0.753430 > 3/4`), `omega = 5` (`n=16`: `37689169582086/47050731899815 > 4/5`), `omega = 6` (`n=22`: `160532286465298/192299638823703 > 5/6`).
- **T4 Mechanism (`DNN \ CP` separation):** A 9-vertex witness (`7036373351803/10554494680733 > 2/3`) has ALL Gram entries strictly positive, proving it is doubly nonnegative but not completely positive. In `R^2`, every pairwise-acute configuration rotates into the positive quadrant (`DNN = CP`), forcing the bound; in `R^3`, `DNN != CP` breaks it.
- **Unweighted kill gate:** Did not fire (no vertex-weighted counterexample found to Elphick-Linz-Wocjan; no proof of safety).
- **Bridge #4 (Verge copositivity adapter):** Admits `omega = 3` in 124 evaluations and `omega = 4` in 13,249 evaluations; rank-2 control max is exact `1/2`; 6/6 tampers rejected (4 sibling Verge modules stood in locally, ready to wire into live `Foundation-0/verge`).
- **Lean 4.37.1:** `WeightedSpectralTuranCounterexample.lean` (`ef20920e7d6f`), 15 theorems, `rc=0`, `0 sorry`, `0 axioms []`.
- Artifacts: `c2_spectral_turan_verge/WHY_PEEL_SPECTRAL_TURAN_VERGE.md` (`9ecd7b1a0ca4`), `bridge4_verge_copositivity.py` (`36727f93b73b`), `verify_cluster2_exact.py` (`41cd2d68d6a7`), R4 stdout `d410ba462502`.

## 4. Cluster 3: Maxwell 3-Charge Simple-Caustic Proof and 3D Continuum Moment Diagram (`gpt-6.3-astra`)
- **Pilot #3 (Maxwell 3 positive charges `6 -> 4`):** Full proof of the simple-caustic lemma: for every nondegenerate triangle, the feasible disk `M` is strictly convex and its charge boundary has three ordinary cusps, zero regular inflections, and zero self-intersections, fixing the sharp equilibrium maximum at 4. Interval-certified boxes isolate all three contacts at 259 rational heights plus equilateral `sqrt(3)` (pitch height `2 y_*`), with uniform tail certification for `0 <= l <= 10^{-13}` and reflected-pair limits `(49/1536, 5/12)` (`h^2 -> 0`) and `(13/153, sqrt(98/153))` (`1/h -> 0`).
- **Bridge #3 (`point-charges` x `continuum`):** For `(E, F) = (e_2(S), e_3(S))` with `tr(S) = 1`, `det(3S - I) = 27F - 9E + 2`, singular segment `F = (9E - 2)/27` on `2/9 <= E <= 1/3`, and sharp feasible envelope `max(0, 1 - 3r^2 - 2r^3) <= 27F <= 1 - 3r^2 + 2r^3` (`r = sqrt(1 - 3E)`). Regular tetrahedron `(1, 1, 1, q)` gives exact equilibrium counts `5 / 1 / 3` (`0 < q < 1`, `q = 1`, `q > 1`) with sole zero-Hessian transition at `1/4` altitude. Five-charge `R^3` mirror covers prove `24 / 24 / 18` (all exceeding `16 = (n - 1)^2`).
- Artifacts: `c3_maxwell_continuum/SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` (`37345b93d41d`), `verify_cluster3_maxwell_continuum.py` (`9d126ed7513c`), R4 stdout `eca17849a63c`, 8/8 negative controls rejected.

## 5. Cluster 4: Union-Closed 3-Set Fibres and Pricing-Oracle Verge Ablation (`pure claude-opus-5-6`, 43 turns, 0 fallbacks)
- **All 12 three-3-set types solved exactly:** 7 reach `1/2` (all previously known, `N0`); 5 fall strictly below `1/2` with sharp extremal values (`N1` candidates; closest prior work: Pulaj, arXiv:1903.02317):
  - `123,124,456` = `278/559` via `(1112m + 37)/(2236m + 71)`
  - `123,456,367` = `233/469` via `(3728m + 70)/(7504m + 136)`
  - `123,124,567` = `27/55` (product fibre)
  - `123,145,678` = `23/47` (product fibre)
  - `123,456,789` = `4/9` (product fibre)
- **All 66 four-3-set types classified:** 56 at `1/2`, 10 strictly below `1/2`, including new connected values `123,234,456,678` = `2171/4345` and `123,456,678,389` = `1093/2189`.
- **Bridge #5 (Fibre-pricing oracle x Verge ablation):** On `123,145 = 23/47`, pricing generates `3` of `808,154` fibres (`269,385x` fewer, `~700x` speedup); on `123,124 = 27/55`, `3` of `2,216` (`739x` fewer). Retention ablation honestly isolates the mechanism: generated fibres and branch-and-bound nodes are identical with or without retention; retention only shrinks the master pool (`7 -> 4`), while the branch-and-bound pricing oracle supplies the speedup.
- **Lean 4.37.1:** 4 files (`UnionClosedTriples{Bounds,6A,6B,6C}.lean`), `rc=0`, `0 sorry`, standard axioms only, covering both controls, `278/559`, and 6 of 7 winners.
- Artifacts: `c4_union_closed_verge/WHY_PEEL_UNION_CLOSED_BRIDGE5.md` (`9a8cb934947a`), `bridge5_fibre_pricing.py` (`eee259a5155c`), `verify_cluster4_union_closed.py` (`8dca564f64bd`), R4 stdout `34a4097d0c9a` (`1,782,918` checks, 13 tampers rejected).

## 6. PR #310 Corollary 2 Ship & Bonus Square-Root Upgrade (`gpt-6.3-astra`)
- Audited and shipped Corollary 2 (`ed(G) <= K_n eps^{1/3} N^2`, `K_7 = 864`, `K_9 = 2250`) to `Foundation-0/math0` PR #310 (`433237f5e94cfcf996dc2a7d099ee195a2684ce3`), updated all 4 report sites, verified 9/9 runs + 57/57 tampers, and posted Option 1 reply (`#issuecomment-7952427021`).
- Bonus derivation recorded in `RECEIPT_PR310_SHIP.md`: using Chebyshev deletion solely to locate a shortest `n`-cycle and then counting missing degrees in the original graph `G` via Cauchy-Schwarz strengthens edit-distance stability from `O(eps^{1/3} N^2)` to `O(eps^{1/2} N^2)` (`ed(G) <= [n(n+1) + (n+2)/2] n sqrt(2 M eps) N^2`), ready for independent audit and follow-up PR.

## 7. Cross-Cluster Braids (SOP-22b) & Immediate Next PRs
- **Braid A (`C2` `DNN \ CP` x `C3` 3D Trace-1 Gram Moment Cone):** Both the Spectral Turan breakdown in `R^3` (`C2`) and the 3D electrostatic equilibrium envelope (`C3`) are governed by the same rank-3 PSD Gram moment cone `(e_2(S), e_3(S))` with cubic discriminant `27F = 1 - 3r^2 +- 2r^3`. Mapping `C2`'s extremal `Z^3` witnesses onto `C3`'s exact `(E, F)` diagram tests whether the `omega = 3..6` suprema sit on the cubic boundary.
- **Braid B (`C4` Branch-and-Bound Pricing Oracle x `C1` Flag/Cut LP & Clebsch `3/64` Wall):** Pairing `C4`'s exact column-generation oracle (`269,385x` fibre reduction) with `C1`'s identified labelled price-variance equality attacks the Erdos #23 6-point Clebsch mixture (`3/64`) without LP blow-up.
- **Braid C (`C2` Verge Copositivity Adapter + `C4` Verge Retention Ablation -> `Foundation-0/verge`):** Wire `bridge4_verge_copositivity.py` against live Verge modules (replacing the 4 local stubs) and add a first-class exact-pricing-oracle hook alongside archive retention.
- **High-EV Public PR Queue:**
  1. `Foundation-0/math0`: Uniform `D_2(G) <= (1152/577) N^2/k^2` + `2/(k+4/5)^2` (`C1`) + `O(eps^{1/2} N^2)` stability upgrade (post-audit) + `WeightedSpectralTuranCounterexample.lean` (`C2`, 15 zero-axiom theorems) + All-12/66 Union-Closed 3-set exact classification & 4 Lean files (`C4`).
  2. `Foundation-0/point-charges` & `Foundation-0/continuum`: Maxwell simple-caustic proof + 259-height interval certificates + 3D `(E, F)` sharp Gram envelope & `5/1/3`, `24/24/18` theorems (`C3`).
  3. `Foundation-0/verge`: Live `bridge4_verge_copositivity.py` adapter + pricing-oracle interface (`C2` + `C4`).
