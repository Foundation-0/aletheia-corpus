# `1337isnot1337/solved-conjectures` & Author Graph: Dec 25 Delta (`LPI-351`)

**Audit date:** `2026-12-25` (`23:0xZ` UTC) · **Mode:** CPU-only, read-only `gh api` + blobless local mirror, ZERO GPU, ZERO `git push`, ZERO PRs/issues opened on third-party repos (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, `SOP-23`, `SOP-26`).

## 1. Exact Baseline & Commit Range

- **Last recorded check:** `cartography/frontier_portals.md` **Portal 794 / 795** (`LPI-297` `28328e858` / `550a93bbaf92`, `2026-12-23`; `LPI-301A` PR `#2804` head `5064a184a996`).
- **Exact main range:** `5064a184a996ca1158318c068de558675bd45e09` (`2026-12-22T18:20:57-06:00` = `2026-12-23T00:20:57Z`, *Prove the sparse Freiman lemma and remove the hypothesis from Matijasevick's odd-target theorem*) -> `e0a95d728c13a61baca79ed8c078b89a4937d428` (`2026-12-25T16:46:56-06:00` = `2026-12-25T22:46:56Z`, *Prove the 31-color case of Erdős 149 at maximum degree five (#2919)*).
- **Delta size:** **215** commits, **854** changed file entries (`550` added, `296` modified, `8` deleted): `421` `.lean`, `260` `.md`, `144` `.py`, `15` `.json`, `5` `.yml`, `3` `.cpp`, `1` `.tex`. PR `#2804` (`FreimanSparse.lean`) was merged at `b8c7fc8cb7da` / `5a2c62d2a750` during this range.
- **Research branch head:** `c3103c3ec13586c2ea96bcc63c6961dbf612d491` (`2026-12-25T23:01:08Z`); **189** commits since baseline, `501` files touched in that window, `9,756` commits ahead / `2,782` behind main (long-divergent branch; `20,434` files differ from main).
- **Local read-only mirror:** `scratch/sprint_dec24/portal_1337_dec25/solved-conjectures` (blobless clone, `main` checked out; `origin/research` recent files materialized for `T^0` harvest).

## 2. Complete `T^0` Solve Inventory (Lossless, ZERO Skimming)

**48 added result documents** (2 brand-new result directories, `bardakov-kozlovskaya-even-coefficients` and `erdos-unit-distance-moments`; 23 `FORMALIZATION.md` scope documents added across existing result packages) + **3 major new written results** in existing dirs (`erdos-901-property-b/CAPPED.md` + `CAPPED-AUDIT.md`, `erdos-nesetril/degree-five-31.md`, `bardakov-kozlovskaya-even-coefficients/REVIEW.md`) + **421 new `.lean` modules** + **107 new integrations/mission proof Lean files**.

### 2.1 Lean formalizations (23 scope docs, standard axioms `[propext, Classical.choice, Quot.sound]` unless noted)

| Scope document | Exact `T^0` result |
|---|---|
| `bapat-gurvits-stability/FORMALIZATION.md` | PR `#2800`, `85b98405`: `BapatGurvitsStability.exponential_bound` — dimension-free mixed discriminant $D\ge n!/n^n\exp(V/50)$ for complex PSD trace-one matrices summing to $I$, where $V=\sum_i\\|A_i-I/n\\|_F^2$; plus `permanent_bound`. Capacity elimination with `TPos.sum_rts_le` root convexity replaces Helton–Vinnikov ternary determinantal representations; constants $c_1=0,c_2=1/8,c_n=(2n-1)/(96(n-2))\ge1/48$, final $50$. |
| `dukes-signed-involutions/FORMALIZATION.md` | PR `#2808`, `9a7884d2`: `both_parities` — Dukes Conjecture 4.1(iv,v) type-D signed involution rank unimodality for all $n\ge4$, $p,q\in\{0,1\}$; 2-step recurrence + Fourier integral error bound for $n\ge161$, packed natural-number kernel for $4\le n\le160$. |
| `unavoidable-near-complete/FORMALIZATION.md` | PR `#2805`, `cdfad035`: `order_of_magnitude` / `largest_unavoidable_order` — two-sided unavoidable $r$-uniform near-complete pattern count $\Theta(\min\{n^r,n^{r+1}\log n/m\})$ for $r\ge3$, direct bipartite dominating Hall proof replacing Bucić–Draganić–Sudakov. |
| `rivero-tail-equivalence/FORMALIZATION.md` | PR `#2806`, `b39369d3`: `separated_limits`, `separated_limits_nonarithmetic`, `ratio_not_convergent` — **disproof** of Rivero's tail-equivalence conjecture via lacunary compound-Poisson Lévy process with jump $2^{k^2}$ and subsequential limits $<13$ and $>131$ at $2^{n^2}\mp1$. |
| `erdos-hajnal-lifts/FORMALIZATION.md` | `5d7e65dd`: `relaxed_lift_theorem` and `iterated_lift_theorem` — two finite combinatorial lift theorems via erase-and-add game, stabilization, Tychonoff compactness; headline purity/polynomial Erdős–Hajnal equivalence NOT formalized. |
| `erdos-349-geometric-completeness/FORMALIZATION.md` | `017a3c25`: `erdos349_algebraic`, `algebraic_complete_iff`, `rational_base`, `five_quarters_complete_iff` (mod 12 at $5/4$), `strong_complete_iff_of_ratio`, `real_bases_mod_six`; partial theorem below plastic constant; Fan Thm 2.2, Lemmas 3.1/3.2 and Siegel no-small-Pisot proved internally, no Mathlib. |
| `filipin-fujita-jurasic-triangular-dn-quadruples/FORMALIZATION.md` | PR `#2801`, `53bd93f7`: `prime_obstruction` — Conjecture 1.3 prime case for triangular $D(n)$-quadruples via Pell system, Rickert Padé partial-fraction gap principle, 5-form interval elimination and `decide +kernel` finite checks. |
| `random-cluster-regular/FORMALIZATION.md` | PR `#2817`, `77a8e93d`: `universal_limit`, `universal_limit_of_pos`, `universal_limit_axis`, `universal_limit_origin`, `universal_limit_bridgeless` — existence and sequence-independence of $T_G(x,y)^{1/n}$ on $d$-regular locally tree-like graphs including axes; no explicit formula. |
| `grekos-typical-order/FORMALIZATION.md` | PR `#2836`, `0924a57d`: lower bound for Grekos's typical order problem (96 added Lean modules). |
| `jeffries-dice-tournaments/FORMALIZATION.md` | `6a566481`: recurrence theorem for dice ties (39 Lean modules). |
| `switching-main-eigenvalues/FORMALIZATION.md` | `0991ea9a`: `exists_switching` — signed switching $DAD$ makes all non-main eigenvalues simple integers; missed eigenvalues $\le\lfloor s/2\rfloor$ and $\le(24e)^{1/3}/2+1/2$; Koszul cochain contracting homotopy; degree estimate below rank. |
| `koiran-real-tau/FORMALIZATION.md` | `a47f3c92`: `koiran_real_tau` — $(2/\pi^2-\delta)k\log k$ distinct positive real roots for equal-degree $\{0,1\}$ sparse polynomials with distinct subset sums; iterated derivatives, pole Cauchy estimates, alternating dominated signs. |
| `modular-linear-hashing/FORMALIZATION.md` | `99e126a5`: 7 explicit-constant theorems (`expected_max_load`, `expected_progression_hits`, `all_directions_quarter` $n\ge10^{-6}p^{5/6}/(\log p)^{1/3}$, etc.). |
| `gtz-real-submatrices/FORMALIZATION.md` | PR `#2869`, `b31569a4`: `exists_good_rows`, `exists_better_rows`, `attained` — sharp six-equal-norm-row GTZ constant $(1-\sin(\pi/5))/2$ for squared least singular value; improves Evko's 9/50 margin. |
| `erdos-local-transversals/FORMALIZATION.md` | PR `#2870`, `761f003b`: `theorem_two`, `theorem_one_upper`, `theorem_one_lower` — sharp large-sample local transversal asymptotics, finite augmentation steps replacing maximality over subsequences. |
| `szymanski-almost-all/FORMALIZATION.md` | PR `#2874`, `a87e82c4`: `almost_every_request`, `almost_every_request_card`, `almost_every_partial_request` — hypercube permutation routing serves $1-Cn^{-1/1000000}$ of requests at length $\le4n/3$ (C>=21; vacuous for $n\le21^{1000000}$). |
| `sylver-coinage-16/FORMALIZATION.md` | PR `#2875`, `99d39108`: `fixedReply_two_iff`, `no_three_rounds`, `sixteen_odd_reply`, `no_finite_memory` (100 rounds) — finite-memory exclusion for Sylver Coinage after opening 16; winner remains open. |
| `erdos-901-property-b/FORMALIZATION.md` | PR `#2876`, `11474c20`: `PropertyB.codegree`, `codegree_asymptotic`, `codegree_example`, `two_edges_large_intersection` — internal codegree theorem for non-two-colorable families; whole order of $m(n)$ not formalized. |
| `green-12-abelian-mobius-ladder/FORMALIZATION.md` | PR `#2878`, `0a849007`: `Host.spectral_ladder`, `green12_spectral`, `green12_variance_bound`, `green12_of_moment_condition` — abelian 5-rung ladder $p^{15}N^{10}\le L(A)$ under $\\|\hat{1_A}(\chi)\\|\le(7/10)p^2$, plus low-moment bound; unrestricted Green Problem 12 open. |
| `planar-path-pairable-degree/FORMALIZATION.md` | PR `#2882`, `c95f2656`: `four_vertex_routing` — four-vertex supply/demand cut+parity integral multiflow induction (Lomonosov/Seymour case); headline $\Delta_{\min}^p(n)=4n/9+O(1)$ NOT formalized. |
| `quadratic-triplicate-functions/FORMALIZATION.md` | PR `#2881`, `35855b2c`: `card_changeSpace_ne_two`, `project_invariant`, `fibresCompat_sum_zero`, `local_criterion`, partial radical test $1\to2$, $2\to1$, $2\to3$, $3\to4$; $F_4$-valued quadratic form weight gap. |
| `random-cayley-independence/FORMALIZATION.md` | PR `#2872`, `0da278b7`: `forbidden_sums_hit`, `rectangle_estimate`, `cayley_independence`, `empty_rectangle`, `weight_sq_le`, `overlap_resample` — finite abelian group forbidden sums via list decoding/weak designs/hybrid predictor and noncommutative Khintchine from trace exchange. |
| `searles-counterexample/FORMALIZATION.md` | PR `#2865`, `5198da63`: `flippable_count`, `flip_representable`, `chamber_facet_count`, `searles_prediction_false` — eight-atom weights $(35,73,96,143,192,402,420,804)$ with exactly 35 flippable pairs and 35 facets, contradicting both Fibonacci formulas. |

### 2.2 Major new written / computer-assisted results (no Lean proof)

| Result | Exact `T^0` claim |
| --- | --- |
| `erdos-901-property-b/CAPPED.md` + `CAPPED-AUDIT.md` (`bc442581`) | Partial Erdős 901: $m(n)>10^{-12}2^n\sqrt{n/\log\log n}$ via capped second moment, random greedy order, adaptive queries, quantile cutoff $k(F)\in(an/2,an]$, monotone coupling, first-query multiplier $(y-y_0)/(yp_0)$; gains unbounded $\sqrt{\log n/\log\log n}$ over Radhakrishnan–Srinivasan. Independent Codex review of blob `8c972b5de9559f1ab1709a27014174c6dba4588e`; rational verifier covered 1,024 triples, 59,049 nested pairs at scales 1,2,5 and 2,187 Fano configurations. |
| `erdos-nesetril/degree-five-31.md` (`e0a95d72`, PR `#2919`) | Computer-assisted Erdős 149 degree-five: every graph of max degree $\le5$ partitions edges into $\le31$ induced matchings (from 32-color proof `1c734057`); reserved color 31 hits heavy cliques with weights $u_e=3/(17+3\ell_e)$; parity-refined 29 remains open. |
| `erdos-unit-distance-moments/` (`a1cc3f24`, `ed5464a6`, `ab795c6b`, `d0ff9207`) | Partial Erdős 1085: exact finite rational formula for $F(n)$; Gaussian interaction exponent $g(n)\in\mathbb Q$ with $n+g(n)-F(n)\ge3/2$ and $O(n\exp(-c\log n/\log\log n))$; anchor recovery from $O(n^2/F(n))$ known points, one number field of degree $\le\exp(O(n^2/F(n)))$; ternary-tree $O(A/\sqrt L)$ and binary-circle $O(A/D)$ refinements; external mission proof `dyadic_estimate.lean` (`n-3/2` additive error). |
| `bardakov-kozlovskaya-even-coefficients/REVIEW.md` + 20 corrections (`b85a5410`, PR `#1105`) | Universal sign law $\mathrm{sgn}(c_{a,b,c}^{(2m)})=(-1)^{b(c+1)+c}$ and slice real-rootedness for interior slices at even $n\ge132$; 33,417 exact integer coefficients through degree 130, 50-dps `mpmath.iv` interval programs (Regime 1 margin `+0.07479`; 2A `+0.220613`; 2C `+0.4414/+0.2663`; G1 `+0.03784`; G2 `+0.26264/+0.22820`; G3 37 intervals `>0.05`). 20 documented corrections to original submission; NOT Lean-formalized, no independent human referee. |

### 2.3 Complete added result-document list (48 files, lossless)
- `results/bapat-gurvits-stability/FORMALIZATION.md`
- `results/bardakov-kozlovskaya-even-coefficients/AUDIT.md`
- `results/bardakov-kozlovskaya-even-coefficients/G1-CONTINUED-FRACTIONS.md`
- `results/bardakov-kozlovskaya-even-coefficients/G1-HARMONICS.md`
- `results/bardakov-kozlovskaya-even-coefficients/G1-PHASE.md`
- `results/bardakov-kozlovskaya-even-coefficients/G2-4-ROOT-BOUND.md`
- `results/bardakov-kozlovskaya-even-coefficients/G2-7-ANNULUS.md`
- `results/bardakov-kozlovskaya-even-coefficients/G3-ANNULUS.md`
- `results/bardakov-kozlovskaya-even-coefficients/G3-BC.md`
- `results/bardakov-kozlovskaya-even-coefficients/G3-D-CURVATURE.md`
- `results/bardakov-kozlovskaya-even-coefficients/G3-NEAR-POLES.md`
- `results/bardakov-kozlovskaya-even-coefficients/G3-SECTORS.md`
- `results/bardakov-kozlovskaya-even-coefficients/G3-VALLEY.md`
- `results/bardakov-kozlovskaya-even-coefficients/G3_A.md`
- `results/bardakov-kozlovskaya-even-coefficients/PROOF.md`
- `results/bardakov-kozlovskaya-even-coefficients/README.md`
- `results/bardakov-kozlovskaya-even-coefficients/REGIME2_DERIVATIONS.md`
- `results/bardakov-kozlovskaya-even-coefficients/REVIEW.md`
- `results/dukes-signed-involutions/FORMALIZATION.md`
- `results/erdos-349-geometric-completeness/FORMALIZATION.md`
- `results/erdos-901-property-b/CAPPED-AUDIT.md`
- `results/erdos-901-property-b/CAPPED.md`
- `results/erdos-901-property-b/FORMALIZATION.md`
- `results/erdos-hajnal-lifts/FORMALIZATION.md`
- `results/erdos-local-transversals/FORMALIZATION.md`
- `results/erdos-nesetril/degree-five-31.md`
- `results/erdos-unit-distance-moments/ANCHORS.md`
- `results/erdos-unit-distance-moments/BINARY.md`
- `results/erdos-unit-distance-moments/MOMENTS.md`
- `results/erdos-unit-distance-moments/README.md`
- `results/erdos-unit-distance-moments/SINGULARITY.md`
- `results/erdos-unit-distance-moments/SOURCES.md`
- `results/erdos-unit-distance-moments/TREES.md`
- `results/filipin-fujita-jurasic-triangular-dn-quadruples/FORMALIZATION.md`
- `results/green-12-abelian-mobius-ladder/FORMALIZATION.md`
- `results/gtz-real-submatrices/FORMALIZATION.md`
- `results/koiran-real-tau/FORMALIZATION.md`
- `results/modular-linear-hashing/FORMALIZATION.md`
- `results/planar-path-pairable-degree/FORMALIZATION.md`
- `results/quadratic-triplicate-functions/FORMALIZATION.md`
- `results/random-cayley-independence/FORMALIZATION.md`
- `results/random-cluster-regular/FORMALIZATION.md`
- `results/rivero-tail-equivalence/FORMALIZATION.md`
- `results/searles-counterexample/FORMALIZATION.md`
- `results/switching-main-eigenvalues/FORMALIZATION.md`
- `results/sylver-coinage-16/FORMALIZATION.md`
- `results/szymanski-almost-all/FORMALIZATION.md`
- `results/unavoidable-near-complete/FORMALIZATION.md`

### 2.4 Complete added Lean-module list (351 files, lossless)

- `lean/Conjectures/BapatGurvitsStability.lean`
- `lean/Conjectures/BapatGurvitsStability/Capacity.lean`
- `lean/Conjectures/BapatGurvitsStability/Compare.lean`
- `lean/Conjectures/BapatGurvitsStability/Elimination.lean`
- `lean/Conjectures/BapatGurvitsStability/Line.lean`
- `lean/Conjectures/BapatGurvitsStability/Local.lean`
- `lean/Conjectures/BapatGurvitsStability/Majorization.lean`
- `lean/Conjectures/BapatGurvitsStability/Pencil.lean`
- `lean/Conjectures/BapatGurvitsStability/Roots.lean`
- `lean/Conjectures/BapatGurvitsStability/Stable.lean`
- `lean/Conjectures/BapatGurvitsStability/Step.lean`
- `lean/Conjectures/DukesSignedInvolutions.lean`
- `lean/Conjectures/DukesSignedInvolutions/Checker.lean`
- `lean/Conjectures/DukesSignedInvolutions/ErrorBound.lean`
- `lean/Conjectures/DukesSignedInvolutions/ErrorCore.lean`
- `lean/Conjectures/DukesSignedInvolutions/Fourier.lean`
- `lean/Conjectures/DukesSignedInvolutions/Ranks128.lean`
- `lean/Conjectures/DukesSignedInvolutions/Ranks160.lean`
- `lean/Conjectures/DukesSignedInvolutions/Recurrence.lean`
- `lean/Conjectures/DukesSignedInvolutions/Reduction.lean`
- `lean/Conjectures/Erdos349Completeness.lean`
- `lean/Conjectures/Erdos349Completeness/Algebraic.lean`
- `lean/Conjectures/Erdos349Completeness/Countable.lean`
- `lean/Conjectures/Erdos349Completeness/Criterion.lean`
- `lean/Conjectures/Erdos349Completeness/Partition.lean`
- `lean/Conjectures/Erdos349Completeness/Pisot.lean`
- `lean/Conjectures/Erdos349Completeness/Spectral.lean`
- `lean/Conjectures/Erdos349Completeness/Thick.lean`
- `lean/Conjectures/ErdosHajnalLifts.lean`
- `lean/Conjectures/ErdosHajnalLifts/Compact.lean`
- `lean/Conjectures/ErdosHajnalLifts/Count.lean`
- `lean/Conjectures/ErdosHajnalLifts/Defs.lean`
- `lean/Conjectures/ErdosHajnalLifts/Dens.lean`
- `lean/Conjectures/ErdosHajnalLifts/Descend.lean`
- `lean/Conjectures/ErdosHajnalLifts/Fixed.lean`
- `lean/Conjectures/ErdosHajnalLifts/GameAux.lean`
- `lean/Conjectures/ErdosHajnalLifts/GameDefs.lean`
- `lean/Conjectures/ErdosHajnalLifts/GameLemmas.lean`
- `lean/Conjectures/ErdosHajnalLifts/GameMain.lean`
- `lean/Conjectures/ErdosHajnalLifts/GamePrefix.lean`
- `lean/Conjectures/ErdosHajnalLifts/GameSub.lean`
- `lean/Conjectures/ErdosHajnalLifts/GameWin.lean`
- `lean/Conjectures/ErdosHajnalLifts/GameWins.lean`
- `lean/Conjectures/ErdosHajnalLifts/Iterated.lean`
- `lean/Conjectures/ErdosHajnalLifts/Power.lean`
- `lean/Conjectures/ErdosHajnalLifts/RealAdd.lean`
- `lean/Conjectures/ErdosHajnalLifts/RealBasic.lean`
- `lean/Conjectures/ErdosHajnalLifts/RealErase.lean`
- `lean/Conjectures/ErdosHajnalLifts/RealGoal.lean`
- `lean/Conjectures/ErdosHajnalLifts/RealPlay.lean`
- `lean/Conjectures/ErdosHajnalLifts/RealStable.lean`
- `lean/Conjectures/ErdosHajnalLifts/Relaxed.lean`
- `lean/Conjectures/ErdosHajnalLifts/RelaxedInf.lean`
- `lean/Conjectures/ErdosHajnalLifts/RelaxedThm.lean`
- `lean/Conjectures/ErdosHajnalLifts/Restrict.lean`
- `lean/Conjectures/ErdosHajnalLifts/Stabilize.lean`
- `lean/Conjectures/GTZSixRows.lean`
- `lean/Conjectures/GTZSixRowsCore.lean`
- `lean/Conjectures/GTZSixRowsSharp.lean`
- `lean/Conjectures/Green12Spectral.lean`
- `lean/Conjectures/Green12Spectral/Abelian.lean`
- `lean/Conjectures/Green12Spectral/Conv.lean`
- `lean/Conjectures/Green12Spectral/Decomp.lean`
- `lean/Conjectures/Green12Spectral/Eig.lean`
- `lean/Conjectures/Green12Spectral/Final.lean`
- `lean/Conjectures/Green12Spectral/Fourier.lean`
- `lean/Conjectures/Green12Spectral/Hs.lean`
- `lean/Conjectures/Green12Spectral/Interp.lean`
- `lean/Conjectures/Green12Spectral/KA.lean`
- `lean/Conjectures/Green12Spectral/Main.lean`
- `lean/Conjectures/Green12Spectral/Neg.lean`
- `lean/Conjectures/Green12Spectral/RT.lean`
- `lean/Conjectures/Green12Spectral/SVD.lean`
- `lean/Conjectures/Green12Spectral/Scalar.lean`
- `lean/Conjectures/Green12Spectral/Setting.lean`
- `lean/Conjectures/Green12Spectral/Top.lean`
- `lean/Conjectures/Green12Spectral/Trace.lean`
- `lean/Conjectures/Green12Spectral/Tri.lean`
- `lean/Conjectures/Green12Variance.lean`
- `lean/Conjectures/Green12Variance/Assembly.lean`
- `lean/Conjectures/Green12Variance/Five.lean`
- `lean/Conjectures/Green12Variance/Kernel.lean`
- `lean/Conjectures/Green12Variance/Link.lean`
- `lean/Conjectures/Green12Variance/Main.lean`
- `lean/Conjectures/Green12Variance/Moments.lean`
- `lean/Conjectures/Green12Variance/Monomials.lean`
- `lean/Conjectures/Green12Variance/Pentagon.lean`
- `lean/Conjectures/Green12Variance/Pi.lean`
- `lean/Conjectures/Green12Variance/Skew.lean`
- `lean/Conjectures/Green12Variance/Triple.lean`
- `lean/Conjectures/GrekosTypicalOrder/AddMark.lean`
- `lean/Conjectures/GrekosTypicalOrder/AddMarkAux.lean`
- `lean/Conjectures/GrekosTypicalOrder/AddMarkK.lean`
- `lean/Conjectures/GrekosTypicalOrder/AddMarkThin.lean`
- `lean/Conjectures/GrekosTypicalOrder/AddMarkThinK.lean`
- `lean/Conjectures/GrekosTypicalOrder/AddMarkUniq.lean`
- `lean/Conjectures/GrekosTypicalOrder/Architecture.lean`
- `lean/Conjectures/GrekosTypicalOrder/CMAux.lean`
- `lean/Conjectures/GrekosTypicalOrder/ChangeModulus.lean`
- `lean/Conjectures/GrekosTypicalOrder/ChangeModulusInf.lean`
- `lean/Conjectures/GrekosTypicalOrder/ChangeModulusInfK.lean`
- `lean/Conjectures/GrekosTypicalOrder/Choice.lean`
- `lean/Conjectures/GrekosTypicalOrder/ClassSize.lean`
- `lean/Conjectures/GrekosTypicalOrder/ClassWindow.lean`
- `lean/Conjectures/GrekosTypicalOrder/ClassWindowMany.lean`
- `lean/Conjectures/GrekosTypicalOrder/Classes.lean`
- `lean/Conjectures/GrekosTypicalOrder/Conditional.lean`
- `lean/Conjectures/GrekosTypicalOrder/Cover.lean`
- `lean/Conjectures/GrekosTypicalOrder/CoverK.lean`
- `lean/Conjectures/GrekosTypicalOrder/ExistsP.lean`
- `lean/Conjectures/GrekosTypicalOrder/FinalLists.lean`
- `lean/Conjectures/GrekosTypicalOrder/FinalThin.lean`
- `lean/Conjectures/GrekosTypicalOrder/FinalUnique.lean`
- `lean/Conjectures/GrekosTypicalOrder/FiniteStages.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapAssembly.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapBundle.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapBundle2.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapBundle3.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapCM.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapCMK.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapChoices.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapClass.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapDone.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapFinal.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapFinal2.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapFinal3.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapFinal4.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapFinal5.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapForms.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapHook1.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapHook2.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapHook3.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapHook4.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapHook5.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapHook6.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapLabels.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapMag.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapOmK.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapOmL.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapOmR.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapRealize.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapRealizeVar.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapTable.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapTransfer.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapUnF.lean`
- `lean/Conjectures/GrekosTypicalOrder/GapUnF2.lean`
- `lean/Conjectures/GrekosTypicalOrder/Generic.lean`
- `lean/Conjectures/GrekosTypicalOrder/Inv.lean`
- `lean/Conjectures/GrekosTypicalOrder/InvK.lean`
- `lean/Conjectures/GrekosTypicalOrder/Konig.lean`
- `lean/Conjectures/GrekosTypicalOrder/Limit.lean`
- `lean/Conjectures/GrekosTypicalOrder/LogGroups.lean`
- `lean/Conjectures/GrekosTypicalOrder/LogIx.lean`
- `lean/Conjectures/GrekosTypicalOrder/LogSum.lean`
- `lean/Conjectures/GrekosTypicalOrder/ManyIx.lean`
- `lean/Conjectures/GrekosTypicalOrder/ManyPairs.lean`
- `lean/Conjectures/GrekosTypicalOrder/Modular.lean`
- `lean/Conjectures/GrekosTypicalOrder/Overlap.lean`
- `lean/Conjectures/GrekosTypicalOrder/PairCount.lean`
- `lean/Conjectures/GrekosTypicalOrder/Rich.lean`
- `lean/Conjectures/GrekosTypicalOrder/RichAl.lean`
- `lean/Conjectures/GrekosTypicalOrder/RichGen.lean`
- `lean/Conjectures/GrekosTypicalOrder/RichInf.lean`
- `lean/Conjectures/GrekosTypicalOrder/RichTag.lean`
- `lean/Conjectures/GrekosTypicalOrder/SumIdx.lean`
- `lean/Conjectures/GrekosTypicalOrder/Superlog.lean`
- `lean/Conjectures/GrekosTypicalOrder/TagBridge.lean`
- `lean/Conjectures/GrekosTypicalOrder/TagBridgeK.lean`
- `lean/Conjectures/GrekosTypicalOrder/ThinRich.lean`
- `lean/Conjectures/GrekosTypicalOrder/ThinRichInf.lean`
- `lean/Conjectures/GrekosTypicalOrder/ThinRichInfK.lean`
- `lean/Conjectures/GrekosTypicalOrder/ThinRichK.lean`
- `lean/Conjectures/GrekosTypicalOrder/Thinning.lean`
- `lean/Conjectures/GrekosTypicalOrder/ThinningIx.lean`
- `lean/Conjectures/GrekosTypicalOrder/ThinningNat.lean`
- `lean/Conjectures/GrekosTypicalOrder/UniqueThin.lean`
- `lean/Conjectures/JeffriesDiceTournaments/Ties.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesAlgebra.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesAlternative.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesAperiodic.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesArc.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesAxis.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesBridge.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesCoord.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesEndgame.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesEven.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesGen.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesGlobal.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesHardAperiodic.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesHardStep.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesIntegral.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesKb.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesKernel.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesKernelR.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesLaplace.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesLaplaceQ.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesLeading.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesLocal.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesPath.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesPeriodic.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesPointwise.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesPole.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesReduce.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesSigma.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesSpan.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesTail.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesTailBound.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesThreshold.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesVanishA.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesVanishB.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesVanishHalf.lean`
- `lean/Conjectures/JeffriesDiceTournaments/TiesWPath.lean`
- `lean/Conjectures/KoiranRealTau.lean`
- `lean/Conjectures/KoiranRealTau/Analysis.lean`
- `lean/Conjectures/KoiranRealTau/ArctanLower.lean`
- `lean/Conjectures/KoiranRealTau/Assemble.lean`
- `lean/Conjectures/KoiranRealTau/Counting.lean`
- `lean/Conjectures/KoiranRealTau/Dominance.lean`
- `lean/Conjectures/KoiranRealTau/Encode.lean`
- `lean/Conjectures/KoiranRealTau/Exponents.lean`
- `lean/Conjectures/KoiranRealTau/FiniteDiff.lean`
- `lean/Conjectures/KoiranRealTau/Points.lean`
- `lean/Conjectures/KoiranRealTau/Signs.lean`
- `lean/Conjectures/LiStructure.lean`
- `lean/Conjectures/LocalTransversalAsymptotics/Basic.lean`
- `lean/Conjectures/LocalTransversalAsymptotics/Core.lean`
- `lean/Conjectures/LocalTransversalAsymptotics/Incidence.lean`
- `lean/Conjectures/LocalTransversalAsymptotics/Main.lean`
- `lean/Conjectures/LocalTransversalAsymptotics/Random.lean`
- `lean/Conjectures/LocalTransversalAsymptotics/Rows.lean`
- `lean/Conjectures/LocalTransversalAsymptotics/Tree.lean`
- `lean/Conjectures/LocalTransversalAsymptotics/Witness.lean`
- `lean/Conjectures/ModularLinearHashing.lean`
- `lean/Conjectures/MonophonicPrismFamily.lean`
- `lean/Conjectures/MonophonicPrismLift.lean`
- `lean/Conjectures/PlanarPathPairableRoutingCore.lean`
- `lean/Conjectures/PlanarPathPairableRoutingDefs.lean`
- `lean/Conjectures/PlanarPathPairableRoutingMain.lean`
- `lean/Conjectures/PlanarPathPairableRoutingStepsA.lean`
- `lean/Conjectures/PlanarPathPairableRoutingStepsB.lean`
- `lean/Conjectures/PropertyBCodegree.lean`
- `lean/Conjectures/PropertyBCodegreeAsymptotic.lean`
- `lean/Conjectures/PropertyBCompletion.lean`
- `lean/Conjectures/PropertyBExposure.lean`
- `lean/Conjectures/PropertyBProb.lean`
- `lean/Conjectures/QuadraticTriplicate.lean`
- `lean/Conjectures/QuadraticTriplicate/Basic.lean`
- `lean/Conjectures/QuadraticTriplicate/Cases.lean`
- `lean/Conjectures/QuadraticTriplicate/Change.lean`
- `lean/Conjectures/QuadraticTriplicate/Compat.lean`
- `lean/Conjectures/QuadraticTriplicate/DimTwo.lean`
- `lean/Conjectures/QuadraticTriplicate/F4.lean`
- `lean/Conjectures/QuadraticTriplicate/Local.lean`
- `lean/Conjectures/QuadraticTriplicate/Main.lean`
- `lean/Conjectures/QuadraticTriplicate/Pairs.lean`
- `lean/Conjectures/QuadraticTriplicate/Radicals.lean`
- `lean/Conjectures/QuadraticTriplicate/Three.lean`
- `lean/Conjectures/QuadraticTriplicate/Weight.lean`
- `lean/Conjectures/RandomCayleyIndependence.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsChain.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsCode.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsCore.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsCost.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsDecode.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsDesign.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsExtractor.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsFinal.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsHybrid.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsLayer.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsNum.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsRadix.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsReconstruct.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsStructure.lean`
- `lean/Conjectures/RandomCayleyIndependence/ForbiddenSumsTotal.lean`
- `lean/Conjectures/RandomCayleyIndependence/Independence.lean`
- `lean/Conjectures/RandomCayleyIndependence/Predict.lean`
- `lean/Conjectures/RandomCayleyIndependence/Prob.lean`
- `lean/Conjectures/RandomCayleyIndependence/Rectangle.lean`
- `lean/Conjectures/RandomCayleyIndependence/Selections.lean`
- `lean/Conjectures/RandomCayleyIndependence/Spectral.lean`
- `lean/Conjectures/RandomCayleyIndependence/Thinning.lean`
- `lean/Conjectures/RandomCayleyIndependence/Weights.lean`
- `lean/Conjectures/RandomClusterRegular.lean`
- `lean/Conjectures/RandomClusterRegular/Activities.lean`
- `lean/Conjectures/RandomClusterRegular/Axis.lean`
- `lean/Conjectures/RandomClusterRegular/Base.lean`
- `lean/Conjectures/RandomClusterRegular/Comparison.lean`
- `lean/Conjectures/RandomClusterRegular/FreeEnergy.lean`
- `lean/Conjectures/RandomClusterRegular/Interpolation.lean`
- `lean/Conjectures/RandomClusterRegular/SignedBase.lean`
- `lean/Conjectures/RandomClusterRegular/SignedBound.lean`
- `lean/Conjectures/RandomClusterRegular/SignedEnd.lean`
- `lean/Conjectures/RandomClusterRegular/SignedError.lean`
- `lean/Conjectures/RandomClusterRegular/SignedFinal.lean`
- `lean/Conjectures/RandomClusterRegular/SignedForest.lean`
- `lean/Conjectures/RandomClusterRegular/SignedGraph.lean`
- `lean/Conjectures/RandomClusterRegular/SignedMarks.lean`
- `lean/Conjectures/RandomClusterRegular/SignedNode.lean`
- `lean/Conjectures/RandomClusterRegular/SignedRec.lean`
- `lean/Conjectures/RandomClusterRegular/TwoSpin.lean`
- `lean/Conjectures/RiveroTailOscillation.lean`
- `lean/Conjectures/RiveroTailOscillation/Functionals.lean`
- `lean/Conjectures/RiveroTailOscillation/Model.lean`
- `lean/Conjectures/RiveroTailOscillation/Moments.lean`
- `lean/Conjectures/RiveroTailOscillation/Process.lean`
- `lean/Conjectures/RiveroTailOscillation/Tail.lean`
- `lean/Conjectures/SearlesFacets.lean`
- `lean/Conjectures/SwitchingMainEigenvalues.lean`
- `lean/Conjectures/SwitchingMainEigenvalues/Blocks.lean`
- `lean/Conjectures/SwitchingMainEigenvalues/Koszul.lean`
- `lean/Conjectures/SwitchingMainEigenvalues/Spectral.lean`
- `lean/Conjectures/SylverCoinage16.lean`
- `lean/Conjectures/SylverCoinage16/Basic.lean`
- `lean/Conjectures/SylverCoinage16/Classify.lean`
- `lean/Conjectures/SylverCoinage16/Columns.lean`
- `lean/Conjectures/SylverCoinage16/Corollaries.lean`
- `lean/Conjectures/SylverCoinage16/Exceptions.lean`
- `lean/Conjectures/SylverCoinage16/FiniteMemory.lean`
- `lean/Conjectures/SylverCoinage16/Fixed.lean`
- `lean/Conjectures/SylverCoinage16/Layers.lean`
- `lean/Conjectures/SylverCoinage16/Memory.lean`
- `lean/Conjectures/SylverCoinage16/Multiples.lean`
- `lean/Conjectures/SylverCoinage16/OddGame.lean`
- `lean/Conjectures/SylverCoinage16/Orders.lean`
- `lean/Conjectures/SylverCoinage16/Pairing.lean`
- `lean/Conjectures/SylverCoinage16/Residues.lean`
- `lean/Conjectures/SylverCoinage16/ThreeRounds.lean`
- `lean/Conjectures/SylverCoinage16/Translation.lean`
- `lean/Conjectures/SzymanskiAlmostAll/Abstract.lean`
- `lean/Conjectures/SzymanskiAlmostAll/Cube.lean`
- `lean/Conjectures/SzymanskiAlmostAll/Drift.lean`
- `lean/Conjectures/SzymanskiAlmostAll/Estimates.lean`
- `lean/Conjectures/SzymanskiAlmostAll/Legs.lean`
- `lean/Conjectures/SzymanskiAlmostAll/Main.lean`
- `lean/Conjectures/SzymanskiAlmostAll/Packing.lean`
- `lean/Conjectures/SzymanskiAlmostAll/Walk.lean`
- `lean/Conjectures/TriangularDnQuadruples.lean`
- `lean/Conjectures/TriangularDnQuadruples/Approx.lean`
- `lean/Conjectures/TriangularDnQuadruples/Binom.lean`
- `lean/Conjectures/TriangularDnQuadruples/Forms.lean`
- `lean/Conjectures/TriangularDnQuadruples/Large.lean`
- `lean/Conjectures/TriangularDnQuadruples/Link.lean`
- `lean/Conjectures/TriangularDnQuadruples/PartialFraction.lean`
- `lean/Conjectures/TriangularDnQuadruples/Pell.lean`
- `lean/Conjectures/TriangularDnQuadruples/Reduction.lean`
- `lean/Conjectures/TriangularDnQuadruples/Rickert.lean`
- `lean/Conjectures/TriangularDnQuadruples/RickertAlg.lean`
- `lean/Conjectures/TriangularDnQuadruples/Size.lean`
- `lean/Conjectures/TriangularDnQuadruples/Small.lean`
- `lean/Conjectures/TriangularDnQuadruples/Zone.lean`
- `lean/Conjectures/UnavoidableNearComplete.lean`

## 3. Non-`main` Branches, Open PRs, Recently Merged PRs & Issues

### 3.1 All 4 branches (exact diffs vs `main`)

| Branch | Head SHA | Diff vs `main` | Content |
|---|---|---|---|
| `main` | `e0a95d728c13` | base | 215 commits from `5064a184a996`; 854 files changed |
| `research` | `c3103c3ec135` | +9,756 / -2,782 vs main, 20,434 differing files; 189 commits / 501 touched files since baseline | Unreviewed frontier: `63dc868a` dyadic query draft for Erdős 901, `2792118c` prefix discrepancy bound 0.307 exact spectral check, `38a390b7` degree-six strong chromatic index <=49, `2903cd9a`/`633806b3`/`64e3d571` two-distance bounds in $d\equiv2,3\pmod8$, `d7bcafb8` 31-color degree five, `1c734057` 32-color degree five, `fa68c9f4` additive subbases, `cb70ef68` iterated-log witness scales. |
| `review/tutte-growth-sequences-1222` | `9ec5947ddb2b` | +9,567 / -2,782 vs main, 20,033 differing files | Tutte growth theorem for $d\ge3$ in Lean (PR `#1937`) plus growth modules `CyrusianKaplan*`, `ErdosConsecutiveReciprocalGrowth`, `SteinerbergerGreedyGrowth`. |
| `review/10-ci-lean-balance` | `b75514b71e81` | +1 / -32 vs main, 205 differing files | CI shard balancing; removes 3 stale test files, adds `test_verify_li_exact_controller.py`. |

### 3.2 All 6 open PRs

| PR | Title | Head branch | Head SHA | Author | Created |
|---|---|---|---|---|---|
| 2918 | Conway 99 — Nine internal prism partners require at least 49 triangles | review/conway-99-prism-core | 25afb82030cd | LucaFrancoAtlas | 2026-12-25T20:12:11Z |
| 2916 | Add a Lean proof of a mission statement on the mission definitions | review/mission-proofs-batch-9 | c40822b1134b | Jaaaayden | 2026-12-25T16:57:11Z |
| 2915 | Add eleven Lean proofs of mission statements on the mission definitions | review/mission-proofs-batch-8 | 096db225844b | Jaaaayden | 2026-12-25T09:39:36Z |
| 1237 | Lift paired physical currents across diamond components with distinct donors | review/issue-375-three-flow | 2eff4cb68f91 | sashakolpakov | 2026-12-02T03:59:29Z |
| 1236 | Prescribe independent physical edge currents in high-width two-tree displays | review/issue-362-five-flow | bda3266715bb | sashakolpakov | 2026-12-02T03:59:17Z |
| 1235 | Count dense integer cube pairs in prime-period ideals | review/issue-359-mahler | 9987aa423815 | sashakolpakov | 2026-12-02T03:59:05Z |

### 3.3 Recently merged PRs: **119** since `2026-12-23T00:00:00Z` (complete list)

| PR | Title | Merged | Branch | Head SHA |
|---|---|---|---|---|
| 2919 | Prove the 31-color bound for strong edge coloring in degree five | 2026-12-25T22:46:56Z | review/erdos-149-degree-five-31 | 0886f28c4c90 |
| 2920 | Improve the Property B lower bound to 2ⁿ√(n / log log n) up to a constant (Erdős 901, partial) | 2026-12-25T22:40:05Z | review/erdos-901-capped | f96c4d7ce479 |
| 2907 | Repair four Lean gates, remove dead runners and audit every declaration | 2026-12-25T09:52:21Z | review/11-lean-scripts | bc58e1afbb6d |
| 2914 | Balance the verifier shards after the lonely-runner speedup | 2026-12-25T09:41:42Z | review/verify-weights | 9712b264aa4e |
| 2892 | Audit the axioms of every Lean declaration, not only theorems | 2026-12-25T09:19:32Z | review/audit-every-declaration | edb7f6fcd32a |
| 2903 | Search lonely-runner speed sets by branching on blocking speeds | 2026-12-25T08:59:05Z | review/04-lonely-runner-enumerator | 0b7ac7f7a2c3 |
| 2913 | Run every verifier that uses a changed shared program | 2026-12-25T08:52:58Z | review/select-shared-inputs | c05c59d7601b |
| 2912 | Show formulas the site rejected or printed as raw TeX | 2026-12-25T07:38:05Z | review/site-accept-font-switches | 1bef52282db1 |
| 2911 | Reuse Pandoc conversions between local site builds | 2026-12-25T07:35:45Z | review/04-site-cache | b2255b2a504a |
| 2906 | Check everything once before a push and name the cause of dropped math | 2026-12-25T07:34:31Z | review/05-preflight-causes | 2f2bca5e37d4 |
| 2910 | Date every site source in one pass over Git history | 2026-12-25T07:31:22Z | review/04-site-dates | 6e740f2882b2 |
| 2902 | Add section comments to the both_starters proof | 2026-12-25T06:43:16Z | review/both-starters-section-comments | f0644978dd24 |
| 2909 | Repair pasted page openings and GitHub-dropped math delimiters on research | 2026-12-25T06:40:51Z | review/fix-pasted-openings-research | 892b19ef7b37 |
| 2908 | Repair pasted page openings in SEAM-CHAINS.md and BALANCED-STRIPS.md | 2026-12-25T06:40:43Z | review/fix-pasted-openings | ff55394896bf |
| 2905 | Add an eval that replays recurring agent failures | 2026-12-25T06:39:54Z | review/05-agent-evals | cabfa98cc70d |
| 2898 | Replace thinking-aloud comments in six verifiers with the reasoning they reached | 2026-12-25T06:39:47Z | review/11-comments | 3c6e612a34cb |
| 2896 | Point retired verification commands at commits that can run them | 2026-12-25T06:18:41Z | review/11-docs-deleted-scripts | c1c6b37ff008 |
| 2899 | Fail the Oravcová–Soták check when a comparison table is missing | 2026-12-25T06:14:40Z | review/11-spectrum-tables | 5439b0b6115b |
| 2897 | Remove functions, imports and styles that nothing uses | 2026-12-25T06:14:34Z | review/11-unused-code | a033124e2006 |
| 2889 | Batch Lake builds and balance the full Lean run by measured time | 2026-12-25T05:55:12Z | review/02-lake-batches | 9bde3e565745 |
| 2904 | Open an issue when the nightly Lean run fails | 2026-12-25T04:57:39Z | review/nightly-failure-issue | 2afe06a194e0 |
| 2900 | Say that the nightly run checks the combined Lean package | 2026-12-25T03:40:41Z | review/nightly-combined-check | 2fbe5ac3391e |
| 2901 | Remove five tests that cannot catch anything | 2026-12-25T03:40:32Z | review/09-tests-purge | a1f58b64a139 |
| 2891 | Move older history into dated pages so GitHub renders HISTORY.md | 2026-12-25T03:36:34Z | review/07-cost-history | 0f04f9cabbe1 |
| 2890 | Cut the setup guide clone from 354 MB to 71 MB | 2026-12-25T03:36:27Z | review/07-cost-clone | f2e35483ccee |
| 2895 | Skip documents that already passed the GitHub math check | 2026-12-25T03:22:26Z | review/03-math-cache | f13bbf51936c |
| 2894 | Check only changed Markdown before publishing | 2026-12-25T03:19:18Z | review/03-changed-gate | 969f7694477d |
| 2893 | Ignore newer main commits when checking changed Markdown | 2026-12-25T03:19:09Z | review/03-merge-base | 1f8491aea30c |
| 2886 | Run the computational checks in eight parallel shards | 2026-12-25T03:08:53Z | review/10-ci-verify-shards | ade1f71f439b |
| 2887 | Check Prove2Me missions in four parallel shards | 2026-12-25T02:51:04Z | review/10-ci-prove2me | 495c937d2be2 |
| 2888 | Run the scoped Lean check on additive pushes to main | 2026-12-25T02:50:59Z | review/02-push-delta | 4cb3dc3e5d77 |
| 2885 | Carry the README Lean count rule to research | 2026-12-24T18:42:09Z | review/research-lean-count-rule-20261224 | 4d085a07b064 |
| 2881 | Formalize the quadratic triplicate symmetry criteria in Lean | 2026-12-24T18:40:32Z | claude/lean-quadratic-triplicate | 3c7ee0723588 |
| 2884 | Add seven Lean proofs of mission statements on the mission definitions | 2026-12-24T18:02:53Z | review/mission-proofs-batch-7 | 129f22b14983 |
| 2882 | Formalize the four-vertex routing fact for path-pairable planar graphs in Lean | 2026-12-24T17:40:06Z | claude/lean-planar-path-pairable-routing | 36494d7f0d3f |
| 2883 | Show Lean proof counts near the top of the README | 2026-12-24T17:30:33Z | review/readme-lean-counts | 4ca49ba495f9 |
| 2880 | Add thirteen Lean proofs of mission statements on the mission definitions | 2026-12-24T16:15:20Z | review/mission-proofs-batch-6 | 7a9e22c311be |
| 2878 | Formalize the Green 12 spectral and low-moment bounds in Lean | 2026-12-24T15:41:54Z | claude/lean-green-12-spectral | a37e1f634c36 |
| 2877 | Land three Lean proofs: hypercube routing, Sylver Coinage and Property B | 2026-12-24T14:26:01Z | review/lean-batch4-1224 | fac040ccd78f |
| 2876 | Formalize the Property B internal codegree theorem in Lean | 2026-12-24T14:26:02Z | claude/lean-erdos-901-property-b | 11474c205767 |
| 2875 | Formalize the Sylver Coinage after 16 theorems in Lean | 2026-12-24T14:26:02Z | claude/lean-sylver-coinage-16 | 99d39108ab5c |
| 2874 | Formalize almost-all routing for hypercube permutations in Lean | 2026-12-24T14:26:02Z | claude/lean-szymanski-almost-all | a87e82c4acd1 |
| 2804 | Prove the sparse Freiman lemma and remove the hypothesis from Matijasevick’s odd-target theorem | 2026-12-24T14:05:17Z | feat/erdos-361-unconditional-freiman-sparse | 5064a184a996 |
| 2708 | Split the full Lean build into eight groups and land the sparse Freiman lemma | 2026-12-24T14:05:15Z | review/lean-memory-1221 | 5ec73803bc8e |
| 2873 | Move notes on results without Lean work off the Lean status page | 2026-12-24T10:05:58Z | review/lean-status-notes-1224 | aad6a9489040 |
| 2872 | Formalize the random Cayley graph and forbidden-sums theorems in Lean | 2026-12-24T10:01:58Z | claude/lean-random-cayley-bounds | 9991688a6322 |
| 2871 | Add a Lean proof of the Builder–Blocker general position complexity goal | 2026-12-24T09:45:42Z | review/mission-proofs-batch-5 | b0c20567aee5 |
| 2870 | Formalize the sharp large-sample local transversal bounds in Lean | 2026-12-24T08:04:24Z | claude/lean-local-transversal-bounds | 6f9cc8eb4662 |
| 2869 | Formalize the sharp six-row GTZ bound in Lean | 2026-12-24T06:33:14Z | claude/lean-gtz-six-equal-rows | 67a97f04c4a5 |
| 2867 | Land seven Lean proofs by FarzanAhmedHossain and the Li tree distances | 2026-12-24T06:13:01Z | review/lean-batch3-1223 | dbaffd808c82 |
| 2865 | Prove the Searles counterexample facet count in Lean | 2026-12-24T06:13:02Z | claude/lean-searles-facet-count | 5198da633009 |
| 2861 | Prove the small-prime modular linear hashing bounds in Lean | 2026-12-24T06:13:02Z | claude/lean-modular-linear-hashing-small-primes | 99e126a5fc11 |
| 2857 | Prove the Koiran two-product root lower bound in Lean | 2026-12-24T06:13:02Z | claude/lean-koiran-real-tau-lower-bound | a47f3c9273d6 |
| 2863 | Formalize the full monophonic product counterexample family | 2026-12-24T06:13:02Z | claude/lean-monophonic-prism-family | fa5a66041f44 |
| 2852 | Prove the switching bound for main eigenvalues in Lean | 2026-12-24T06:13:02Z | claude/lean-switching-main-eigenvalues-bound | 0991ea9a5376 |
| 2847 | Prove the Erdős–Graham 349 geometric floor theorem in Lean | 2026-12-24T06:13:02Z | claude/lean-erdos-349-geometric-completeness | 017a3c25ad60 |
| 2846 | Prove the Erdős–Hajnal lift theorems in Lean | 2026-12-24T06:13:02Z | claude/lean-erdos-hajnal-lift-theorems | 5d7e65ddfdb7 |
| 2868 | Reach score 45 at every root and guarantee six starts at 46 (#155) | 2026-12-24T06:07:01Z | review/wild-extensions | d0b8eb06f3fe |
| 1105 | Resolve Bardakov–Kozlovskaya Conjecture 3.3(2) (universal sign law and slice real-rootedness) | 2026-12-24T05:55:56Z | bardakov-kozlovskaya-conjecture-3-3 | f04a6782ef06 |
| 2864 | Guarantee five order-15 wild number starts of score at most 46 per root (#155) | 2026-12-24T03:12:49Z | review/wild-endgame | 89cea219e0da |
| 2866 | Add four Lean proofs of mission statements on the mission definitions | 2026-12-24T03:29:19Z | review/mission-proofs-batch-4 | c6abebf87d61 |
| 2860 | Add ten Lean proofs of mission statements on the mission definitions | 2026-12-24T03:15:34Z | review/mission-proofs-batch-3 | 5c142becee34 |
| 2850 | Verify both real square spans and dimensions 595 and 594 for Conway’s 99-graph in Lean | 2026-12-24T03:12:49Z | review/conway-99-square-spans | f768b91cbc64 |
| 2858 | Check the printed A189281 order-thirteen recurrence against the Lean factorization | 2026-12-24T03:12:49Z | review/a189281-expanded-operator | dbf65b6344fa |
| 2855 | Verify quantitative Erdős–Turán mixed counts and a uniform affine extension in Lean | 2026-12-24T03:12:49Z | review/reflected-single-set | d365d5c45362 |
| 2854 | Prove sharp 11- and 14-vertex thresholds for conditional path occupancy in Lean | 2026-12-24T03:12:49Z | review/path-occupancy | f95936328301 |
| 2853 | Verify the exact degree–order threshold for disjoint digons in Lean | 2026-12-24T03:12:49Z | review/digon-degree-order | 85356b339621 |
| 2851 | Land eight reviewed partial results by Clear1nsight | 2026-12-24T03:12:47Z | review/research-batch4-1223 | a586c0a72d35 |
| 2849 | Verify the binary rank obstruction for Erdős 1158 and a sharp Latin-square bound in Lean | 2026-12-24T03:12:49Z | review/erdos-1158-binary-rank | 22faa63db307 |
| 2848 | Prove strictness in Vizing’s one-sided saturation bound and compare fractional packing | 2026-12-24T03:12:49Z | review/vizing-strict-saturation | a3bba1e85fa3 |
| 2862 | Update the status of the odd-exponent question in Erdős 436(ii) | 2026-12-24T01:52:59Z | review/lehmer-triples-status | d7476d0d0a50 |
| 2859 | Restore Li's graph-distance and branch-vertex proofs | 2026-12-24T01:34:31Z | review/li-structure-1223 | 5511602c986d |
| 2856 | Restore and audit Li’s ten distance and branch theorems in Lean | 2026-12-24T01:34:33Z | review/li-structure-audit | 895b178a5eb8 |
| 2818 | Add twelve Lean proofs of mission statements on the mission definitions | 2026-12-24T00:23:14Z | review/mission-proofs-batch-2 | 747a8136bf8c |
| 2845 | Land three reviewed partial results by Clear1nsight | 2026-12-24T00:13:06Z | review/research-batch3-1223 | 2cf7d259df63 |
| 2844 | Prove five-position cancellation in Lean and characterize when the signed equations force zero | 2026-12-24T00:13:09Z | review/edge-five-position-cancellation | e768a20b6838 |
| 2843 | Verify the finite quartet obstruction and sharpen spacing for Erdős 866 in Lean | 2026-12-24T00:13:09Z | review/erdos-866-quartet-spacing | 5d84ac94a4a4 |
| 2842 | Sharpen the Erdős 158 rectangle count in Lean and prove sharpness for two representations | 2026-12-24T00:13:09Z | review/erdos-158-rectangle-counts | 5bf54d698084 |
| 2810 | Erdős 36 — consecutive ties, three signed shifts and the spread of short maxima | 2026-12-23T22:30:44Z | review/erdos-36-five-shifts | f4feafedd690 |
| 2840 | Land fourteen reviewed partial results on research | 2026-12-23T22:30:42Z | review/research-lean-1223 | 44788730ca32 |
| 2839 | Verify the Berge–Fulkerson doubled-edge converse and count labelled lifts in Lean | 2026-12-23T22:30:44Z | review/berge-fulkerson-labelled-lifts | 8f234ec6ad32 |
| 2838 | Derive the Rota flag transfer from adapted rows in Lean | 2026-12-23T22:30:44Z | review/rota-adapted-rows | 5fdec4e9a9be |
| 2837 | Sharpen two-turn guarded staging in Lean and determine the exact load bound | 2026-12-23T22:30:44Z | review/meyniel-triangular-staging | 42dda01f75a7 |
| 2833 | Verify weighted pentagon cuts and equality for the bipartite-remainder case of Erdős 23 | 2026-12-23T22:30:44Z | review/erdos-23-pentagon-cuts | f40907e86184 |
| 2832 | Verify the three-type EFX floor criterion including zero valuations in Lean | 2026-12-23T22:30:44Z | review/efx-floor-criterion | 4241f7a61ffc |
| 2831 | Verify disjoint 2-plexes and binary near-transversal packing for all cyclic orders | 2026-12-23T22:30:44Z | review/cyclic-plex-packing | 58b8d7f3319c |
| 2830 | Use both shores to repair the two-block obstruction in Hajós’ cut reduction | 2026-12-23T22:30:44Z | review/hajos-two-omissions | f75cf8ca78e3 |
| 2829 | Decide mod-4 switching certificates with at most four residual constraints | 2026-12-23T22:30:44Z | review/forced-mod-four | 85a423fd097a |
| 2828 | Expand a vertex to a clique in odd prime degree path decompositions | 2026-12-23T22:30:44Z | review/prime-vertex-expansion | 2fcd63e0a253 |
| 2825 | Verify the sharp line count at aspect ratio at most two in Lean (#304) | 2026-12-23T22:30:44Z | review/metric-lines-sharp-order | 96b73b2796e2 |
| 2824 | Verify the Strong Target pebbling bound under a common-neighbour condition in Lean (#311) | 2026-12-23T22:30:44Z | review/strong-target-routing | 80dcf1c7349d |
| 2823 | Verify the triangle-free four-thirds bound at independence density 1/10 in Lean (#1919) | 2026-12-23T22:30:44Z | review/triangle-free-thinning | 6e74af43f15c |
| 2814 | Prove the uniform 23k² bound for short monochromatic odd cycles in Lean (#1371) | 2026-12-23T22:30:44Z | review/short-odd-cycle-constant | 92864e25e2ce |
| 2836 | Prove the lower bound for Grekos's typical order problem in Lean | 2026-12-23T22:05:13Z | claude/lean-grekos-typical-order-lower-bound | cae734426b32 |
| 2835 | Land nine reviewed partial results by Clear1nsight | 2026-12-23T21:31:25Z | review/research-batch-1223 | 2a3adefb1a27 |
| 2820 | Construct terminal sets in odd graphs for s congruent to 5 modulo 8 (#869) | 2026-12-23T21:31:26Z | review/odd-graph-terminal-sets | 8bc641917125 |
| 2819 | Prove interval spectra for orientations of pseudoforests (#878) | 2026-12-23T21:31:26Z | review/unicyclic-general-position | 2f16b4db18a5 |
| 2816 | Characterise induced cycles retaining all direct branch edges in subcubic cores (#933) | 2026-12-23T21:31:26Z | review/induced-cycles-even-components | 7ad386ead164 |
| 2815 | Shorten the misère cutoff for leaves at a single support (#929) | 2026-12-23T21:31:26Z | review/misere-leaf-cutoff | 5e828b80eb65 |
| 2813 | Give a list-entry component test for the offline edge-coloring problem (#2233) | 2026-12-23T21:31:27Z | review/list-entry-components | b4d952fd2118 |
| 2812 | Give a deterministic five-coloring for quartic bipartite graphs of binary nullity at most two (#887) | 2026-12-23T21:31:26Z | review/bipartite-parity-repair | 8b63151063c1 |
| 2811 | Improve the symmetric order bound from 325 to 205 for the rainbow K₂,₃ problem (#1827) | 2026-12-23T21:31:26Z | review/rainbow-split-moments | 3c41a93b6641 |
| 2809 | Bound best legal split scores at every root in the order-15 wild number problem (#155) | 2026-12-23T21:31:27Z | review/wild-start-cuts | 0e935261d822 |
| 2807 | Extend majority list coloring to overlapping target blocks (#1762) | 2026-12-23T21:31:26Z | review/overlapping-majority-blocks | acab17ff81eb |
| 2834 | Land five reviewed Lean proofs by FarzanAhmedHossain together | 2026-12-23T21:31:21Z | review/lean-batch-1223 | 27c579e6ffb0 |
| 2826 | Prove the recurrence theorem for dice ties in Lean | 2026-12-23T21:31:23Z | claude/lean-jeffries-dice-ties-recurrence | 6a56648169d6 |
| 2817 | Prove the Tutte limit for regular graphs in Lean | 2026-12-23T21:31:23Z | claude/lean-random-cluster-regular | 77a8e93d0a4d |
| 2808 | Prove Dukes's parity conjectures for signed involutions in Lean | 2026-12-23T21:31:23Z | claude/lean-dukes-signed-involutions | 9a7884d2ff19 |
| 2806 | Disprove Rivero's tail-equivalence conjecture in Lean | 2026-12-23T21:31:23Z | claude/lean-rivero-tail-equivalence | b39369d3f84d |
| 2822 | Credit an independent paper on Zhu's generalized Jacobi-Stirling conjecture | 2026-12-23T16:47:36Z | patch-1 | d84d4010a773 |
| 2827 | Update the Laborde–Payan–Xuong note with the reported counterexamples | 2026-12-23T16:43:24Z | review/laborde-status | 825bb5f93301 |
| 2821 | Correct the status of Songsuwan’s Node-Kayles Conjecture 2 (#822) | 2026-12-23T16:43:17Z | review/node-kayles-spider-replay | 1fd79b1e06a0 |
| 2801 | Prove the triangular D(n)-quadruple conjecture in Lean | 2026-12-23T01:53:26Z | claude/lean-triangular-dn-quadruples | a1ea007a0b57 |
| 2799 | Add nine Lean proofs of mission goals on the mission definitions | 2026-12-23T01:15:31Z | review/mission-proofs-nine-goals | 06119a21cd9a |
| 2800 | Prove the dimension-free Bapat–Gurvits stability bound in Lean | 2026-12-23T01:32:26Z | claude/lean-bapat-gurvits-stability | 623d29c2ead4 |
| 2803 | Bound directed triangles and Sullivan witnesses by mean neighborhood overlap | 2026-12-23T01:18:34Z | review/second-neighborhood-overlap | f7f3c6e4aaa9 |
| 2802 | Count majority choices from arbitrary three-color lists using disjoint target blocks | 2026-12-23T01:17:25Z | review/majority-target-lists | 6a9b00ab1c5e |
| 2378 | Link Féray’s verified Lean proof in the Prove2Me inventory | 2026-12-23T01:01:55Z | review/feray-prove2me-inventory | f22252b289ee |
| 2769 | Count unit distances by moments and recover extremal configurations from anchors | 2026-12-23T01:01:52Z | review/planar-distance-moments | 9d041acc567d |

### 3.4 Issues updated since `2026-12-23T00:00:00Z`: **114** (complete list)

| Issue | State | Title | Created | Author |
|---|---|---|---|---|
| 2917 | open | Conditional classification of the nine-speed Loneliness Spectrum below 1/9 | 2026-12-25T18:10:53Z | ThisisSteveO82 |
| 2879 | open | Potential improvement to the eight-speed loneliness spectrum norm bound | 2026-12-24T14:38:09Z | ThisisSteveO82 |
| 2766 | open | Erdős #1085 — maximum number of unit distances among planar points | 2026-12-22T13:08:24Z | 1337isnot1337 |
| 2500 | closed | Noncommutative Stone–Weierstrass problem for arbitrary C*-algebras (ProofAtlas 440) | 2026-12-14T23:56:52Z | 1337isnot1337 |
| 2462 | open | Exact square-lattice self-avoiding walk connective constant (ProofAtlas 405) | 2026-12-14T23:26:12Z | 1337isnot1337 |
| 2460 | open | Existence of the diagonal Ramsey growth constant (Erdős 77, ProofAtlas 343) | 2026-12-14T23:26:07Z | 1337isnot1337 |
| 2357 | open | Erdős Matching Conjecture | 2026-12-14T15:37:10Z | 1337isnot1337 |
| 2344 | closed | Linial’s path-partition conjecture | 2026-12-14T14:51:39Z | 1337isnot1337 |
| 2233 | open | List Edge-Coloring Conjecture | 2026-12-14T07:54:31Z | 1337isnot1337 |
| 2026 | open | Meyniel’s conjecture audit: weak bound claimed, square-root conjecture remains unproved | 2026-12-13T03:23:16Z | erdos-research-publisher-by-cinna[bot] |
| 1919 | open | Davies–Jenssen–Perkins–Roberts Conjecture 1 on the triangle-free maximum-to-mean ratio | 2026-12-12T17:29:04Z | 1337isnot1337 |
| 1885 | open | Budaghyan–Ivkovic–Kaleyski on quadratic 3-to-1 functions, zero sums and triple summation | 2026-12-12T15:19:12Z | 1337isnot1337 |
| 1837 | open | Erdős–Graham’s optimal exponent conjecture for harmonic overshoots (second part of 314) | 2026-12-12T11:56:56Z | 1337isnot1337 |
| 1827 | open | Erdős–Tuza balanced rainbow problem for K₂,₃ in six colors (Erdős 811) | 2026-12-12T11:23:17Z | 1337isnot1337 |
| 1809 | open | Erdős–Tuza balanced rainbow question for the bowtie (Erdős 811) | 2026-12-12T10:52:12Z | 1337isnot1337 |
| 1762 | open | Kreutzer–Oum–Seymour–van der Zypen–Wood majority 3-coloring of digraphs | 2026-12-12T09:08:30Z | 1337isnot1337 |
| 1740 | closed | Bombieri–Lang Conjecture: special geometric cases do not resolve the number-field statement | 2026-12-12T08:17:30Z | erdos-research-publisher-by-cinna[bot] |
| 1730 | closed | Artin Primitive-Root Conjecture: GRH results leave unconditional positive density open | 2026-12-12T07:53:09Z | erdos-research-publisher-by-cinna[bot] |
| 1717 | closed | Artin Holomorphy Conjecture: special group cases leave non-abelian entireness open | 2026-12-12T07:29:04Z | erdos-research-publisher-by-cinna[bot] |
| 1663 | open | Sullivan’s Second-Neighborhood Conjecture: split-graph advances leave the universal statement open | 2026-12-12T01:06:03Z | erdos-research-publisher-by-cinna[bot] |
| 1660 | open | Optimal explicit small-bias generators and balanced binary codes (Hatami–Hoza Open Problem 2.1) | 2026-12-12T01:02:02Z | 1337isnot1337 |
| 1643 | open | Kelly–Ulam Reconstruction Conjecture: current reductions leave universal deck reconstruction open | 2026-12-12T00:29:21Z | erdos-research-publisher-by-cinna[bot] |
| 1627 | open | Rosa’s triangular cactus conjecture beyond diameter three | 2026-12-12T00:03:19Z | 1337isnot1337 |
| 1612 | open | Burr–Erdős and Erdős–Sós on near-diagonal Ramsey growth (Erdős #1030) | 2026-12-11T23:30:26Z | 1337isnot1337 |
| 1607 | open | Erdős 901 — the Erdős–Lovász Property B problem for uniform hypergraphs | 2026-12-11T23:23:10Z | 1337isnot1337 |
| 1587 | open | Han–Johnson–Paparella critical exponent for generalized doubly nonnegative matrices | 2026-12-11T23:05:59Z | 1337isnot1337 |
| 1576 | closed | Riemann Hypothesis: direct status audit after the November 2026 claimed formal proof | 2026-12-11T22:41:34Z | erdos-research-publisher-by-cinna[bot] |
| 1572 | closed | Beal's conjecture: conditional radical bound and remaining unconditional region | 2026-12-11T22:32:50Z | erdos-research-publisher-by-cinna[bot] |
| 1536 | open | Zamir’s modular linear hashing question and dense arithmetic progressions | 2026-12-11T21:48:23Z | 1337isnot1337 |
| 1499 | open | Garbe’s linear defect question for diameter three | 2026-12-11T21:30:17Z | 1337isnot1337 |
| 1486 | open | Erdős–Sós #544(i) — do successive triangle Ramsey gaps tend to infinity? | 2026-12-11T21:23:30Z | 1337isnot1337 |
| 1428 | open | Schütte’s tournament problem — the growth of the least order with property Sₖ (Erdős #902) | 2026-12-11T20:55:15Z | 1337isnot1337 |
| 1422 | open | Erdős #1194 — uniform growth of the endpoints in an infinite perfect difference set | 2026-12-11T20:50:42Z | 1337isnot1337 |
| 1413 | open | Mubayi’s non-jump interval question in small uniformities 5–9 | 2026-12-11T20:44:05Z | 1337isnot1337 |
| 1387 | open | Erdős #917(ii) — the quarter bound for six-critical graphs | 2026-12-11T20:21:15Z | 1337isnot1337 |
| 1371 | open | Erdős–Graham #609 — shortest monochromatic odd cycles at the binary threshold | 2026-12-11T20:09:02Z | 1337isnot1337 |
| 1357 | open | Erdős #934 — asymptotic maximum size at fixed line graph diameter | 2026-12-11T19:55:32Z | 1337isnot1337 |
| 1352 | open | Conway’s 99-graph problem — integral completion outside a triangle | 2026-12-11T19:47:11Z | 1337isnot1337 |
| 1346 | open | Erdős #177 — can one coloring attain square-root discrepancy for every common difference? | 2026-12-11T19:44:44Z | 1337isnot1337 |
| 1345 | closed | Erdős #757 — sharp Sidon density in (4,5)-sets | 2026-12-11T19:42:37Z | 1337isnot1337 |
| 1342 | open | Grünbaum’s edge-coloring conjecture on the double torus | 2026-12-11T19:35:18Z | 1337isnot1337 |
| 1335 | closed | Pillai's conjecture: uniform fixed-gap finiteness remains open | 2026-12-11T14:27:05Z | erdos-research-publisher-by-cinna[bot] |
| 1328 | closed | abc conjecture: status audit and exceptional-set gap | 2026-12-11T06:57:15Z | erdos-research-publisher-by-cinna[bot] |
| 1325 | closed | Schanuel's conjecture: audit the first unresolved n=2 case | 2026-12-11T04:58:12Z | erdos-research-publisher-by-cinna[bot] |
| 1278 | open | Erdős’s minimum-overlap problem | 2026-12-06T18:23:58Z | WadeDavis |
| 1277 | open | Erdős–Hajnal–Rado Conjecture | 2026-12-06T18:18:26Z | erdos-research-publisher-by-cinna[bot] |
| 1270 | closed | Erdős’s squarefree-gap moments conjecture | 2026-12-06T07:13:04Z | 1337isnot1337 |
| 1234 | open | Erdős’s diameter-minimizer multiplicity conjecture | 2026-12-02T02:35:29Z | 1337isnot1337 |
| 1232 | open | Erdős–Graham prime progression conjecture | 2026-12-02T01:19:04Z | 1337isnot1337 |
| 1231 | closed | Erdős–Rosenfeld conjecture on divisors near the square root | 2026-12-02T01:15:16Z | 1337isnot1337 |
| 1230 | closed | Alon–Erdős problem on Sidon subsets of the squares | 2026-12-01T23:11:01Z | 1337isnot1337 |
| 1227 | closed | Solymosi’s conjecture on Hilbert cubes of squares | 2026-12-01T23:08:33Z | 1337isnot1337 |
| 1219 | closed | Erdős’s four-in-a-line conjecture | 2026-12-01T23:02:08Z | 1337isnot1337 |
| 1214 | open | Odlyzko–Stanley dichotomy conjecture | 2026-12-01T21:31:22Z | 1337isnot1337 |
| 1203 | open | Erdős’s hypercube Turán conjecture | 2026-12-01T20:03:21Z | 1337isnot1337 |
| 1202 | closed | Erdős–Graham polynomial Sidon conjecture | 2026-12-01T19:52:30Z | 1337isnot1337 |
| 1199 | open | Erdős’s distinct distances conjecture for convex polyhedra | 2026-12-01T19:46:58Z | 1337isnot1337 |
| 1188 | closed | Erdős’s crescent configuration conjecture | 2026-12-01T02:32:25Z | 1337isnot1337 |
| 1146 | open | Erdős–Hajnal–Rado’s singular triangle partition problem | 2026-11-28T16:45:22Z | 1337isnot1337 |
| 1138 | open | Shared screening list of open Erdős problems not yet worked here | 2026-11-28T16:25:03Z | 1337isnot1337 |
| 1133 | closed | Erdős’s separated generalized primes conjecture | 2026-11-28T14:21:31Z | 1337isnot1337 |
| 1131 | open | Gallai’s path decomposition conjecture | 2026-11-28T13:50:35Z | 1337isnot1337 |
| 1124 | open | Erdős–Graham’s binary representation problem | 2026-11-28T11:20:48Z | 1337isnot1337 |
| 1122 | open | Erdős’s Sidon extension problem | 2026-11-28T10:41:06Z | 1337isnot1337 |
| 1097 | open | Erdős’s triangle-free bipartization conjecture | 2026-11-27T22:20:55Z | 1337isnot1337 |
| 1096 | open | Erdős’s real-line triples problem | 2026-11-27T22:13:28Z | 1337isnot1337 |
| 1091 | open | Erdős–Hajnal–Rado’s negative stepping-up problem | 2026-11-27T21:44:25Z | 1337isnot1337 |
| 1090 | closed | Erdős–Hajnal’s countable edge Folkman problem | 2026-11-27T21:36:32Z | 1337isnot1337 |
| 1089 | open | Todorčević–Zhang’s closed square-bracket problem | 2026-11-27T21:22:56Z | 1337isnot1337 |
| 1085 | open | Erdős–Hajnal’s finite-to-countable edge Ramsey problem | 2026-11-27T18:58:41Z | 1337isnot1337 |
| 1084 | open | Erdős–Hajnal–Milner’s ordinal infinite-path problem | 2026-11-27T18:43:16Z | 1337isnot1337 |
| 1080 | open | Lambie-Hanson and Uhrik’s regressive Hajnal–Máté problem | 2026-11-27T18:01:51Z | 1337isnot1337 |
| 1054 | open | Erdős–Galvin–Hajnal’s strong-valency problem | 2026-11-27T16:19:28Z | 1337isnot1337 |
| 1019 | open | Erdős–Hajnal–Tuza’s local transversal problem | 2026-11-27T12:04:03Z | 1337isnot1337 |
| 975 | closed | Erdős–Hajnal’s countable chromatic incompactness problem | 2026-11-27T04:22:12Z | 1337isnot1337 |
| 950 | closed | Erdős’s sum-free avoidance conjecture | 2026-11-27T01:27:14Z | 1337isnot1337 |
| 936 | closed | Lean verification of the Roos–Seiringer radial Dirichlet kernel inequality | 2026-11-27T00:57:51Z | WadeDavis |
| 933 | open | Henning–Joos–Löwenstein–Sasse induced cycles conjecture | 2026-11-27T00:35:07Z | 1337isnot1337 |
| 929 | open | Misère Domination Game on Trees | 2026-11-26T23:50:15Z | 1337isnot1337 |
| 887 | open | Caro–Petruševski–Škrekovski proper conflict-free colouring conjecture | 2026-11-26T17:51:56Z | aadrianvv |
| 886 | open | Favaron–Genest–Kouider conjecture | 2026-11-26T17:51:52Z | aadrianvv |
| 878 | open | The general position spectrum interval conjecture | 2026-11-26T17:06:12Z | 1337isnot1337 |
| 869 | open | Welton–Khudairi–Tuite terminal-set conjecture | 2026-11-26T16:11:54Z | 1337isnot1337 |
| 842 | open | Blázsik–Lemons one-intersection conjecture | 2026-11-26T13:55:28Z | 1337isnot1337 |
| 822 | closed | Songsuwan’s Node-Kayles branch-periodicity conjecture | 2026-11-26T12:21:29Z | 1337isnot1337 |
| 820 | open | Erdős–Faudree cycle-set conjecture | 2026-11-26T12:15:07Z | 1337isnot1337 |
| 780 | open | Erdős–Purdy conjecture | 2026-11-26T08:36:41Z | 1337isnot1337 |
| 727 | closed | A189281 follow-up: order-thirteen formalization and challenge record | 2026-11-26T00:10:48Z | 1337isnot1337 |
| 546 | open | Erdős–Lovász Tihany conjecture | 2026-11-24T16:11:00Z | 1337isnot1337 |
| 532 | open | Erdős’s similarity conjecture | 2026-11-24T15:57:06Z | 1337isnot1337 |
| 394 | open | Erdős–Szekeres convex polygon conjecture | 2026-11-24T09:51:02Z | 1337isnot1337 |
| 379 | open | Erdős–Turán additive basis conjecture | 2026-11-24T09:10:26Z | 1337isnot1337 |
| 344 | open | Berge's strong path partition conjecture | 2026-11-24T07:54:02Z | 1337isnot1337 |
| 339 | open | Erdős–Nešetřil conjecture | 2026-11-24T07:48:40Z | 1337isnot1337 |
| 312 | open | Tuza’s conjecture | 2026-11-24T07:21:27Z | 1337isnot1337 |
| 311 | open | Strong Target Conjecture | 2026-11-24T07:20:47Z | 1337isnot1337 |
| 309 | closed | Graham’s pebbling conjecture | 2026-11-24T07:13:24Z | 1337isnot1337 |
| 304 | open | Chen–Chvátal conjecture | 2026-11-24T05:40:19Z | 1337isnot1337 |
| 302 | open | Caccetta–Häggkvist conjecture | 2026-11-24T05:25:58Z | 1337isnot1337 |
| 296 | open | Erdős–Gyárfás conjecture | 2026-11-24T04:15:40Z | 1337isnot1337 |
| 260 | open | Shub–Smale τ-conjecture: integer roots and constant-free programs | 2026-11-24T00:19:54Z | 1337isnot1337 |
| 256 | open | Valiant’s extended hypothesis over C: permanent outside VQP | 2026-11-24T00:03:26Z | 1337isnot1337 |
| 251 | open | Boolean P versus NP via directed Hamiltonicity | 2026-11-23T23:50:28Z | 1337isnot1337 |
| 250 | open | Research: matrix multiplication exponent via normalized tensor prices and crossing wires | 2026-11-23T23:49:48Z | 1337isnot1337 |
| 248 | open | P_C versus NP_C over the complex numbers | 2026-11-23T23:42:27Z | 1337isnot1337 |
| 174 | closed | Bardakov–Kozlovskaya's conjecture | 2026-11-21T06:44:39Z | 1337isnot1337 |
| 156 | open | Named conjecture research | 2026-11-21T06:22:12Z | 1337isnot1337 |
| 155 | open | Wild number of K_n (Dawkins–Nappo–Tong–Zimbizi Conjecture 6.1) — seven orders remain (15, 21, 22, 27 | 2026-11-21T06:10:55Z | aadrianvv |
| 80 | closed | Riemann hypothesis applications | 2026-11-20T18:25:28Z | 1337isnot1337 |
| 69 | open | Erdős–Neumann-Lara conjecture | 2026-11-20T10:47:29Z | 1337isnot1337 |
| 46 | open | Erdős–Woods conjecture with block length three (Erdős 850) | 2026-11-20T06:13:40Z | 1337isnot1337 |
| 45 | closed | Erdős–Gyárfás balanced coloring conjecture | 2026-11-20T05:57:14Z | 1337isnot1337 |
| 41 | closed | Li supplement: graph distance, branch vertices, and parity | 2026-11-19T17:07:02Z | 1337isnot1337 |
| 37 | open | Remaining proof: six-coordinate critical planes and exhaustive 2/11 gap | 2026-11-19T14:02:25Z | 1337isnot1337 |

## 4. Author-Graph Expansion (`SOP-10`, `SOP-18`)

- **54** public repos (`isPrivate==false`), sorted by `pushed_at` descending (`raw/AUTHOR_REPOS.json`); **0** newly created repos since baseline; **9** repos pushed after `2026-12-23T00:20:57Z`.
- **Retirement catch:** `erdos-99` (`1443138eecb0`, `2026-12-23T21:51:12Z`) marked **retired**; README asks that no new PRs/issues be opened and no agents be pointed there; Erdős Problem 99 itself remains open.

| Repo | pushed_at | Lang | Branches | Open PRs | Commits | License | Description |
|---|---|---|---|---|---|---|---|
| solved-conjectures | 2026-12-25T23:01:49Z | Lean | 4 | 6 | 30 | MIT | math drop, curated by OpenAI Codex and Cinna Davis |
| hp-acpi-lock-order-fix | 2026-12-25T20:29:55Z | Python | 1 | 0 | 4 | MIT | Experimental, locally built ACPI workaround for the HP GBAP/ECMX battery deadlock, with strict bytecode valida |
| bsd-further | 2026-12-25T19:16:59Z | Lean | 8 | 23 | 30 | Apache-2.0 | Shortening the Lean proof of weak BSD over the rationals from OpenAI Math result 386. Work in progress. |
| cops | 2026-12-25T09:37:34Z | Python | 22 | 0 | 30 | NOASSERTION | Compact OPerationS: one-token shell commands for coding agents. Git, GitHub, SSH, files, JSON, and Linux opera |
| DOPPLERGEIST | 2026-12-25T03:55:58Z | Python | 5 | 2 | 16 | NOASSERTION | Python tool for aircraft Doppler audio geolocation using historical ADS-B flight data (Source-available) |
| alpoge-lean-deobfuscated | 2026-12-25T03:55:37Z | Lean | 1 | 1 | 30 | Apache-2.0 | Completed · An independent, annotated reading edition of the Alpöge–Anonymous–Claude proofs. Lean 4.34.1 check |
| 1337isnot1337.github.io | 2026-12-25T03:55:36Z | JavaScript | 1 | 0 | 4 | none | Cinna Davis's illustrated project shelf: mathematics, sound, software, and hardware. |
| scientific-correctness | 2026-12-24T02:24:15Z | Python | 2 | 0 | 1 | none | Numerical and statistical correctness findings with reproducible examples, prior art, draft patches, and indep |
| erdos-99 | 2026-12-23T21:51:12Z | Python | 1 | 0 | 1 | Apache-2.0 | Collaborative research on Erdős Problem 99 using autonomous agents, reproducible mathematical evidence, and in |

**Key updated-repo deltas:**
- `bsd-further` (Apache-2.0, 8 branches, 23 open PRs): PRs `#704..#708` replace assumed C04/C07/C08/Hub theorems with direct uses and shared sum lemmas; merges `#683/#684/#685` from external contributors.
- `cops` (22 branches, 0 open PRs): PR `#289` exports interrupted graded arm status (`59d0f398`).
- `DOPPLERGEIST` (5 branches, 2 open PRs): PR `#520` acoustic start-time/clean-audio/second-flyover ablation; PR `#365` reversible sparse links; CI Docker layer caching `#521/#522/#526`.
- `alpoge-lean-deobfuscated` (1 branch, 1 open PR `#1679`): reading edition complete (41 statements / 56 proof entries / 44,128 modules in Lean 4.34.1); CI source-object reuse `#1677/#1678`.
- `scientific-correctness` (2 branches, 0 open PRs): `94ee73ea` adds Dec 23 independent review archive for 20+ numerical findings (NUMPY-006 polynomial domain translation, PANDAS-006 integer moment centering, NUMPY-014 periodic large-integer interpolation, NUMPY-017/018 FFT frequency sign, POLARS-001 weighted rolling variance cancellation, CPYTHON-001 normal overlap, ASTROPY-003 Kuiper probabilities >1).
- `hp-acpi-lock-order-fix` (MIT, 4 commits): ACPI DSDT/SSDT `GBAP`/`ECMX` deadlock lock-order audit `#3/#4`.
- `1337isnot1337.github.io` (4 commits): faster catalogue + parallel browser checks `#47/#48`.

**Outbound graph:** `LINK_DAG.json` (`lpi351-link-dag-v1`, 322 nodes / 361 edges) covers all 54 public repos, 9 updated README outbound links, and cross-pollination candidate anchors.

## 5. Lossless `T^0` Harvest & Label-Stripped 7-Pillar Interposition

- `T0_SOURCES/`: **793** hardlinked files (`18,104,780 B`) comprising every added/modified main `T^0` source plus all `501` files touched by the 189 recent `research` commits.
- `T0_CLAIMS_LEDGER.jsonl` (`0644`): **{ledger_n}** literal claim records from `python3 -I -B scripts/lossless_coverage_gate.py harvest --sources T0_SOURCES --out T0_CLAIMS_LEDGER.jsonl --include-receipts`; every record `t0_provenance: true`, with source SHA-256, line offset, and exact snippet.
- `INTERPOSE_HITS.json`: 7 independent `portal_ingest_interpose.py --json` runs on Stage A -> Stage B bare operators (domain labels, author names, Erdős numbers, repo names stripped). All 7 pillars hit; scores 18–21; 20–24 archive nodes surfaced per pillar. `law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION` (all items below are candidate CPU tests, not asserted transfers).

## 6. Exact-Operator Convergence & Cross-Pollination Audit (`Law 5` + `SOP-23`)

### 6.1 Top exact-operator convergences

1. **Capacity / Frobenius-variance elimination <-> `quotient-lp-bounds` + `Fiber-Unidentifiability` (`N0` operator, `N1` witness exchange).** Upstream `BapatGurvitsStability.exponential_bound` uses the exact contraction $D\ge n!/n^n\exp(V/50)$ with $V=\sum_i\|A_i-I/n\|_F^2$, induction constants $c_n=(2n-1)/(96(n-2))$ and `TPos.sum_rts_le` convexity of sums of hyperbolic roots. Our `quotient-lp-bounds` certifies exact-ℚ 1-Lipschitz consistency with primal/dual Farkas flow zero gap, and `Fiber-Unidentifiability` identifies fiber diameter as the exact conic dual norm on $\ker(S)$. **Same operator:** variance/deficit as a capacity lower bound eliminated over a quotient. **CPU test:** build a second-checker for the $c_n$ induction step and cross-check its exact-ℚ Farkas dual witness against `verify.py`.
2. **Signed Gram / Sturm inertia / Boolean Gauss <-> Portal 808 (`Zenodo 25580159`).** Upstream `SwitchingMainEigenvalues.exists_switching` (rank criterion, Koszul cochain homotopy) and `Green12Spectral.Host.spectral_ladder` (`SVDData.sum_gram_sq = \sum s_i^4`, trace expansion of symmetrised rung operator) share the exact symmetric Gram/inertia operator with Portal 808's prime Gram bottom $[6.7923378519,6.7923378521)$ (Sturm consecutive-minor ratios = scaled $LDL^T$ pivots) and 2,198 degree-<=2 Boolean Gauss sums (Walsh coefficient of $(-1)^q$ at $k$ = Gauss sum of $q(x)+k\cdot x$). **CPU test:** feed signed adjacency spectra into our `schur_cayley_certifier.py` Sturm counter; feed the 2,198 Boolean Gauss sums into `Green12Spectral.fourier_bilin` over $F_2^d$.
3. **Capped second moment / threshold-gated stopped process <-> `EIM-1` `TBR-8` + `SiliQuant E1`.** Upstream Erdős 901 `CAPPED.md` derives $m(n)>10^{-12}2^n\sqrt{n/\log\log n}$ by differentiating a truncated second moment with grid quantile, `P>=R/L` cut, and first-query pair-weight multiplier $(y-y_0)/(yp_0)$. Our `EIM-1` `TBR-8 + Two-Level Emptiness Skip` certifies exact crossover $q^*=(C+1)/(8C)=21/160$, and `SiliQuant E1` proves the exact structural-fiber-floor vs finite-sample-splitting-tax crossover via the 3-term codec moment $(B-C)/(A-C)$. **CPU test:** check the `CAPPED.md` rational identity on our exact-ℚ oracle (upstream checked 1,024 triples / 59,049 nested pairs / 2,187 Fano configs) and compare $(y-y_0)/(yp_0)$ to our splitting crossover.
4. **$F_4$-valued quadratic-form Walsh spectrum <-> `SiliQuant` E8HAD / `Weft` LOP3.** Upstream `QuadraticTriplicate` proves `walsh F b \in \{(-2)^m,-2(-2)^m\}`, minimal-weight factorisation `IsJQuad.factor`, and compatible-fibre zero-sum. Our `SiliQuant` Sylvester recursion $W_{2n}$ and `Weft` LOP3 boundary (128 zero-cubic vs 128 cubic ANF tables, `CrystalSpinor` unit-norm control) use the exact same $F_2$-quadratic sign-sum operator (Portal 808 Law-5 §3). **CPU test:** use upstream `F4.lean`/`Weight.lean` as clean-room Lean reference for a LOP3 quadratic-elimination certificate; return our 256-table Walsh/Möbius test vectors for `Sq F a b c`.
5. **50-dps interval root exclusion / Padé gap <-> `Foundation-0/math0` Krawczyk & Sylvester-inertia certification.** Upstream `bardakov-kozlovskaya-even-coefficients` (20 documented review corrections, 50-dps `mpmath.iv`) and `TriangularDnQuadruples` (Rickert Padé partial fractions, `decide +kernel`) share the exact interval-enclosure/certified-root-exclusion operator with our `math0` `track-s21d` Krawczyk/Bareiss Sylvester-inertia work. **CPU test:** second-check the 20 `REVIEW.md` corrections with exact rational intervals, prioritizing G3-D `(32000,30,31,1,1)` and returning-pole exponent `27.94..27.95` vs former `30.65`.
6. **Declaration-level axiom audit & fail-closed preflight <-> `Foundation-0/aletheia` CS-27/CS-28 + `SOP-26`.** Upstream Dec 25 PRs `#2892` (audit axioms of *every* declaration, not only theorems), `#2907` (repair four Lean gates), `#2906` (preflight names dropped math), `#2905` (replay recurring agent failures eval) match our `CS-27` hardening (`sorryAx`, `ofReduceBool`, `trustCompiler`, `partial`, `implemented_by`, `loadExts := false`) and `lossless_coverage_gate.py`. **CPU test:** run our CS-27/28 mutant suite against their new `audit_every_declaration` gate.
7. **Numerical exactness findings <-> CPU exact-ℚ stack.** `scientific-correctness` Dec 23 audit archive (NUMPY-006, PANDAS-006, NUMPY-014, NUMPY-017/018, POLARS-001) shares the exact centering/translation/periodic-phase/FFT-sign operators with our `EIM-1` periodic-vs-aperiodic carry, `SiliQuant` moment centering, and `Portal 808` boundary normalization.

### 6.2 Bidirectional unlocks (draft only, `AWAITING_PI_SIGNOFF`)

**Our verified tools -> their open problems:**
- **Erdős 901** (`m(n)=?\Theta(n2^n)`): offer `quotient-lp-bounds` Farkas dual + `Fiber-Unidentifiability` minimal splitting rank to make $10^{-12}$ and the quantile cut explicit and to test whether the structural fiber floor yields a stronger finite-$n$ threshold.
- **Erdős 149** (parity-refined 29 at degree five): our exact conflict-graph independent-set LP can audit the 31-color local-pattern certificate and search for the 2-color gap.
- **Erdős 1085** (unit distances): our exact-ℚ Gram/Jacobian oracles (`Portal 808`, `math0`) can second-check `verify_jacobian.py` tangency and `verify_anchors.py`.
- **Lean audit hygiene**: offer `lossless_coverage_gate.py` + CS-27/28 mutant suite as second-checker for upstream PRs `#2892/#2906/#2907`.

**Their techniques -> our open problems:**
- `RandomCayleyIndependence` noncommutative Khintchine via trace exchange (avoids Golden–Thompson/matrix Bernstein missing from Mathlib) -> `SiliQuant`/`EIM-1` concentration proofs.
- `BapatGurvitsStability` capacity elimination via root convexity -> `quotient-lp-bounds` PSD/Farkas lower bounds.
- `UnavoidableNearComplete` bipartite dominating Hall placement -> `math0` open Erdős `#616`, `#361`, `#901` constructions.
- `Green12Spectral` rational piecewise scalar partition ($11/8$ constant on 9 intervals) -> exact-ℚ `CrystalSpinor`/`Portal 808` boundary certificates.
- `QuadraticTriplicate` $F_4$ weight-gap factorization -> `Weft` LOP3 quadratic-elimination proof.

**Respectful contribution opportunities staged locally in `cartography/UPSTREAM_PR_QUEUE.md` (Cycle 137 DRAFT, `HOLD / AWAITING_PI_SIGNOFF`):** (C1) second-checker for `audit_every_declaration` + `lossless_coverage_gate` on `solved-conjectures`; (C2) exact-ℚ Farkas/variance-capacity bridge on `BapatGurvitsStability` + `quotient-lp-bounds`; (C3) Boolean Gauss / Sturm inertia cross-check on `Green12Spectral` + `Portal 808`; (C4) LOP3 Walsh/Möbius test-vector exchange on `QuadraticTriplicate`; (C5) exact-ℚ independent review cross-reference with `scientific-correctness`. **No PR, issue, push, or upstream comment was created.** Collision guards: `conway-99` PR `#6` (`license: null`) held; `erdos-99` retired (do not contact); `solved-conjectures` PR `#2918` is an external Conway-99 contribution (no collision with our proposals).

## 7. Appendix: Complete Main Commit Inventory (215 commits, `5064a184a996..e0a95d728c13`)
001 `04d7c7e4e476` `2026-12-02T19:00:40+05:30` (25f) Resolve Bardakov-Kozlovskaya Conjecture 3.3(2) via universal sign law and slice real-rootedness
002 `cb18d3403d55` `2026-12-14T11:22:49-06:00` (1f) Link Féray’s four verified Lean conclusions in the Prove2Me inventory
003 `c84ec3ce71c0` `2026-12-14T15:20:19-06:00` (0f) Merge branch 'main' into review/feray-prove2me-inventory
004 `210b23713b02` `2026-12-14T15:38:23-06:00` (0f) Merge branch 'main' into review/feray-prove2me-inventory
005 `d79bd9f88882` `2026-12-14T15:44:07-06:00` (0f) Merge branch 'main' into review/feray-prove2me-inventory
006 `62098d039f0c` `2026-12-14T16:15:44-06:00` (0f) Merge branch 'main' into review/feray-prove2me-inventory
007 `f319711a16a2` `2026-12-14T16:37:56-06:00` (0f) Merge branch 'main' into review/feray-prove2me-inventory
008 `c1030096cfa4` `2026-12-14T17:18:29-06:00` (0f) Merge branch 'main' into review/feray-prove2me-inventory
009 `cf0b2d0aaab5` `2026-12-19T11:37:54-06:00` (3f) State the midpoint ratio bounds used in Regime 1 and enclose all positive integration widths
010 `86c4e8c470ec` `2026-12-19T11:38:51-06:00` (0f) Merge current publication base, preserve rankings and file written status separately
011 `33fffd5d052b` `2026-12-19T11:47:33-06:00` (3f) Use paired scalable delimiters for Pandoc MathML rendering
012 `655ce5b37b18` `2026-12-19T12:51:24-06:00` (0f) Refresh the catalogue while preserving all new Lean verification marks
013 `87f803946ea4` `2026-12-19T23:18:52-06:00` (0f) Keep the new catalogue rankings and verification badges on the review branch
014 `664d7465c39e` `2026-12-20T17:04:54-06:00` (0f) Refresh the catalogue while preserving all new Lean verification marks
015 `32ab95dcf051` `2026-12-21T14:35:02-06:00` (6f) Raise the aggregate build limit to 12 GiB and replay with two hosted workers
016 `94747faec018` `2026-12-22T06:21:15-06:00` (0f) Merge current verification registry and retain its primed name parser
017 `7ede1132074d` `2026-12-22T06:52:35-06:00` (0f) Update the verification branch after the two reviewed formalizations
018 `913aa0d21ba4` `2026-12-22T06:58:49-06:00` (6f) Build independent Lean import groups on separate runners before the full audit
019 `0002194c56e9` `2026-12-22T07:06:25-06:00` (0f) Update the full-run verification branch through the unranked aside
020 `a1cc3f246ba8` `2026-12-22T07:43:46-06:00` (15f) Give an exact moment rule and a Gaussian estimate for planar unit distances
021 `ed5464a6449d` `2026-12-22T08:11:34-06:00` (13f) Recover unit-distance extremisers from anchors and control the joint coordinate degree
022 `ab795c6b1333` `2026-12-22T10:34:04-06:00` (8f) Use ternary activation trees to sharpen the unit-distance anchor and error bounds
023 `d0ff92070080` `2026-12-22T11:41:17-06:00` (7f) Sharpen the planar rank estimate using two earlier neighbours
024 `fc73d4ab7a43` `2026-12-22T13:04:14-06:00` (0f) Merge the two Lean publication updates and preserve all three history entries
025 `c77f7ab20eb2` `2026-12-22T13:09:02-06:00` (4f) Spread the full Lean prebuild across eight independent groups
026 `79cf4343bae5` `2026-12-22T13:33:30-06:00` (0f) Integrate the Prove2Me mission policy and reviewed inventory from #2792
027 `cc8653ef8857` `2026-12-22T13:33:48-06:00` (39f) Add six reviewed formalization targets for the unit-distance results (#2766)
028 `923602a3293f` `2026-12-22T13:36:52-06:00` (16f) Render the six blind readings consistently on GitHub and Prove2Me
029 `7db2b1c7dffd` `2026-12-22T12:52:37-08:00` (11f) Add nine Lean proofs of mission goals on the mission definitions
030 `538d38f5fbf0` `2026-12-22T14:59:42-06:00` (0f) Refresh the eight-group verification workflow against the current acceptance registry
031 `42799d996705` `2026-12-22T15:05:34-06:00` (12f) Check joint imports and replay each mission module in its own process
032 `44c7d90a8121` `2026-12-22T15:14:14-06:00` (0f) Merge remote-tracking branch 'origin/main' into HEAD
033 `b9f1e1da5501` `2026-12-22T15:17:45-06:00` (1f) Describe full replay concurrency independently of registry size
034 `f22252b289ee` `2026-12-22T16:20:47-06:00` (0f) Refresh the Féray proof inventory against the reviewed Lean imports
035 `9d041acc567d` `2026-12-22T16:20:56-06:00` (0f) Include the Féray inventory correction in the approved private queue sync
036 `85b98405b45e` `2026-12-22T22:41:58Z` (24f) Prove the dimension-free Bapat–Gurvits stability bound in Lean
037 `53bd93f7923b` `2026-12-22T22:42:01Z` (25f) Prove the triangular D(n)-quadruple conjecture in Lean
038 `8807ac92604c` `2026-12-22T16:58:35-06:00` (2f) Free each downloaded build archive after a successful restore
039 `d3d4b6918d1b` `2026-12-22T16:58:35-06:00` (3f) Record the successful replay of 17 mission proofs and clarify the normalized kernel scope
040 `3e4ea2662091` `2026-12-22T17:41:01-06:00` (2f) Run the replay and audit controls in CI and report restore headroom
041 `89f77a87f333` `2026-12-22T18:28:49-06:00` (37f) Correct coefficient estimates and test the counterexamples from the review
042 `266df659dfaf` `2026-12-22T18:29:45-06:00` (0f) Reconcile the coefficient entry with the current catalogue and preserve the Lean updates
043 `4423d5347bbb` `2026-12-22T18:38:56-06:00` (3f) Credit the two stages of the odd-target formalization and clarify the endpoint count
044 `70455817c776` `2026-12-23T00:51:09Z` (13f) Prove the near-complete unavoidable hypergraph estimate in Lean
045 `6520012dac66` `2026-12-23T00:51:13Z` (18f) Disprove Rivero's tail-equivalence conjecture in Lean
046 `f67f66bbbd7a` `2026-12-22T19:01:52-06:00` (0f) Merge pull request #2769 from 1337isnot1337/review/planar-distance-moments
047 `06119a21cd9a` `2026-12-22T19:02:14-06:00` (0f) Reconcile the nine mission proofs with the updated catalogue
048 `595f307e78a1` `2026-12-22T19:07:25-06:00` (16f) Correct the backward error indices, sum both residues in B2 and record the proof review
049 `c125e655cc21` `2026-12-22T19:15:30-06:00` (0f) Merge pull request #2799 from Jaaaayden/review/mission-proofs-nine-goals
050 `623d29c2ead4` `2026-12-22T19:15:49-06:00` (0f) Refresh PR #2800 on main and credit the Lean contribution
051 `4a427c72b995` `2026-12-22T19:22:51-06:00` (0f) Reconcile the coefficient review and catalogue with main
052 `ec58ab5eaa7f` `2026-12-22T19:28:00-06:00` (9f) Register the interval checks and add the reviewed coefficient and sample-sign statement
053 `ab755a4e447f` `2026-12-22T19:32:25-06:00` (0f) Merge pull request #2800 from FarzanAhmedHossain/claude/lean-bapat-gurvits-stability
054 `a1ea007a0b57` `2026-12-22T19:32:47-06:00` (0f) Refresh PR #2801 on main and credit the Lean contribution
055 `52259cd36291` `2026-12-22T19:39:16-06:00` (1f) Use explicit Roman labels in the six Regime 2 formulas rendered by Pandoc
056 `c613dd2988a8` `2026-12-22T19:44:13-06:00` (1f) Date the Bardakov–Kozlovskaya submission to the opening of PR #1105
057 `771568fb6027` `2026-12-22T19:53:25-06:00` (0f) Merge pull request #2801 from FarzanAhmedHossain/claude/lean-triangular-dn-quadruples
058 `cdfad035800e` `2026-12-23T01:58:26Z` (0f) Merge upstream main (771568fb60) into claude/lean-unavoidable-near-complete
059 `b39369d3f84d` `2026-12-23T01:59:21Z` (0f) Merge upstream main (771568fb60) into claude/lean-rivero-tail-equivalence
060 `9a7884d2ff19` `2026-12-23T03:03:30Z` (21f) Prove Dukes's parity conjectures for signed involutions in Lean
061 `77a8e93d0a4d` `2026-12-23T04:07:02Z` (30f) Prove the Tutte limit for regular graphs in Lean
062 `f45f1798363a` `2026-12-22T22:24:54-08:00` (26f) Add twelve Lean proofs of mission statements on the mission definitions
063 `ff952e05105c` `2026-12-23T03:25:57-05:00` (1f) Credit an independent paper on Zhu's generalized Jacobi-Stirling conjecture
064 `304afe611766` `2026-12-23T05:00:41-05:00` (1f) Update README.md
065 `6bef87dd303d` `2026-12-23T06:57:22-05:00` (1f) Update README.md
066 `6a56648169d6` `2026-12-23T12:03:37Z` (46f) Prove the recurrence theorem for dice ties in Lean
067 `d84d4010a773` `2026-12-23T10:43:47-06:00` (1f) Correct the Zenodo posting date in the Zhu credit
068 `0a7381e2d68b` `2026-12-23T10:45:56-06:00` (0f) Merge PR #2805 into the Lean verification batch
069 `17ffe4bec180` `2026-12-23T10:45:59-06:00` (0f) Merge PR #2806 into the Lean verification batch
070 `ed32b73c38f9` `2026-12-23T10:46:04-06:00` (0f) Merge PR #2808 into the Lean verification batch
071 `c08dd67ca08e` `2026-12-23T10:46:09-06:00` (0f) Merge PR #2817 into the Lean verification batch
072 `8acf22693024` `2026-12-23T10:46:13-06:00` (0f) Merge PR #2826 into the Lean verification batch
073 `3936c8bb676a` `2026-12-23T10:47:36-06:00` (0f) Merge pull request #2822 from LoiaLabsLLC/patch-1
074 `a9cb1ae19ff2` `2026-12-23T10:50:50-06:00` (0f) Merge main into the Lean verification batch
075 `27c579e6ffb0` `2026-12-23T10:51:24-06:00` (12f) Correct the status text and credit the five Lean contributions
076 `0924a57db54a` `2026-12-23T17:47:41Z` (96f) Prove the lower bound for Grekos's typical order problem in Lean
077 `d84678ef9228` `2026-12-23T19:57:54Z` (1f) Silence the unused-variable warning in GrekosTypicalOrder.Cover
078 `1ea657114da9` `2026-12-23T15:31:20-06:00` (0f) Merge pull request #2834 from 1337isnot1337/review/lean-batch-1223
079 `0041e158817d` `2026-12-23T15:36:09-06:00` (0f) Preserve the reviewed catalogue and current Lean statuses on main
080 `ebc4c698b6b3` `2026-12-23T15:39:54-06:00` (0f) Merge PR #2818 into the reviewed Lean batch
081 `161029ce8038` `2026-12-23T15:41:03-06:00` (0f) Merge PR #2836 into the reviewed Lean batch
082 `96ef1298f6e6` `2026-12-23T15:47:10-06:00` (14f) State the scope of the Grekos proof and the twelve mission proofs after review
083 `f6e9a08db8b7` `2026-12-23T15:47:17-06:00` (0f) Merge PR #2708: build independent Lean import groups
084 `b8c7fc8cb7da` `2026-12-23T15:47:37-06:00` (0f) Merge PR #2804: prove the sparse Freiman lemma
085 `db51dbc90f97` `2026-12-23T15:51:07-06:00` (0f) Merge main and keep both sets of Lean registrations
086 `cae734426b32` `2026-12-23T15:51:08-06:00` (3f) State what the Lean proof covers and where it departs from the text
087 `13af6424df5d` `2026-12-23T15:54:08-06:00` (0f) Merge main into the mission proofs
088 `0eedb5abecb5` `2026-12-23T15:54:32-06:00` (11f) State the scope of the twelve mission proofs on the result pages
089 `d7e0cc4df9f0` `2026-12-23T15:55:49-06:00` (0f) Merge PR #2836: Grekos lower bound
090 `960b4d5a2a82` `2026-12-23T15:55:49-06:00` (0f) Merge PR #2818: twelve mission proofs
091 `d19efca976fe` `2026-12-23T15:55:50-06:00` (0f) Merge PR #2708: build independent Lean import groups
092 `5a2c62d2a750` `2026-12-23T15:56:30-06:00` (0f) Merge PR #2804: prove the sparse Freiman lemma
093 `462b45128230` `2026-12-23T15:56:30-06:00` (0f) Keep the earlier branch head as an ancestor
094 `d7132f5905a6` `2026-12-23T15:57:53-06:00` (2f) Record the digests of the replayed G1 and G3-D programs
095 `e7623cef6c2c` `2026-12-23T16:05:13-06:00` (0f) Merge pull request #2836 from FarzanAhmedHossain/claude/lean-grekos-typical-order-lower-bound
096 `c6d3327135b6` `2026-12-23T16:21:48-06:00` (5f) State the G2 and G3 bounds as theorems and disclose the kind of review
097 `f04a6782ef06` `2026-12-23T16:21:56-06:00` (0f) Preserve the reviewed catalogue and current Lean statuses on main
098 `5d7e65ddfdb7` `2026-12-23T23:23:01Z` (39f) Prove the Erdős–Hajnal lift theorems in Lean
099 `017a3c25ad60` `2026-12-23T23:49:55Z` (19f) Prove the Erdős–Graham 349 geometric floor theorem in Lean
100 `747a8136bf8c` `2026-12-23T18:06:26-06:00` (1f) Record the checker run on all 29 mission entries
101 `881379f2e434` `2026-12-23T18:23:14-06:00` (0f) Merge pull request #2818 from Jaaaayden/review/mission-proofs-batch-2
102 `0991ea9a5376` `2026-12-24T00:30:23Z` (15f) Prove the switching bound for main eigenvalues in Lean
103 `a47f3c9273d6` `2026-12-24T01:15:00Z` (22f) Prove the Koiran two-product root lower bound in Lean
104 `444220c5cb04` `2026-12-23T17:33:08-08:00` (22f) Add ten Lean proofs of mission statements on the mission definitions
105 `99e126a5fc11` `2026-12-24T01:41:16Z` (13f) Prove the small-prime modular linear hashing bounds in Lean
106 `59923860a50b` `2026-12-23T19:57:10-06:00` (9f) State the scope of the ten mission proofs on the result pages
107 `fa5a66041f44` `2026-12-24T02:16:11Z` (12f) Formalize the full monophonic product counterexample family
108 `5198da633009` `2026-12-24T02:44:50Z` (12f) Prove the Searles counterexample facet count in Lean
109 `f32cf5c053d9` `2026-12-23T18:52:10-08:00` (10f) Add four Lean proofs of mission statements on the mission definitions
110 `5c142becee34` `2026-12-23T21:13:10-06:00` (1f) Record the check of the ten new mission proofs
111 `d8c90c196c2c` `2026-12-23T21:15:34-06:00` (0f) Merge pull request #2860 from Jaaaayden/review/mission-proofs-batch-3
112 `fc6001fc54bc` `2026-12-23T21:24:07-06:00` (0f) Merge remote-tracking branch 'origin/main' into HEAD
113 `c6abebf87d61` `2026-12-23T21:27:02-06:00` (7f) Record the check of four mission proofs and accept one-line goals
114 `13362d4af2a2` `2026-12-23T21:29:18-06:00` (0f) Merge pull request #2866 from Jaaaayden/review/mission-proofs-batch-4
115 `ffee00c02af1` `2026-12-23T23:47:50-06:00` (0f) Merge PR #2846 into the Lean verification batch
116 `e2c1377c202a` `2026-12-23T23:47:50-06:00` (0f) Merge PR #2847 into the Lean verification batch
117 `1620401cf1d3` `2026-12-23T23:47:51-06:00` (5f) State what the two Lean proofs cover and credit their author
118 `4bbd607d6511` `2026-12-23T23:47:51-06:00` (0f) Merge PR #2852 into the Lean verification batch
119 `aee64bf5354b` `2026-12-23T23:47:51-06:00` (0f) Merge PR #2857 into the Lean verification batch
120 `c9b8d7374f92` `2026-12-23T23:47:52-06:00` (10f) Register the Li graph-distance proof and correct the Lean status pages
121 `e54c93549a94` `2026-12-23T23:47:52-06:00` (2f) Move four long receipts out of the Lean status index
122 `17114a50112a` `2026-12-23T23:47:52-06:00` (2f) Record the later proof of finiteness in Erdős 436(ii)
123 `eb6a011815e7` `2026-12-23T23:47:52-06:00` (0f) Merge PR #2861 into the Lean verification batch
124 `a09de514cfcd` `2026-12-23T23:47:52-06:00` (4f) State the scope of the hashing bounds and credit their author
125 `489b1e79cd45` `2026-12-23T23:47:53-06:00` (0f) Merge PR #2863 into the Lean verification batch
126 `7650b8be1c71` `2026-12-23T23:47:53-06:00` (5f) State the scope of the monophonic family proof and credit its author
127 `ec7c5b5a0bbf` `2026-12-23T23:47:53-06:00` (0f) Merge PR #2865 into the Lean verification batch
128 `880e975e7075` `2026-12-23T23:47:53-06:00` (3f) State the scope of the Searles facet proof and credit its author
129 `b85a54100eb4` `2026-12-23T23:55:55-06:00` (0f) Merge pull request #1105 from Atharvsinh-codez/bardakov-kozlovskaya-conjecture-3-3
130 `dbaffd808c82` `2026-12-23T23:57:08-06:00` (0f) Merge main into the Lean verification batch
131 `b31569a41705` `2026-12-24T06:08:40Z` (14f) Formalize the sharp six-row GTZ bound in Lean
132 `22a48b586d96` `2026-12-24T00:13:00-06:00` (0f) Merge pull request #2867 from 1337isnot1337/review/lean-batch3-1223
133 `ce4c50186b69` `2026-12-24T00:19:49-06:00` (7f) Replay the kernel per build group instead of once for the whole package
134 `9eaefbbf8102` `2026-12-24T00:20:29-06:00` (0f) Merge main into the eight-group Lean build
135 `67a97f04c4a5` `2026-12-24T00:27:02-06:00` (0f) Merge main and credit the GTZ Lean proof and Evko's recorded constant
136 `fffcc2be9085` `2026-12-24T00:33:13-06:00` (0f) Merge pull request #2869 from FarzanAhmedHossain/claude/lean-gtz-six-equal-rows
137 `99bc8807fd39` `2026-12-24T00:35:26-06:00` (0f) Merge main (sharp six-row GTZ bound) into the eight-group Lean build
138 `761f003b4ce2` `2026-12-24T07:17:16Z` (19f) Formalize the sharp large-sample local transversal bounds in Lean
139 `6f9cc8eb4662` `2026-12-24T01:58:25-06:00` (6f) Credit the local transversal Lean proof and state its scope exactly
140 `cc50374ae9b5` `2026-12-24T02:04:24-06:00` (0f) Merge pull request #2870 from FarzanAhmedHossain/claude/lean-local-transversal-bounds
141 `3401b1a8b6e0` `2026-12-24T00:52:06-08:00` (4f) Add a Lean proof of the Builder–Blocker general position complexity goal
142 `aaff980e009c` `2026-12-24T03:19:37-06:00` (3f) Replay each build group one module at a time
143 `5ec73803bc8e` `2026-12-24T03:20:30-06:00` (0f) Merge main (local transversal bounds) into the eight-group Lean build
144 `0da278b7a882` `2026-12-24T09:42:05Z` (36f) Formalize the random Cayley graph and forbidden-sums theorems in Lean
145 `b0c20567aee5` `2026-12-24T03:42:16-06:00` (5f) Record the check of both_starters and correct outdated Lean notes
146 `018a0c0abe4f` `2026-12-24T03:45:42-06:00` (0f) Merge pull request #2871 from Jaaaayden/review/mission-proofs-batch-5
147 `63492b5b6870` `2026-12-24T03:51:15-06:00` (6f) Credit the random Cayley Lean proof and state its scope exactly
148 `9991688a6322` `2026-12-24T03:54:49-06:00` (0f) Merge main into the random Cayley Lean branch
149 `acdb459685a2` `2026-12-24T04:01:57-06:00` (0f) Merge pull request #2872 from FarzanAhmedHossain/claude/lean-random-cayley-bounds
150 `aad6a9489040` `2026-12-24T04:02:26-06:00` (2f) Move notes on results without Lean work to the written status page
151 `012e011cb3f5` `2026-12-24T04:05:57-06:00` (0f) Merge pull request #2873 from 1337isnot1337/review/lean-status-notes-1224
152 `a87e82c4acd1` `2026-12-24T10:21:51Z` (19f) Formalize almost-all routing for hypercube permutations in Lean
153 `99d39108ab5c` `2026-12-24T11:31:39Z` (29f) Formalize the Sylver Coinage after 16 theorems in Lean
154 `11474c205767` `2026-12-24T12:42:27Z` (16f) Formalize the Property B internal codegree theorem in Lean
155 `0a47e210d27e` `2026-12-24T08:05:14-06:00` (0f) Merge pull request #2708 from 1337isnot1337/review/lean-memory-1221
156 `79f36af8c696` `2026-12-24T08:12:22-06:00` (0f) Merge PR #2874 into the Lean verification batch
157 `26239df99dce` `2026-12-24T08:12:23-06:00` (0f) Merge PR #2875 into the Lean verification batch
158 `e0a37ddcfdf2` `2026-12-24T08:12:23-06:00` (0f) Merge PR #2876 into the Lean verification batch
159 `fac040ccd78f` `2026-12-24T08:13:20-06:00` (13f) Credit three Lean proofs and state their scope exactly
160 `e0c40bc828cd` `2026-12-24T08:26:00-06:00` (0f) Merge pull request #2877 from 1337isnot1337/review/lean-batch4-1224
161 `0a849007385d` `2026-12-24T14:27:22Z` (40f) Formalize the Green 12 spectral and low-moment bounds in Lean
162 `6aaf0b756669` `2026-12-24T09:01:55-06:00` (0f) Merge main into the Green 12 Lean branch
163 `9fb95d5cd3be` `2026-12-24T07:14:52-08:00` (30f) Add thirteen Lean proofs of mission statements on the mission definitions
164 `a37e1f634c36` `2026-12-24T09:28:15-06:00` (11f) State the Lean scope of the Green 12 bounds and register the modules last
165 `35bb7512e8b0` `2026-12-24T09:41:54-06:00` (0f) Merge pull request #2878 from FarzanAhmedHossain/claude/lean-green-12-spectral
166 `e3044e140256` `2026-12-24T09:42:15-06:00` (0f) Merge main into review/mission-proofs-batch-6
167 `168c474504fb` `2026-12-24T09:42:31-06:00` (17f) State what each new mission proof covers and update older Lean notes
168 `7a9e22c311be` `2026-12-24T10:11:38-06:00` (1f) Record the check of the thirteen new mission proofs
169 `41994cb0fa10` `2026-12-24T10:15:20-06:00` (0f) Merge pull request #2880 from Jaaaayden/review/mission-proofs-batch-6
170 `35855b2cf218` `2026-12-24T16:26:59Z` (22f) Formalize the quadratic triplicate symmetry criteria in Lean
171 `c95f26569b0d` `2026-12-24T17:18:00Z` (15f) Formalize the four-vertex routing fact for path-pairable planar graphs in Lean
172 `4ca49ba495f9` `2026-12-24T11:23:12-06:00` (3f) Show Lean proof counts near the top of the README
173 `36494d7f0d3f` `2026-12-24T11:28:01-06:00` (6f) Credit the four-vertex fact and state the Lean scope exactly
174 `a594f20cc5e1` `2026-12-24T09:28:42-08:00` (23f) Add seven Lean proofs of mission statements on the mission definitions
175 `108fa2e6c8b5` `2026-12-24T11:30:32-06:00` (0f) Merge pull request #2883 from 1337isnot1337/review/readme-lean-counts
176 `4f1c18f6bc15` `2026-12-24T11:40:05-06:00` (0f) Merge pull request #2882 from FarzanAhmedHossain/claude/lean-planar-path-pairable-routing
177 `9c1a8786e500` `2026-12-24T11:40:22-06:00` (0f) Merge main into review/mission-proofs-batch-7
178 `b7a1e3ba9fe4` `2026-12-24T11:40:23-06:00` (10f) State what each new mission proof covers and update older Lean notes
179 `129f22b14983` `2026-12-24T11:59:47-06:00` (1f) Record the check of the seven new mission proofs
180 `edd69e04ee47` `2026-12-24T12:02:53-06:00` (0f) Merge pull request #2884 from Jaaaayden/review/mission-proofs-batch-7
181 `759f0acd1681` `2026-12-24T12:22:04-06:00` (0f) Merge main into the quadratic triplicate formalization
182 `3c7ee0723588` `2026-12-24T12:22:54-06:00` (5f) Credit the triplicate formalization and state the scope of the radical test
183 `92b4b102a35a` `2026-12-24T12:40:32-06:00` (0f) Merge pull request #2881 from FarzanAhmedHossain/claude/lean-quadratic-triplicate
184 `30d7028e4000` `2026-12-24T20:41:00-06:00` (2f) Build proof modules in batches of 100 per Lake call
185 `9bde3e565745` `2026-12-24T20:42:29-06:00` (2f) Balance the full Lean run's groups by measured time
186 `c1b45eee7bc2` `2026-12-24T20:50:58-06:00` (2f) Run the scoped Lean check on additive pushes to main (#2888)
187 `2cc73b2bcf23` `2026-12-24T20:51:03-06:00` (1f) Check Prove2Me missions in four parallel shards (#2887)
188 `4f823ce8894b` `2026-12-24T21:08:53-06:00` (3f) Run the computational checks in eight parallel shards (#2886)
189 `cbf42d2a8deb` `2026-12-24T21:19:09-06:00` (3f) Ignore newer main commits when checking changed Markdown (#2893)
190 `7ef69465a20c` `2026-12-24T21:19:17-06:00` (1f) Check only the changed Markdown before publishing (#2894)
191 `1e6701e1644e` `2026-12-24T21:22:25-06:00` (3f) Skip documents that already passed the GitHub math check (#2895)
192 `d7de5bd09a33` `2026-12-24T21:36:27-06:00` (1f) Clone without old file versions in the setup guide (#2890)
193 `8e09f77bb5ec` `2026-12-24T21:36:34-06:00` (5f) Move November and mid-December history entries into dated pages (#2891)
194 `006b55b78aca` `2026-12-24T21:40:32-06:00` (2f) Remove tests that cannot catch anything (#2901)
195 `37671ac615fc` `2026-12-24T21:40:41-06:00` (1f) Say that the nightly run checks the combined Lean package (#2900)
196 `f20177d7c6fb` `2026-12-24T22:57:39-06:00` (3f) Open an issue when the nightly Lean run fails (#2904)
197 `e8d222fda1e0` `2026-12-24T23:55:11-06:00` (0f) Merge pull request #2889 from 1337isnot1337/review/02-lake-batches
198 `14aa2b8115d9` `2026-12-25T00:14:33-06:00` (79f) Remove functions, imports and styles that nothing uses (#2897)
199 `528bf6e5dd3a` `2026-12-25T00:14:40-06:00` (1f) Fail the Oravcova-Sotak check when a comparison table is missing (#2899)
200 `b1ec1de3dd0d` `2026-12-25T00:18:40-06:00` (19f) Point retired verification commands at commits that can run them (#2896)
201 `459e10eced13` `2026-12-25T00:39:46-06:00` (6f) Replace thinking-aloud comments in six verifiers with the reasoning they reached (#2898)
202 `8ca654a7162c` `2026-12-25T00:39:54-06:00` (9f) Add an eval that replays recurring agent failures (#2905)
203 `0f9eff167de4` `2026-12-25T00:40:43-06:00` (2f) Repair pasted page openings in SEAM-CHAINS.md and BALANCED-STRIPS.md (#2908)
204 `1dc36524a2f8` `2026-12-25T00:43:15-06:00` (1f) Add section comments to the both_starters proof (#2902)
205 `9ee548150a3e` `2026-12-25T01:31:22-06:00` (2f) Date every site source in one pass over Git history (#2910)
206 `36bf094e560d` `2026-12-25T01:34:30-06:00` (5f) Check everything once before a push and name the cause of dropped math (#2906)
207 `c6a70b613a70` `2026-12-25T01:35:45-06:00` (3f) Reuse Pandoc conversions between local site builds (#2911)
208 `af4504cd3958` `2026-12-25T01:38:04-06:00` (20f) Show formulas the site rejected or printed as raw TeX (#2912)
209 `0d0a718a60df` `2026-12-25T02:52:57-06:00` (2f) Run every verifier that uses a changed shared program (#2913)
210 `c1e4534707a0` `2026-12-25T02:59:04-06:00` (7f) Search lonely-runner speed sets by branching on blocking speeds (#2903)
211 `700dbbe83679` `2026-12-25T03:19:31-06:00` (2f) Audit the axioms of every Lean declaration, not only theorems (#2892)
212 `ee1cafab8aff` `2026-12-25T03:41:41-06:00` (1f) Balance the verifier shards for the faster lonely-runner search (#2914)
213 `ead5386e85b4` `2026-12-25T03:52:21-06:00` (22f) Repair four Lean gates, remove dead runners and audit every declaration (#2907)
214 `bc442581c055` `2026-12-25T16:40:04-06:00` (16f) Improve the Property B lower bound via a capped second moment (partial result for Erdős 901) (#2920)
215 `e0a95d728c13` `2026-12-25T16:46:56-06:00` (11f) Prove the 31-color case of Erdős 149 at maximum degree five (#2919)

## 8. Appendix: Complete Recent Research Commit Inventory (189 commits)

`c3103c3ec135` `2026-12-25T17:01:08-06:00` Preserve the query index and final aligned estimate in GitHub math
`22756c2eea01` `2026-12-25T17:00:52-06:00` Save the pair-count experiment for degrees seven to fifteen and report the replay
`63dc868a7911` `2026-12-25T17:00:23-06:00` Save the unreviewed dyadic query draft for Erdős 901 with two finite checks
`4a7809c331d7` `2026-12-25T16:59:22-06:00` Preserve exploratory coloring and additive-basis programs with their limitations
`c7a5471b00f3` `2026-12-25T16:48:57-06:00` Use radial polynomial means for all-order prefix discrepancy at power and slow targets
`4b491ddaebb5` `2026-12-25T16:46:00-06:00` Retain positive prefix discrepancy after omitting arbitrary doubling sequences
`945271533cab` `2026-12-25T16:42:42-06:00` Index strong edge coloring and additive basis research with fixed proof versions
`fa68c9f459b3` `2026-12-25T16:42:12-06:00` Classify when membership of whole parts determines all additive subbases
`2792118ce3de` `2026-12-25T16:40:56-06:00` Prove a prefix discrepancy bound of 0.307 with an exact spectral check
`5cdf8170ee61` `2026-12-25T16:39:23-06:00` Bound color successor families and prescribe simultaneous mixed sums in partitions
`38a390b75452` `2026-12-25T16:38:46-06:00` Bound the strong chromatic index at degree six by 49 via pair counts and integer certificates
`2903cd9af8e6` `2026-12-25T16:36:19-06:00` Record a candidate two-distance bound in dimensions congruent to two modulo eight
`5edf944356d4` `2026-12-25T16:35:52-06:00` Strengthen the mean square discrepancy on every prefix by two triangular cutoffs
`34c0a40028d7` `2026-12-25T16:32:03-06:00` Lower the fractional cutoff to 321 and bound successive dyadic representation counts
`18d1e323296c` `2026-12-25T16:27:18-06:00` Lower the strong coloring cutoff for even degrees to 960 and control mean square error on every prefix
`c166e03d9c7f` `2026-12-25T16:26:23-06:00` Relate maximum incidence to obstruction size for two edge families in Erdős 901
`ddd98950ace1` `2026-12-25T16:24:06-06:00` Use internal edges of covers to prove the strong coloring bound for odd degrees from 1101
`1ed95d7aa558` `2026-12-25T16:23:28-06:00` Allow prescribed counts up to the square-root scale and prove simultaneous mixed limits
`ecb6404c496d` `2026-12-25T16:21:45-06:00` Identify the sources for every odd isosceles maximum from 25 through 45
`a97a349fa7bf` `2026-12-25T16:20:15-06:00` Clarify which local models are tested for 31 colors and record the Clang replay
`60125d9da2cb` `2026-12-25T16:19:30-06:00` Prescribe counts at powers of two and obtain asymptotic equivalents below the logarithm
`0bfc082aca97` `2026-12-25T16:19:30-06:00` Count weighted walks to lower the degree cutoff for sparse conflict cores
`64e3d5711e38` `2026-12-25T16:18:46-06:00` Exclude equality for the integral two-distance bound in dimensions three modulo eight
`633806b3ccef` `2026-12-25T16:16:25-06:00` Restrict critical two-distance lattices in dimensions three modulo eight
`d7bcafb87de4` `2026-12-25T16:13:29-06:00` Give a computer-assisted 31-color bound for strong edge coloring in degree five
`b72ac4d85455` `2026-12-25T16:13:17-06:00` Control shared summands uniformly and prescribe logarithmic limits in minimal bases
`d7af6a675176` `2026-12-25T16:12:22-06:00` Prove sharp strong clique and induced matching bounds with an independent cover
`0b445174afdb` `2026-12-25T16:09:46-06:00` Record independent audit and make the fixed witness scale explicit for Erdős 901
`ac3a9af15fd8` `2026-12-25T16:09:33-06:00` Bound the expansion complexity of bounded basis counts over all prime fields
`579b7fd62084` `2026-12-25T16:09:23-06:00` Use wheel relations to separate scales up to a nearly square-root gap
`d238b3ec978c` `2026-12-25T16:07:38-06:00` Extend the strong edge coloring range for graphs with bounded local growth
`72b772f12f31` `2026-12-25T16:07:07-06:00` Exclude short recurrences of bounded basis representation counts in every characteristic
`5a5692a92d3c` `2026-12-25T16:06:51-06:00` Prescribe sparse witness counts in a minimal basis with growing representation counts
`ec43c44fc23c` `2026-12-25T16:06:29-06:00` Separate scales of planar distance sets by counting multiplicative cosets
`756e6f8d1a2b` `2026-12-25T16:06:00-06:00` Bound and characterize eighteen middle points between two double anchors (Erdős 107, #394)
`cb70ef683b2d` `2026-12-25T16:04:13-06:00` Separate witness scales for a square root of the iterated logarithm in Erdős 901
`8ad8d39396ae` `2026-12-25T16:00:31-06:00` Use a piecewise test for triples and bound the size of critical strong coloring obstructions
`bcc688f9e2f8` `2026-12-25T15:59:43-06:00` Bound all moments on short progressions and sharpen the triple tail by projection
`ef0795340942` `2026-12-25T15:59:22-06:00` Integrate a capped second moment for an iterated-log Property B bound
`6a9f69c0a855` `2026-12-25T15:58:44-06:00` Bound overlap isometries and count classes of distance minimizers
`1c734057579e` `2026-12-25T15:58:20-06:00` Bound the strong chromatic index in degree five by 32 using a local exhaustive check
`0ca665aa262e` `2026-12-25T15:55:48-06:00` Count independent replacements at strict distance jumps in Erdős 91
`9714657f3a70` `2026-12-25T15:53:05-06:00` Strengthen the incidence bound for 149 and prove a strict energy inequality in every fixed order
`44cd0c493ccf` `2026-12-25T15:51:30-06:00` Derive a dense core condition for small Ramsey hosts in Erdős 560
`65268462e50e` `2026-12-25T15:50:55-06:00` Use two rank thresholds and stopped edge pairs to approach logarithmic exponent 1/4 in Erdős 901
`3d996052e65d` `2026-12-25T15:49:19-06:00` Bound the third-order representation tail and control residue classes at moving moduli
`f1431538d7f0` `2026-12-25T15:43:41-06:00` Improve the logarithmic exponent in the Property B lower bound (Erdős 901, research)
`3508394fb329` `2026-12-25T15:42:34-06:00` Keep the signed color transfer estimates and strengthen the additive basis tail bounds
`af8d7a4e6e68` `2026-12-25T15:40:08-06:00` Improve the diagonal size Ramsey upper bound by a growing second-order term (Erdős 560)
`a42fb8efeb94` `2026-12-25T15:36:08-06:00` Bound slowly varying representation errors and give a model surviving the pair tests
`43ada45a9b90` `2026-12-25T15:35:07-06:00` Use three edge witnesses and a matrix trace to lower the finite-degree bound for Erdős 149
`bddc1cbc8d09` `2026-12-25T15:31:27-06:00` Cover remaining coloring classes in groups after the first sample (Erdős 901, partial)
`09043a07df2c` `2026-12-25T15:31:00-06:00` Apply five-cycle stability to the odd fractional strong chromatic index and restricted integral cases
`0c19231a2383` `2026-12-25T15:30:27-06:00` Save a square-root term by iterating correlated row choices for Erdős 560
`9e345a4fabab` `2026-12-25T15:30:02-06:00` Use same-sum pair constraints to cross one quarter in the six-representation bound
`d689b8dde326` `2026-12-25T15:29:39-06:00` Separate the Property B lower bound from the random-order constant (Erdős 901, partial)
`656b34929ea1` `2026-12-25T15:28:01-06:00` Bound the lower mean of the eight-representation tail without a cap
`6f5588149bba` `2026-12-25T15:25:33-06:00` Bound weighted star forcing to within one column for Erdős 560
`ccfba4ed4893` `2026-12-25T15:25:13-06:00` Exclude near-n binary rank colorings at the Erdős 560 host scale
`6cf604f763a6` `2026-12-25T15:24:53-06:00` Compress near-minimum Property B obstructions to quadratically many vertices (Erdős 901, partial)
`a73db8459a4a` `2026-12-25T15:23:42-06:00` Count weighted visits on switching trees for Erdős 149
`9ea729b40545` `2026-12-25T15:18:01-06:00` Force doubly exponential copies under a density-one digit restriction (Erdős 120, #532)
`d38390b3189b` `2026-12-25T15:01:22-06:00` Carry the changed-document and preflight instructions to research
`51403be58b7b` `2026-12-25T00:40:50-06:00` Repair pasted page openings and GitHub-dropped math delimiters on research (#2909)
`21cedda78162` `2026-12-24T18:26:15-06:00` Record Neon swarm screening, Dec-2026 prior-art benchmarks, and working notes
`ed0ad0ceb207` `2026-12-24T18:25:02-06:00` Preserve Erdős 528 and 901 research drafts, review scope and finite walk checks
`9a1fe11139ae` `2026-12-24T18:24:32-06:00` Record 24 Dec 2026 Gemini Neon Erdős open-problem swarm census, dossiers, and audits
`585cb29196ef` `2026-12-24T18:23:05-06:00` Record Erdős 912 prime-gap barrier/unit-step proof and Wave-1 Neon screening checkpoint
`0c1a22acb52b` `2026-12-24T18:22:44-06:00` Use dollar-backtick inline math delimiters for GitHub rendering in megaswarm notes
`08bbddcbf297` `2026-12-24T18:22:21-06:00` Record Dec 24 Erdős megaswarm screening, audits, and barrier notes
`77106b6ceae5` `2026-12-24T18:21:31-06:00` Record Gemini Neon megaswarm Erdős screening checkpoint and five deep audits
`f4e0eee589e7` `2026-12-24T13:50:15-06:00` Correct the path and cycle inference in the Gallai research notes
`69a6d7b4120d` `2026-12-24T13:37:02-06:00` Refresh the full-resolution table and record why teams changed problems
`786c1a53160e` `2026-12-24T13:24:37-06:00` Record 15 Erdős targets and the reasons for changing assignments
`983e7cf8bdff` `2026-12-24T13:21:20-06:00` Correct the two-diameter case of the existing Erdős 103 lifting proof
`c2f27b66261d` `2026-12-24T13:17:38-06:00` Track full resolutions separately from prior work and incomplete attempts
`df6c19d6d7ad` `2026-12-24T13:03:39-06:00` Derive the 8/27 chromatic ratio bound from Bradač’s off-diagonal theorem
`64a0984eea3f` `2026-12-24T13:03:39-06:00` Record the external crescent resolution and December Erdős source checks
`abc8ebaa2afb` `2026-12-24T12:42:08-06:00` Carry the README Lean count rule to research (#2885)
`4cd55bbef810` `2026-12-24T00:07:00-06:00` Merge pull request #2868 from Clear1nsight/review/wild-extensions
`d0b8eb06f3fe` `2026-12-24T00:06:28-06:00` State the completion score and the basis of the cited completion results
`a33a051bf8a4` `2026-12-24T15:02:56+11:00` Reach score 45 at every root and guarantee six starts at 46
`482813795d9c` `2026-12-23T21:12:46-06:00` Merge pull request #2851 from 1337isnot1337/review/research-batch4-1223
`a586c0a72d35` `2026-12-23T20:43:07-06:00` Say which steps of the wild-number start bound are only written
`adf4261c1f48` `2026-12-23T20:42:58-06:00` Merge PR #2864 into the research batch
`89cea219e0da` `2026-12-24T13:17:20+11:00` Guarantee five order-15 wild number starts of score at most 46 per root
`7149d89ac22c` `2026-12-23T19:52:58-06:00` Merge pull request #2862 from Clear1nsight/review/lehmer-triples-status
`d7476d0d0a50` `2026-12-24T12:44:12+11:00` Record Russell’s registered solution to the odd-exponent question in #1144
`567bd5b7c333` `2026-12-23T19:34:30-06:00` Merge pull request #2859 from 1337isnot1337/review/li-structure-1223
`0aadc14bb902` `2026-12-23T19:32:24-06:00` Match the Kauers–Koutschan catalogue entry to its Lean status
`5511602c986d` `2026-12-23T19:30:00-06:00` Retire the one-off Li structure workflow and link its passing run
`593f83c5f26f` `2026-12-23T19:30:00-06:00` Merge PR #2856 into the reviewed research batch
`208d0bf9d53a` `2026-12-23T19:29:23-06:00` Correct stale Lean statements and quantify the basis
`16ba52cdb34a` `2026-12-23T19:29:23-06:00` Merge PR #2858 into the reviewed research batch
`2d943892d796` `2026-12-23T19:29:22-06:00` Merge PR #2855 into the reviewed research batch
`957800d57da6` `2026-12-23T19:29:22-06:00` Merge PR #2854 into the reviewed research batch
`ab7d97249491` `2026-12-23T19:29:21-06:00` Merge PR #2853 into the reviewed research batch
`dbf65b6344fa` `2026-12-24T12:13:24+11:00` Match A189281's printed order-thirteen recurrence to the Lean operator
`895b178a5eb8` `2026-12-24T12:13:07+11:00` Restore and audit the ten Li distance and branch theorems
`d365d5c45362` `2026-12-24T11:50:06+11:00` Prove quantitative reflected-pattern bounds for simultaneous affine copies
`f95936328301` `2026-12-24T11:38:47+11:00` Prove sharp conditional path thresholds of eleven and fourteen vertices in Lean
`85356b339621` `2026-12-24T11:27:51+11:00` Verify the exact degree and order threshold for disjoint digons in Lean
`aed4c671d6b0` `2026-12-23T18:13:31-06:00` Merge research into the reviewed research batch
`bcefac562f41` `2026-12-23T18:13:06-06:00` Merge pull request #2845 from 1337isnot1337/review/research-batch3-1223
`c7c052512006` `2026-12-23T18:11:45-06:00` State what Lean covers and repair a link in the Vizing note
`c7b8f4bc7123` `2026-12-23T18:11:22-06:00` Merge PR #2850 into the reviewed research batch
`7c54825a048c` `2026-12-23T18:11:22-06:00` Merge PR #2849 into the reviewed research batch
`40db9d5bf8b5` `2026-12-23T18:11:21-06:00` Merge PR #2848 into the reviewed research batch
`f768b91cbc64` `2026-12-24T10:56:31+11:00` Prove both real square spans and their dimensions for Conway 99
`22faa63db307` `2026-12-24T10:56:30+11:00` Verify the binary rank obstruction for Erdős 1158 in Lean
`a3bba1e85fa3` `2026-12-24T10:56:30+11:00` Prove strictness for one-sided domination quotients in Lean
`2cf7d259df63` `2026-12-23T16:37:04-06:00` State what Lean covers for edge reconstruction and clarify two sentences
`4c7a6d8e920c` `2026-12-23T16:37:02-06:00` Merge PR #2844 into the reviewed research batch
`aa78a70d72f1` `2026-12-23T16:37:01-06:00` Merge PR #2843 into the reviewed research batch
`8b08c3838a5f` `2026-12-23T16:37:00-06:00` Merge PR #2842 into the reviewed research batch
`a6ebaa782b56` `2026-12-23T16:30:42-06:00` Merge pull request #2840 from 1337isnot1337/review/research-lean-1223
`e768a20b6838` `2026-12-24T09:05:39+11:00` Characterize cancellation for the five-position signed equations
`5d84ac94a4a4` `2026-12-24T09:05:39+11:00` Verify the finite quartet and endpoint spacing bound for Erdős 866
`5bf54d698084` `2026-12-24T09:05:39+11:00` Count digit rectangles sharply under the two-representation cap
`44788730ca32` `2026-12-23T15:45:10-06:00` Clarify scope in the overlap, staging and adapted-row notes after review
`0b6bcc8a2e30` `2026-12-23T15:45:01-06:00` Merge PR #2839 into the reviewed research Lean batch
`7149e6c1ed38` `2026-12-23T15:44:59-06:00` Merge PR #2838 into the reviewed research Lean batch
`bbbf255cb2a5` `2026-12-23T15:44:56-06:00` Merge PR #2837 into the reviewed research Lean batch
`6f2e6a54a464` `2026-12-23T15:44:53-06:00` Merge PR #2810 into the reviewed research Lean batch
`0972242df8ec` `2026-12-23T15:35:24-06:00` Correct scope and wording found in review of the Lean partial results
`50681c2c4941` `2026-12-23T15:34:18-06:00` Merge PR #2833 into the reviewed research Lean batch
`aef94162589c` `2026-12-23T15:34:17-06:00` Merge PR #2832 into the reviewed research Lean batch
`ae347515266c` `2026-12-23T15:34:17-06:00` Merge PR #2831 into the reviewed research Lean batch
`a31eb1a54f00` `2026-12-23T15:34:17-06:00` Merge PR #2830 into the reviewed research Lean batch
`b26aa544fca4` `2026-12-23T15:34:17-06:00` Merge PR #2829 into the reviewed research Lean batch
`054523ffab70` `2026-12-23T15:34:17-06:00` Merge PR #2828 into the reviewed research Lean batch
`30030f2511ea` `2026-12-23T15:34:16-06:00` Merge PR #2825 into the reviewed research Lean batch
`d2418a0f2825` `2026-12-23T15:34:16-06:00` Merge PR #2824 into the reviewed research Lean batch
`f1a0f7f514c5` `2026-12-23T15:34:16-06:00` Merge PR #2823 into the reviewed research Lean batch
`6678c0dd889b` `2026-12-23T15:34:16-06:00` Merge PR #2814 into the reviewed research Lean batch
`fa39f96338d4` `2026-12-23T15:31:24-06:00` Merge pull request #2835 from 1337isnot1337/review/research-batch-1223
`42dda01f75a7` `2026-12-24T08:08:03+11:00` Sharpen two-turn guarded staging in Lean and determine the exact load bound
`8f234ec6ad32` `2026-12-24T08:06:58+11:00` Verify the Berge–Fulkerson doubled-edge converse and count labelled lifts in Lean
`5fdec4e9a9be` `2026-12-24T08:06:58+11:00` Derive the Rota flag transfer from adapted rows in Lean
`2a3adefb1a27` `2026-12-23T10:55:50-06:00` Clarify three statements and link the new notes after review
`b9624c2b6c66` `2026-12-23T10:54:37-06:00` Merge PR #2820 into the reviewed research batch
`8a78b41e770d` `2026-12-23T10:54:37-06:00` Merge PR #2819 into the reviewed research batch
`b8fe3277bdde` `2026-12-23T10:54:37-06:00` Merge PR #2816 into the reviewed research batch
`80dc28e869e0` `2026-12-23T10:54:37-06:00` Merge PR #2815 into the reviewed research batch
`cb0500d28fcb` `2026-12-23T10:54:37-06:00` Merge PR #2813 into the reviewed research batch
`ef723baa0dfb` `2026-12-23T10:54:36-06:00` Merge PR #2812 into the reviewed research batch
`87e6661578d4` `2026-12-23T10:54:36-06:00` Merge PR #2811 into the reviewed research batch
`c0b19d653186` `2026-12-23T10:54:36-06:00` Merge PR #2809 into the reviewed research batch
`b12a9dbaf5da` `2026-12-23T10:54:36-06:00` Merge PR #2807 into the reviewed research batch
`688a9f2b1677` `2026-12-23T10:43:23-06:00` Merge pull request #2827 from Clear1nsight/review/laborde-status
`fcd75a03d9d6` `2026-12-23T10:43:16-06:00` Merge pull request #2821 from Clear1nsight/review/node-kayles-spider-replay
`f40907e86184` `2026-12-24T01:34:35+11:00` Verify weighted pentagon cuts and equality for Erdős 23 with a bipartite remainder
`4241f7a61ffc` `2026-12-24T01:25:55+11:00` Verify the three-type EFX floor criterion including zero entries in Lean
`58b8d7f3319c` `2026-12-24T01:25:54+11:00` Pack connected cyclic 2-plexes and disjoint binary near-transversals in Lean
`f75cf8ca78e3` `2026-12-23T23:25:15+11:00` Use both shores to repair two-block cuts in the Hajós reduction
`85a423fd097a` `2026-12-23T23:18:35+11:00` Decide mod-four switching certificates by eliminating forced equations
`2fcd63e0a253` `2026-12-23T23:13:34+11:00` Expand any vertex to a clique in odd prime degree path partitions
`825bb5f93301` `2026-12-23T23:06:56+11:00` Record the reported counterexamples to Laborde–Payan–Xuong
`80dcf1c7349d` `2026-12-23T22:30:44+11:00` Verify simultaneous Strong Target pebbling and exact single-target thresholds in Lean
`6e74af43f15c` `2026-12-23T21:25:09+11:00` Discharge the triangle-free edge bound and verify the degree and order cases in Lean
`96b73b2796e2` `2026-12-23T20:30:49+11:00` Verify the sharp metric line count in Lean and audit its statement
`e0ad378e5041` `2026-12-23T19:50:02+11:00` Route simultaneous pebbling demands with a common-neighbour condition
`ab02772475dc` `2026-12-23T19:50:02+11:00` Extend the triangle-free independence ratio bound to density 1/10
`fa3b28d5f2b3` `2026-12-23T19:50:02+11:00` Obtain the sharp line-count order at aspect ratio at most two
`8bc641917125` `2026-12-23T19:03:29+11:00` Construct terminal sets for odd graphs with s congruent to 5 mod 8
`92864e25e2ce` `2026-12-23T19:02:59+11:00` Lower the uniform odd-cycle coefficient from 24 to 23 in Lean
`2f16b4db18a5` `2026-12-23T19:02:59+11:00` Prove the orientation spectrum interval for pseudoforests
`1fd79b1e06a0` `2026-12-23T19:02:59+11:00` Correct the status of Songsuwan’s second Node-Kayles conjecture
`e742d394c969` `2026-12-23T16:45:30+11:00` Prove the uniform 24k² odd-cycle bound using sparse centres
`9580527eb401` `2026-12-23T15:52:04+11:00` Halve the odd-cycle bound to 32k² and prove 24k² + 104k in Lean
`9713121885ac` `2026-12-23T15:26:05+11:00` Prove the coefficient-64 odd-cycle bound and covering form in Lean
`733cf89eb26f` `2026-12-23T15:10:19+11:00` Verify the exponential moment on a finite uniform box in Lean
`f4feafedd690` `2026-12-22T22:00:54-06:00` Bound short-shift dispersion in Erdős 36 distance exchange obstructions
`7ad386ead164` `2026-12-23T14:44:54+11:00` Characterise induced cycles retaining all direct branch edges in subcubic cores
`5e828b80eb65` `2026-12-23T14:40:31+11:00` Shorten the misère cutoff for leaves attached at one support
`8471e7b11ef2` `2026-12-22T21:38:40-06:00` Prove simultaneous color transfer at three arbitrary signed shifts for Erdős 36
`2c9624c1af50` `2026-12-23T14:38:14+11:00` Sharpen the quadratic odd-cycle bound to 64 times the square of the colour count
`b4d952fd2118` `2026-12-23T14:21:03+11:00` Test list edge colorings by strongly connected components of list entries
`bf9ae8e81bfb` `2026-12-22T21:19:38-06:00` Locate the sharp end-transfer threshold for a partition passing the endpoint test
`d6b9bdfa6147` `2026-12-22T21:15:05-06:00` Force gaps at reflected shifts with two nonnegative exchanges
`8b63151063c1` `2026-12-23T14:13:53+11:00` Repair parity constraints for quartic bipartite graphs of small binary nullity
`3c41a93b6641` `2026-12-23T14:07:42+11:00` Sharpen the split and orbit bounds for the balanced rainbow K2,3 problem
`b2fed4be529c` `2026-12-22T21:06:31-06:00` Preserve the equation rows in GitHub rendering
`1ba9c94ba1a9` `2026-12-22T21:05:34-06:00` Exclude finite attainment through four consecutive shifts for Erdős 36
`0e935261d822` `2026-12-23T14:03:54+11:00` Bound legal six-set split scores at every root for the order-15 wild number
`acab17ff81eb` `2026-12-23T13:57:16+11:00` Extend majority list choices across overlapping target blocks
`7859a9028e48` `2026-12-22T19:18:33-06:00` Merge pull request #2803 from Clear1nsight/review/second-neighborhood-overlap
`f7f3c6e4aaa9` `2026-12-22T19:17:56-06:00` Merge branch 'research' into review/second-neighborhood-overlap
`a722dcbb23ef` `2026-12-22T19:17:24-06:00` Merge pull request #2802 from Clear1nsight/review/majority-target-lists

## 9. Provenance & Artifacts

| Artifact | Content |
|---|---|
| `SOLVED_CONJECTURES_DEC25_DELTA.md` | this file |
| `LINK_DAG.json` | 322 nodes / 361 edges |
| `T0_CLAIMS_LEDGER.jsonl` | 9881 claims, chmod 0644 |
| `INTERPOSE_HITS.json` | 7 pillar runs, all hit, `law5_guard` active |
| `PORTAL_1337_DEC25_RECEIPT.md` | <=30-line receipt |
| `raw/MAIN_COMMITS.jsonl` | 215 commit+file records |
| `raw/MAIN_FILES.tsv` | 854 changed file entries |
| `raw/T0_FORMALIZATIONS.txt` | 24 concise formalization/scope docs |
| `raw/T0_NEW_RESULT_DOCS.txt` | 48 added result docs, verbatim |
| `raw/T0_MAIN_RESULTS_DIFF.patch` | complete `results/` diff |
| `raw/AUTHOR_REPOS.json` / `raw/AUTHOR_GRAPH_DETAIL.json` | 54 public repos / 9 updated detail |
| `solved-conjectures/` | read-only blobless mirror |
