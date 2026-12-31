# LPI-444 Grothendieck Portal Map
## Lossless Full-PR & Branch Excavation — `Foundation-0/math0` (all open PRs) + `[REDACTED_SECRET:private_org_ref]` (all merged/open PRs + main tree) through the Grothendieck Lens

**VIBE-SCOUT-LPI444 · read-only against GitHub (no pushes/comments/PRs) · strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`) · all pagination via `gh api --paginate --slurp` (SOP-9 zero truncation)**

Companion artifacts: `LPI444_MATH0_OPEN_PRS.json`, `LPI444_DEFINITION_ALL_PRS.json`, `LPI444_INTERPOSE.json`, `SHA256SUMS.txt`. Raw-T^0 dossiers (verbatim file:line quotes) preserved at `/tmp/lpi444_dossiers/{shtuka,arith,albert,definition}.md` during the session; every mapped claim below is grounded in those raw excerpts.

---

## Section 0 — Lossless Coverage Receipt

| Corpus | Total | Inspected | Zero-drop check |
|---|---|---|---|
| `Foundation-0/math0` open PRs | **162** | 162/162 (metadata + body + changed-file list each) | 0 `files_error`; pagination `--paginate --slurp per_page=100` flatten-verified |
| `Foundation-0/math0` branches | **182** (181 non-`main`) | 182/182 listed with SHAs | full branch inventory in `LPI444_MATH0_OPEN_PRS.json` |
| `[REDACTED_SECRET:private_org_ref]` PRs (all states) | **60** = 48 merged + 10 open + 2 closed-unmerged (#2, #3) | 60/60; file lists for all 58 merged+open | 0 `files_error` |
| `[REDACTED_SECRET:private_org_ref]` branches | **60** (59 non-`main`) | 60/60 listed | full inventory in `LPI444_DEFINITION_ALL_PRS.json` |
| `definition` main tree | 405 `.lean` / 137 `.md` / 160 `.py`; 56 study dirs with Lean; core `lean/Definition/`: 7 modules + aggregator + `Check.lean` (244 top-level declarations) | shallow-cloned to `/tmp/lpi444_def_clone`; all 10 open-PR refs (`refs/pr/13,15,17,18,20,21,22,34,41,42`) fetched and inspected | declaration names verified by grep from raw T^0 |
| `math0` raw T^0 excerpts | **44 open PRs** raw-fetched via `gh api contents?ref=<head_sha>` (13 shtuka/Laver + 15 arithmetic + 16 Albert/Hodge cluster) | 44/44, zero fetch failures | verbatim file:line quotes in dossiers |
| LPI-443 synthesis | `HG_FRONTIER_SYNTHESIS.md` (57 lines) read in full | 10 Round-3 breakthroughs + 7 OPEN items mapped | — |
| Interposer run | `portal_ingest_interpose.py` exit 0 | 4/7 pillars hit; `pure_math_formal` score 9 (matched primitives incl. `spectral_inertia_duality` [hodge/mellin/self-adjoint/divisor], `formal_lean_certificate`, `collective_sheaf_game_topology` [cocycles]); 8 RAG hits | `LPI444_INTERPOSE.json` |

**Tier counts (math0, all 162 accounted for):** Tier A = **8** (PRs #294, #452, #453, #456, #463, #469, #501, #531); Tier B = **42**; Tier C = **112**. Nothing silently omitted (LPI-346): every PR appears in Section 2 with a 1-line raw-T^0-backed justification, including vocabulary traps.

---

## Section 1 — Complete Index of `[REDACTED_SECRET:private_org_ref]` (Main + All Merged PRs + All Open PRs)

`definition` is the **bare-operator bedrock of `lsernau/abc-lean@6b1a33c`** (the Lean abc/GRH formalization): it extracts the `AdelicModel` universal-property stack into pure-`Init` Lean (axioms ⊆ {propext, Classical.choice, Quot.sound}, audited in `Check.lean`). All declaration names below were verified by grep from the raw clone.

### 1A. Core categorical bedrock — `lean/Definition/` (main)

| Module | Key verified declarations (file:line) | Bare operator | Grothendieck pillar |
|---|---|---|---|
| `Premodule.lean` | `MatrixAction` (L16), `BarePremodule` (L30) with universal properties `mem_mapSup`/`mem_infComap` (L41-49), `modular` rank-nullity (L51), `BareValuedModule` (L202), `BareRankModule` (L243), `rank_nullity` (L268) | element-free modular lattice of subobjects + rational valuation; matrix morphisms as an abstract category | universal-property/categorical bedrock for motives (rigid ℚ-linear categories) |
| `CatZero.lean` | `BareCatZeroCone` (L17), polarization `inner_eq`, Cauchy–Schwarz `inner_sq_le_normSq_mul_normSq` (L132) | cone sum `∔` (twice midpoint), inner product, squared distance | CAT(0)/Hodge-index geometry substrate |
| `PlaceLattices.lean` | `BarePlaceModule` (L54) with homothety twist `π^s`, `IsRay` (L242), `BareIntegralStructure` (L249), `truncatedIndex` (L302) + `truncatedIndex_eq_iff_saturation` (L970) | per-place lattice rays; local saturation defect | Arakelov/local-to-global gluing |
| `AdelicSlope.lean` | `BareAdelicHeight` (L22), kernel-index law `η_kernel_add_index_le` (L36), `WeightedPlace` (L106), `totalTruncatedIndex` (L135), `presentation_gap` (L331), `finitePlaces_slope_fails_of_neg_local_gap` (L415), `IsEnvelope` (L466), `lipschitz_submodularity_formula` (L580) | adelic height; master **Bost slope inequality** as weighted per-place truncated-index sum; Lipschitz submodular envelopes | slope/Arakelov degree theory |
| `Witnesses.lean` | `M3` non-distributive diamond (L25, `non_distributive` L124), `Tripod` cone (`strict_superadditivity` L375, `non_cancellative` L386, `non_associative` L398), `twoPlaces` independent {2,3}-adic places (L718-730), envelope witnesses on M3 (L855-995) | finite countermodel gallery proving axiom independence | obstruction methodology |
| `PiBase.lean` | `rescalePremodule`/`rescaleCatZeroCone`/`rescaleAdelicHeight`, `rescale_slope_iff` (L144) | scale invariance of the whole stack | uniformity |
| `ResidualEqualizer.lean` | `PrunedRankCoreAbs` (L35), `mul_mem_derived_abs` (L56) (pruned-axiom derivation), `residual_supermodularity` (L120), `slope_inequality_residual` (L175) | residual kernel-minus-index equalizer | axiom-redundancy certificates |
| `Check.lean` | ~700 `#print axioms` lines, zero declarations | axiom audit | certification |

### 1B. Explorations — `explorations/lean/Explorations/` (main; 33 modules, pure-Init)

- **S6Parent suite** (16 modules): `WittJetObstruction.lean` (1826 lines; `all_integer_pole_inequality_iff_four_cuts` L424), `TowerObstruction.lean` (`slope_and_room_force_235_over_42_l_bound` L149), `PlueckerTransposeRigidity.lean` (`plucker_m2_crossing_identity` L101, `crossing_tensor_phase_transition` L214), `Op2Duality.lean` (forced-mode quotient duality: sequence strip = charpoly division = generating-function pole cancellation), **`AdamsSurvival.lean`** (`psi1` rank-1 Adams operation `x→x^m` L19, `psiPair` root flip, `adams2` rank-2 spectral Adams operation `(t,q)→(V_m(t,q),q^m)` L23, `dickson` Dickson polynomials L26 — **genuine Adams/K-theory-adjacent operators**), `AdelicAlignment.lean` (`IntPriceSystem` L19, `int_bost_presentation_supermodularity` L162), `CollectiveWittObstruction.lean`, `UnfoldingInvariance.lean`.
- **CoreBridge.lean**: 5-adic rank-2 place-module models (`p5Rank2PlaceModule` L268) — same Gram/det, different mod-5 kernels.
- **Lpi259PiCerts.lean**: marked log q-derivative Witt-carry certificates (`dlog_marked_carry_exact` L119).
- **S5HermitianUnitCerts.lean**: non-central Hermitian units in ℤ[SL₂(F₃)], Wedderburn blocks; **S5MilgramCerts.lean**: Milgram phases; **TriadCerts.lean**: Coxeter classification.

### 1C. Key studies on main (Lean)

| Study | Verified content | Pillar |
|---|---|---|
| `discrete-hodge-spectral-expanders` (20 modules) | `Hodge.lean`: `Cochain`, `grad`, `curl`, `gradT`, `curlT`, `L0`,`L1`,`L2` (discrete Hodge Laplacians); `AlonBoppana.lean` | **Hodge theory** (simplicial) + spectral expanders |
| `coding-homology-bounds` (39 modules) | `Chain.lean`: `IsComplex`, `Cycle`, `Boundary`, `Homology`, `homology_iff`; `Matroid.lean`, `MacWilliams.lean` | **homological algebra** (chain complexes, CSS/Tanner codes, matroids) |
| `order-lattices-dilworth-hall` | `Lattice.lean` (`IsModular`, `IsDistributive`), `Matching.lean` (Dilworth/Hall), `Sperner.lean` | order/lattice theory |
| `combinatorial-games-nimbers-dyadics` | `NimberField.lean` (`nimMul` — nimbers form a field), `PartizanConway.lean` (`PGame`) | combinatorial game theory |
| `witt-pole-spectrum` | `Witt3Power.lean` (`filt`, `grad` — Witt 3-power filtration), `Superadditive.lean` (`IsSuperadditive`) | **Witt vectors** |
| `definition-depth-spectrum`, `extremal-ramsey-turan-ekr`, `contextuality-wigner-magic-thresholds`, `stochastic-algebraic-coupling` | depth-spectrum realization/obstruction; Turan/Ramsey/EKR; Pauli contextuality + triorthogonal codes; Dobrushin coefficient + holonomy | mixed |

### 1D. Merged PRs (48) — grouped

- **Core definition/hunt (7):** #6 (tower-collapse correction, Direction 2), #12 (L-02 Witt pole bound, inner exponent 59), #14 (L-00 frontier orientation), #16 (L-05 layer-3 bare core: place modules, integral structures, local index, 2-adic), #19 (φ-quotient convergence Lean proofs), #38 (depth-spectrum classification + irrational supremum obstruction), #49 (Witt pole spectrum: superadditive stability, three-coordinate pole).
- **Site/meta (2):** #8 (hunt site launch), #11 (social preview).
- **Math studies with Lean (7):** #62 discrete Hodge, #63 coding/CSS homology/matroid, #64 nimbers/dyadics, #65 order/lattice/Dilworth/Hall, #66 Turan/Ramsey/Schur/EKR, #53 stochastic-algebraic coupling, #61 contextuality/Wigner magic.
- **Physics/engineering exact-rational certificate studies (32, orthogonal to Grothendieck):** #23–#37, #39–#48, #50–#52, #54–#60 (blood-continuum, grid/struct/dose/evid/battery/hydro/fusion/electro/coldchain/desal/SMR/geo/carbon/GFM/rail certs, desalination second law, electrocatalysis, physics axiom-deletion, SSB dendrite, divertor, universal-cert unification, Floquet, reversible pebbling, grid resilience Braess, rigidity prestress, epidemic, equilibrium transport, mechanism matching, packing/gyro, control waterbed).

### 1E. Open PRs (10)

| PR | Content (raw T^0) | Assessment |
|---|---|---|
| #13 | `LiftedConeDefect`: 5-tuple (C, C_fact, Sym², W, μ₃) Hadamard-lift defect with dual pricing functional W (W(x)≥0>W(Sym²x)); cubic moment envelope `max(0,1−3r²−2r³) ≤ 27F ≤ 1−3r²+2r³`; Python verifiers (not Lean) | Tier B tooling: cone-defect killgates |
| #15 | `THE_DEFINITION_PLAIN.md` (428 lines): AdelicModel in plain English, line-by-line against DEFINITION.md; four layers + single existence theorem `AdelicModel.nonempty` | definitional bedrock documentation |
| #17 | `lean/Definition/NoSeed.lean`: four-point game over Int — `Tree4` Buneman condition; 4-cycle metric = sum of two cut metrics violates tree condition (4 > 2) | metric-geometry obstruction tooling |
| #18 | `CyclotomicGluing.lean` (673 lines, **only in this PR ref, not on main**): central-involution fiber-product gluing `Z[C₂] = Z ×_{F₂} Z`, Hurwitz-order F₂-rank computation, Rim–Milnor cyclotomic gluing Smith normal forms on Z[C_{p^a}] | **cyclotomic/gluing paradigm fuel** |
| #20 | `DefinitionMasterTheorem.lean` (1744 lines): n-point Gram-Defect Telescoping Law `‖S_n‖² = aᵀGa + 2ΣΔ_cone`, Woodbury–Schur `c_k = c/(1+kc)`, golden-ratio tower feasibility, exact 69/32 four-point non-tree violation; `WdCsdMasterTheorem`: Kubo–Ando operator geometric-mean optimality | cone/rigidity master theorems |
| #41 | `studies/universal-rational-certificates/`: `UniversalCert.lean` (580 lines, **Mathlib-based** — the only Mathlib-dependent PR file), corner bounds via multivariate MVT, exact-rational certificate compiler | exact-rational tooling |
| #21, #22 | continuum Wick duality / Wick–Bernoulli φ-vs-π studies (Python) | orthogonal |
| #34, #42 | AeroCert-Q motor verifier; stellarator coil tradeoffs (physics/engineering) | orthogonal |

### 1F. Closed-unmerged

PRs **#2, #3** (recorded separately per instructions; not mined for content).

---
## Section 2 — Complete Triage Table of ALL 162 `Foundation-0/math0` Open PRs

Tier A = direct Grothendieck/Motives/Hodge/Topos/Shtuka paradigm fuel · Tier B = exact-operator/obstruction/formal-tooling transfer · Tier C = orthogonal (1-line raw-T^0-backed justification each; vocabulary traps flagged). Counts: **A=8, B=42, C=112, total=162 — zero drops.**

| PR | Head ref | Title | Files | Tier | Justification (raw T^0-backed) |
|----|----------|-------|-------|------|-------------------------------|
| #97 | `levent-alpoge-dec7` | Add statements_only: 41 unproved Lean statements from Alpöge's release, with provenance README | 47 | **B** | Inventory of 41 unproved Lean statements from Alpoge abc-lean release — formal-tooling provenance map |
| #98 | `feat/alpoge-oai-tower-fidelity-bridge` | Compare three effective abc bounds and certify cubic approximation thresholds | 64 | **C** | Comparison of three published effective abc tower constants — bookkeeping only, no new operator (raw T^0: README 'N0 novelty label') |
| #117 | `feat/second-wall-artin-hasse-kummer` | The second-wall quadratic congruence, Artin–Hasse cure and Kummer selection rule | 11 | **C** | p-adic congruences/irregular primes via Artin-Hasse factors; 'Kummer selection rule' = Bernoulli irregular primes, NOT Kummer scheme theory (raw T^0 flag) |
| #136 | `feat/fdn0-subdomain` | Move the site to math0.fdn0.org | 6 | **C** | Website subdomain move (math0.fdn0.org) — ops, 'site' is not a topos site |
| #147 | `study-rational-abc-commentary` | A reading commentary on the Alpöge rational abc proof | 6 | **C** | Reading commentary on Alpoge rational abc proof — expository, no new operators |
| #192 | `feat/site-curvature-rigidity-writeup` | site: curvature-rigidity interactive writeup + featured card | 0 | **C** | Website writeup card (0 changed files) — content PR, verify separately |
| #201 | `feat/post-abc-internal-engine-refinement` | Post-abc internal engine: step-16/32 rational refinements (91/8, 181/16), O(q log q) short-tangent bounds and Fin-4 non-tree witness | 9 | **B** | Post-abc engine step-16/32 rational refinements — exact abc operator tuning |
| #202 | `feat/generic-many-term-abc-and-expansion` | Generic many-term abc, mixed Fermat–Catalan, and polynomial/Möbius expansion | 16 | **B** | Generic many-term abc + mixed Fermat–Catalan + Möbius expansion — abc operator family |
| #203 | `feat/hilbert-book-signed-inertia-cone` | Hilbert-Book cone realization of inverse Pick kernels (CatZeroCone axioms), exact sharp minima n_min(1..7), and sub-3r bounds | 30 | **B** | Inverse Pick kernels via CatZeroCone axioms — cone/signature realization; bridges definition/BareCatZeroCone |
| #204 | `feat/lorentzian-causal-reconstruction-saturation` | Sharp saturation law for redundant Lorentzian causal-interval reconstruction | 12 | **C** | Lorentzian causal-interval reconstruction saturation — relativity, orthogonal |
| #205 | `feat/erdos-1157-exact-three-edge-thresholds` | Erdős #1157: exact three-edge and four-edge extremal threshold families via local rounding | 11 | **C** | Erdos 1157 exact extremal thresholds — extremal combinatorics |
| #206 | `feat/ramsey-multiplicity-k5-k6-records` | Ramsey multiplicity upper bounds for K_5 and K_6 via balanced signed 4-cube graphons | 12 | **C** | Ramsey multiplicity K5/K6 via graphons — extremal combinatorics |
| #207 | `feat/mixed-linear-reciprocal-rado-thresholds` | Mixed linear-reciprocal Rado numbers: exact infinite progressions and uniform O(k) bounds | 13 | **C** | Mixed linear-reciprocal Rado numbers — combinatorial number theory, orthogonal |
| #208 | `feat/rectangular-three-support-davenport-spectrum` | Exact three-support Davenport spectrum and extremum of centered integer rectangles | 11 | **C** | Three-support Davenport spectrum — additive combinatorics |
| #209 | `feat/q2-sub-87-variance-record-and-krein-hierarchy` | Sub-87 variance-influence inequality (binary sub-63) and general-dimension Krein hierarchy | 14 | **B** | Variance-influence + general-dimension Krein hierarchy — moment/Krein spectral tooling |
| #210 | `feat/belyi-syzygy-master-criterion` | Belyi-Syzygy Master Criterion: orbifold defect law, Diophantine recoveries, and arithmetic obstructions | 12 | **B** | Riemann-Hurwitz defect law as pure rational (Rat) bookkeeping; orbifold/Belyi vocabulary NOT formalized as schemes/stacks (raw T^0 flag) |
| #211 | `claude/relaxed-brown-uhbgwf` | Frontier atlas after the December 2026 proofs; Erdős 373, Artin's primitive roots and Pillai by composition | 36 | **C** | Frontier atlas commentary (Erdos 373, Artin primitive roots) — survey, no new operators |
| #212 | `feat/hilbert-book-eventual-exact-slope-2` | Hilbert-Book signed-inertia realization: exact eventual arm count n_min(r) = 2r + 3 | 5 | **B** | Hilbert-Book signed-inertia exact eventual arm count n_min(r)=2r+3 — cone combinatorics tooling |
| #224 | `feat/erdos-782-373-939-52-uniform-superelliptic` | Lean formalisation over abc-lean: uniform superelliptic finiteness and Erdős Problems #782, #373, #939, #52 | 24 | **B** | Uniform superelliptic finiteness formalized over abc-lean — arithmetic formalization transfer |
| #230 | `feat/towell-fourth-conjecture-even-k-complete` | Exact even-coefficient Rado thresholds for the same equation family as Towell's fourth conjecture | 6 | **C** | Towell fourth conjecture even-k Rado thresholds — combinatorics |
| #241 | `feat/sharp-iterated-expansion-stratified-subspace-descent` | Sharp iterated expansion, stratified subspace descent, and unilateral Case-4 Mobius rigidity | 23 | **C** | Iterated expansion + subspace descent — combinatorial 'descent', not scheme descent |
| #257 | `ops/scope-math0-ci` | Scope Math0 CI to affected proofs and inputs | 4 | **C** | CI scoping ops PR — infrastructure |
| #268 | `feat/sub-7-5-rational-abc-and-threshold-decoupling` | Sub-7.375 projective rational abc, threshold decoupling, and Belyi-Syzygy fusion | 18 | **B** | Explicit abc slope constants 11799/1600 etc. over unreviewed abc-lean@6b1a33c; Belyi-Syzygy rows are assumed-equation bookkeeping (raw T^0 flag) |
| #270 | `study/cross-field-bridges` | Which math0 results carry over to other fields? | 25 | **C** | Cross-field bridges audit — meta audit, no operators |
| #271 | `feat/erdos-635-window-exact-max-card` | Erdős #635: exact maximum for N < 5t and the boundary at N = 5t | 18 | **C** | Erdos 635 exact maximum — extremal combinatorics |
| #272 | `feat/m-adic-minkowski-peaks-and-padic-period-law` | Formalize m-adic Minkowski peaks and the odd-prime p-adic period law | 11 | **C** | Minkowski geometry-of-numbers Davenport peaks + p-adic dynamical period law on Z_p; 'Minkowski' flagged, no scheme content |
| #273 | `feat/davenport-3d-support5-gap-and-cube-law` | Three-dimensional box Davenport constants: support-5 gap closure and the cube law | 15 | **C** | 3D box Davenport constants — additive combinatorics |
| #275 | `feat/universal-curvature-rigidity-master-bridge` | Universal curvature-rigidity master bridge and minimal obstruction quartet | 11 | **B** | Universal curvature-rigidity master bridge + obstruction quartet — rigidity operator tooling |
| #276 | `feat/even-row-bipartite-ramsey-multiplicity` | Even-row bipartite Ramsey multiplicity: universal lower bound, boundary obstruction, and exact 10-, 12-, and 14-row results | 6 | **C** | Even-row bipartite Ramsey multiplicity — extremal combinatorics |
| #277 | `feat/erdos-811-rainbow-cliques-conjecture` | Resolve Erdős Problem #811 (Axenovich–Clemen rainbow cliques conjecture) | 16 | **C** | Erdos 811 rainbow cliques — extremal combinatorics |
| #292 | `feat/threshold-cmi-private-tag-sharpening-and-kl-walls` | feat(study): sharpen Steinke-Zakynthinou threshold-CMI constant from 300 to <4.01 nats in Pure-Init Lean 4 | 11 | **C** | Threshold-CMI constant sharpening — information theory |
| #294 | `feat/hasse-weil-fe-and-modularity-refutation` | Hasse–Weil functional equation, analytic parity, width-1 modularity over Q, and formal-conjectures refutation | 25 | **A** | Kernel-checked Hasse-Weil FE Lambda(2-s)=w*Lambda(s), w=+-1, level supported exactly at bad primes, critical strip, parity=sign (BSD); built from 1405 bsd-further modules |
| #304 | `feat/frankl-union-closed-zero-axiom` | Add zero-axiom Frankl union-closed sets formalization and exact probe | 4 | **C** | Frankl union-closed zero-axiom — extremal set theory |
| #308 | `study/nonsplit-brouwer-k3-stability` | Add non-split Brouwer k=3 stability, sharp hub perturbation and exact descent study | 7 | **C** | Non-split Brouwer k=3 stability — fixed-point theory; 'descent' is combinatorial |
| #309 | `study/erdos23-odd-girth-7-sharp` | Add end-to-end Lean 4 proof of Erdos odd-girth >= 7 bipartization (N^2/49) and low-C5 bound | 6 | **C** | Erdos odd-girth bipartization Lean proof — extremal combinatorics |
| #310 | `study/erdos23-girth9-and-why-peels` | Add exact girth-9 bipartization certificates and future-back unlocks | 11 | **C** | Girth-9 bipartization certificates — extremal combinatorics |
| #311 | `feat/odd-girth-k5-frankl-efgw` | Add odd-girth-11 bipartization (N²/121), union-closed 27/55 and 23/47, and square-energy join studies | 10 | **C** | Odd-girth-11 bipartization + union-closed — extremal combinatorics |
| #314 | `feat/uniform-odd-girth-spectral-turan-union-closed` | Add odd-girth uniform bound, weighted spectral Turan rank 3, and union-closed triples studies | 36 | **C** | Odd-girth uniform bound + spectral Turan — spectral extremal combinatorics |
| #315 | `feat/erdos-361-freiman-reconciliation` | Compare the bounds for Erdős 361 and 616 and check the first crossover | 3 | **C** | Erdos 361/616 Freiman reconciliation — additive combinatorics audit |
| #318 | `feat/polygonal-l28-and-binary-polyhedral-torsion` | Add L(28) polygonal multiplicity and binary polyhedral torsion studies | 18 | **B** | Binary polyhedral torsion — finite subgroups of SU(2), group/representation transfer |
| #319 | `feat/zeta-simple-or-double-record` | Raise the simple-or-double zeta bound to 1821503/1864813 under the challenge RH foundation | 25 | **C** | Simple-or-double zeta-zero multiplicity statistics under assumed RH foundation — analytic number theory, no scheme/motive operator |
| #320 | `feat/matrix-completion-constant-and-parity-obstruction` | Tighten the matrix-completion constant from 2^43 to 383,897,395,288 and show an even-permutation parity break | 7 | **C** | Matrix-completion constant + parity obstruction — combinatorial matrix theory |
| #331 | `content/blog-07-spherical-contraction-dihedral-selectivity` | Blog post 07: contraction on the sphere, rounding without drift, dihedral blocks and resonant pushes | 9 | **C** | Blog 07 spherical contraction dihedral — expository |
| #335 | `content/blog-08-pushforward-moments-chirality-wy` | Blog post 08: sums over pairs read off a small table, mirror images it can't see, and reflections in one block | 9 | **C** | Blog 08 pushforward moments chirality — probability 'pushforward', expository |
| #343 | `feat/bapat-gurvits-exp-v39-and-erdos36-lp` | feat(math0): sharpen Bapat-Gurvits stability to exp(V/39), Erdős 36 cubic drop, and 32-state optimal routing | 4 | **C** | Bapat-Gurvits stability exp(V/39) — operator stability, orthogonal |
| #345 | `feat/tripod-schur-reflection-wall` | feat(lean): add pure-Init TripodSchurReflectionWall (125 theorems + exact verifier) | 3 | **B** | TripodSchurReflectionWall: 125 pure-Init theorems — formal Lean kernel tooling |
| #354 | `study/taletskii-general-k-fugacity` | Add general-k hard-core fugacity law and connected counterexamples for Taletskii's inequality | 19 | **C** | Taletskii general-k fugacity — statistical mechanics combinatorics |
| #356 | `study/taletskii-k4-core-10311710` | Prove connected Taletskii k = 4 for degrees in {0,1,2,3,5} and bound mixed cores | 25 | **C** | Taletskii k=4 connected cores — combinatorics |
| #357 | `study/erdos23-radius-inequalities-6af52b76` | Prove the sharp fractional odd-cycle cover for all k and give partial cut and stability results | 37 | **C** | Sharp fractional odd-cycle cover — extremal combinatorics |
| #359 | `feat/eim1-post05-exact-math` | Deepen the exact mathematics in EIM-1 Post 05 | 9 | **C** | EIM-1 Post 05 exact math — blog/expository |
| #360 | `feat/laver-second-order-arithmetic` | Add study: second-order arithmetic in the Laver inverse limit | 5 | **C** | Laver-table profinite inverse limit interpreting second-order arithmetic; UNCOMPILED blueprint full of axioms; 'inverse limit' is profinite, not Grothendieck |
| #362 | `feat/erdos934-local-bound-and-spectral-gap` | erdos_934_local_bound: N1 local degree-sensitive bound and spectral gap proof | 4 | **C** | Erdos 934 local bound + spectral gap — extremal combinatorics |
| #363 | `taletskii-k4-connected-potential-refutation` | Taletskii k = 4: connected potential bound refuted | 5 | **C** | Taletskii k=4 potential refutation — combinatorics |
| #364 | `feat/formal-conjectures-lean4-proofs` | Add formal-conjectures-lean4: 17 kernel-verified Lean 4 proofs | 104 | **B** | 17 kernel-verified Lean 4 proofs (formal-conjectures) — formal tooling |
| #368 | `study/kintali-counting-and-scaled-kannan-audit` | Add Kintali counting and scaled Kannan audit study | 8 | **C** | Kintali counting / Kannan audit — combinatorics audit |
| #369 | `study/dec25-math-eight-paper-audit` | Add eight-paper audit study of the Dec 25, 2026 openai/math release | 13 | **C** | Eight-paper audit of Dec 25 math release — meta audit |
| #370 | `study/dujella-torsion-bsd-mellin-stress-test` | Add Dujella torsion and BSD Mellin-bound stress-test study | 18 | **B** | Verified BSD-type invariants (rank>=18, Sha quotient) + certified obstruction to Mellin-bound method on ICARM 5641 curve |
| #377 | `study/cutoffs-line-parity-spectral-lifting` | Add cutoff classifications, line-all-even bounds, and spectral sign lifting study | 22 | **C** | Cutoff classifications + spectral sign lifting — Markov chain combinatorics |
| #380 | `study/qldpc-126-42-8-weight8` | Add exact-certified [[126, 42, 8]] weight-8 CSS qLDPC code study | 22 | **C** | [[126,42,8]] CSS qLDPC code — quantum coding |
| #389 | `study/qldpc-35-exact-css-improvements` | Add 35 exact-certified CSS qLDPC capacity improvements with Lean and C++ verification | 109 | **C** | 35 CSS qLDPC capacity improvements — quantum coding |
| #391 | `study/constant-weight-code-records-w7` | Add seven certified constant-weight code lower bounds A(37..43, 8, 7) with zero-axiom Lean proofs | 33 | **C** | Constant-weight code lower bounds — coding theory |
| #392 | `study/disjoint-golomb-rulers-h9-13` | Add disjoint Golomb ruler record H(9, 13) <= 134 and exact H(2, 24) = 427 with Lean proofs | 11 | **C** | Disjoint Golomb rulers — combinatorial design |
| #395 | `study/constant-weight-code-upper-lower-bounds` | Add 23 certified upper and lower bounds for constant-weight binary codes with Lean proofs | 32 | **C** | Constant-weight code bounds — coding theory |
| #397 | `study/coding-tables-exact-lower-bounds` | Add certified constant-weight distance-10 lower bounds A(57,10,8) >= 2916 and A(60,10,8) >= 3149 with Lean proofs | 21 | **C** | Constant-weight distance-10 lower bounds — coding theory |
| #403 | `study/affine-girth-five-graphs` | Add 25 zero-axiom girth-five Turan lower bounds for n=186..210 with Lean proofs | 62 | **C** | Girth-five Turan lower bounds — extremal combinatorics |
| #404 | `study/ramsey-c4-c4-c4-k4-36` | Add R(C4, C4, C4, K4) >= 36 lower bound with Lean 4.37.1 proof | 14 | **C** | R(C4,C4,C4,K4) >= 36 — Ramsey theory |
| #412 | `study/permutation-arrays-affine-shifts` | Add 21 zero-axiom permutation array bounds via affine-plane cyclic shifts (up to +5,111) | 45 | **C** | Permutation array bounds — coding/combinatorics |
| #421 | `feat/qldpc-rectangular-products-and-budnitz-audit` | Add rectangular qLDPC product codes and Budnitz archive audit study | 100 | **C** | Rectangular qLDPC product codes — quantum coding |
| #422 | `feat/fmm-oblique-and-lifting-obstructions` | Add studies/fmm-oblique-and-lifting-obstructions: exact FMM circuits, oblique identities and mod-4 lifting obstructions | 167 | **B** | FMM oblique identities + lifting obstructions — exact tensor-rank obstruction tooling (Strassen/GIT-adjacent) |
| #423 | `feat/erdos-referee-and-w8-cofactor-escape` | Add Erdos referee audit and W8 cofactor escape study | 19 | **C** | Erdos referee + W8 cofactor escape — extremal combinatorics audit |
| #424 | `feat/ramsey-and-mod4-lifting-bounds` | Add Ramsey witness and mod-4 lifting bounds study | 55 | **C** | Ramsey witness + mod-4 lifting bounds — extremal combinatorics |
| #425 | `feat/pair-deleted-4x10-noncofactor-obstruction` | Add pair-deleted 4x10 non-cofactor obstruction study (P=61 d<=19 Lean-certified) | 30 | **C** | Pair-deleted 4x10 non-cofactor obstruction — combinatorics |
| #426 | `study/unrestricted-mod4-tensor-lifting` | Add unrestricted mod-4 tensor lifting study with Lean-certified bounds | 54 | **B** | Unrestricted mod-4 tensor lifting — exact tensor obstruction tooling |
| #427 | `study/laver-inverse-limit-second-order-arithmetic` | Add Laver inverse limit study defining second-order arithmetic in Lean | 23 | **C** | Laver-table profinite inverse limit logic; compiled pure-Init but content orthogonal; 'inverse limit' profinite sense |
| #428 | `feat/prime-mod-p2-lifting-and-grassmann-covers` | Add prime mod-p^2 lifting and Grassmann dual-cover study | 36 | **B** | Prime mod-p^2 lifting + Grassmann dual covers — Grassmannian geometry + exact lifting tooling |
| #429 | `feat/factoring-trust-coupled-and-bounded` | Add factoring-trust coupled and bounded extensions study | 21 | **C** | Factoring-trust extensions — crypto/combinatorics |
| #430 | `feat/delta3-mod-p2-lifting-strassen-obstruction` | Add delta3 mod p^2 lifting classification study with Strassen obstruction | 20 | **B** | delta3 mod-p^2 lifting + Strassen obstruction — exact tensor obstruction tooling |
| #431 | `feat/witt-carry-vs-border-rank` | Add witt-carry-vs-border-rank study | 15 | **B** | Witt-carry vs border rank — Witt vectors x tensor rank bridge |
| #432 | `feat/delta2-segre-tangent-cayley-obstruction` | Add delta2 Segre tangent Cayley obstruction study | 34 | **B** | delta2 Segre tangent Cayley obstruction — Segre geometry / tensor obstructions |
| #433 | `studies/laver-tables-left-distributive-tower` | Add Laver tables left distributive tower study | 29 | **B** | Laver tables left-distributive tower — self-distributive algebra |
| #434 | `studies/diophantine-reciprocity-pell-splitting` | Add continued fractions, Pell, quadratic reciprocity and prime splitting study | 30 | **B** | Continued fractions, Pell, quadratic reciprocity, prime splitting — arithmetic geometry adjacent |
| #435 | `studies/witt-carry-dual-quadratic-sieve` | Add dual quadratic Witt carry sieve and exotic kernel study | 22 | **B** | Dual quadratic Witt carry sieve — Witt vector carries |
| #436 | `studies/simplicial-topology-sperner-surfaces` | Add exact Lean 4.37.1 simplicial topology, Sperner, surfaces and planarity study | 47 | **B** | Simplicial topology, Sperner, surfaces Lean — simplicial formal tooling |
| #437 | `studies/finite-groups-sylow-a5-burnside` | Add exact Lean 4.37.1 finite groups, Sylow, A_5 simplicity and Burnside study | 44 | **B** | Finite groups, Sylow, A5 simplicity, Burnside Lean — group theory formalization |
| #438 | `feat/fmm-integrality-rigidity` | Add studies/fmm-integrality-rigidity: exact checks for fast matrix multiplication | 109 | **B** | FMM integrality rigidity — exact tensor-rank checks |
| #441 | `study/qldpc-p127-and-product-scaling` | Study: exact P=127 QLDPC distance bounds and product scaling analysis | 48 | **C** | P=127 qLDPC distance bounds — quantum coding |
| #444 | `feat/init-lean-437-sft-miner` | Add studies/init-lean-437-sft-miner: Init-only Lean 4.37.1 SFT exercise miner | 80 | **C** | Init-only Lean SFT exercise miner — tooling miner, orthogonal content |
| #446 | `study/ore-strong-chromatic-index` | OreStrong: universal extremal blow-ups and covering pullback for Conjecture 1.1 of arXiv:2612.15484 | 17 | **C** | Ore strong chromatic index — graph coloring |
| #447 | `study/init-lean-437-sft-v2` | Add init-lean-437-sft-v2 miner, tests, and verification receipts | 27 | **C** | Init-lean SFT miner v2 — tooling miner |
| #452 | `feat/shtuka-g2-tariff-abc-pure-init` | ShtukaG2: 645 theorems in pure Init Lean across five modules | 12 | **A** | ShtukaG2: 645 pure-Init theorems, five modules — shtuka + G2 + abc bedrock, core Tier A |
| #453 | `feat/shtuka-ext-visibility-pure-init` | Add ShtukaExtVisibility: 131 pure-Init theorems on trace blindness and building apices | 13 | **A** | ShtukaExtVisibility: trace blindness + building apices — shtuka Ext visibility, core Tier A |
| #454 | `feat/clifford-t-original-width-records` | Original-width Clifford+T T-count records with exact unitary verifiers | 101 | **C** | Clifford+T T-count records — quantum circuits |
| #455 | `studies/qldpc-css-frontier` | Add studies/qldpc-css-frontier with six verified CSS code candidates | 39 | **C** | qLDPC CSS frontier candidates — quantum coding |
| #456 | `feat/rank2-shtuka-integral-hall-ladder` | Add rank-two shtuka integral comparison, reversible Hall inequality and 4D ladder obstruction study | 12 | **A** | Rank-two shtuka integral comparison + reversible Hall inequality — shtuka/Hall-ladder, core Tier A |
| #457 | `feat/exact-fmm-records-q` | Add studies/exact-fmm-records-q: 43 exact matrix multiplication certificates over Q and Z | 58 | **C** | Exact FMM certificates over Q and Z — matrix multiplication records |
| #458 | `feat/lean-bilinear-rank-and-coxeter-cutoff` | Add 651 pure-Init theorems for tensor rank and Coxeter prime cutoffs | 14 | **B** | 651 pure-Init theorems: tensor rank + Coxeter prime cutoffs — Coxeter/representation tooling |
| #459 | `feat/qldpc-high-distance-flagged-frontier` | Add studies/qldpc-high-distance-flagged-frontier with twelve verified high-distance CSS codes | 78 | **C** | High-distance CSS codes — quantum coding |
| #460 | `feat/ordinary-laver-inverse-limit-soa` | Add ordinary Laver inverse limit and second-order arithmetic study | 70 | **B** | Ordinary Laver inverse limit + second-order arithmetic — logic/algebra tooling |
| #461 | `feat/exact-fmm-wave2-202-certs` | Add 202 exact rectangular matrix multiplication certificates over F2, Z, ternary and Q | 285 | **C** | Exact rectangular FMM certificates — matrix multiplication records |
| #462 | `feat/clifford-t-wave2-45-circuits` | Verify original-width Clifford+T schedules for all 45 Feynman QC inputs | 124 | **C** | Clifford+T schedule verification — quantum circuits |
| #463 | `feat/higher-rank-shtuka-integral-functoriality` | Higher-rank shtuka integral functoriality: 140 pure-Init Lean 4.37.1 theorems with exact Sym-vs-divided-power comparison | 11 | **A** | Higher-rank shtuka integral functoriality: 140 pure-Init theorems — shtuka functoriality, core Tier A |
| #465 | `feat/a380592-n11-and-torsquad-certificates` | Add A380592(11) exact extension and quadratic-field torsion certificates | 54 | **B** | Elliptic-curve rank/torsion certificates over quadratic fields with exact reduction-based verifier (formal group injection, independence mod split primes); plus OEIS league-count combinatorics half |
| #467 | `feat/exact-flag-algebra-sos-turan-ramsey` | Add exact-rational flag-algebra SOS certificates, ex(n, K_{2,3}) analytical upper proofs, and Ramsey/Turán witnesses | 222 | **B** | Exact-rational flag-algebra SOS certificates — exact SDP obstruction tooling |
| #469 | `feat/tensor-complexity-lower-bounds-shtuka` | Add exact tensor complexity lower bounds with verified Lean kernel and replayable certificates | 31 | **A** | Tensor complexity lower bounds with shtuka framing — shtuka/tensor bedrock, core Tier A |
| #471 | `feat/degree-diameter-cages-ramanujan-moore` | Add exact degree-diameter, cage and Ramanujan expander records with verified Lean kernel and replayable certificates | 306 | **C** | Degree-diameter, cages, Ramanujan expander records — spectral graph theory ('Ramanujan' = expander notion) |
| #472 | `feat/fault-tolerant-qldpc-circuit-distance` | feat/fault-tolerant-qldpc-circuit-distance: Add exact circuit fault distances, minimum-depth schedules, planar embeddings and a compiled Lean kernel for 15 CSS qLDPC codes vs the Gross control | 159 | **C** | Fault-tolerant qLDPC circuit distance — quantum coding |
| #473 | `feat/explicit-zeta-fejer-riesz-polynomials` | Add exact extremal cosine polynomials with Landau constant enclosure and explicit zero-free bounds | 38 | **C** | Fejer-Riesz cosine-polynomial duality for zeta zero-free regions; 'Landau constant' flagged as NOT the Grothendieck constant |
| #474 | `feat/weighing-184-maxdet-legendre-labs` | Add exact order-184 weighing matrices, maximal determinants, Legendre pairs and LABS study with compiled pure-Init Lean 4.37.1 kernel | 271 | **C** | Order-184 weighing matrices, maxdet, Legendre — design theory |
| #475 | `feat/weighing-matrices-kharaghani-wave2` | Add weighing matrices study: 158 verified certificates and the Kharaghani array amicability correction | 247 | **C** | Weighing matrices Kharaghani wave2 — design theory |
| #476 | `feat/inference-compute-grand-braid` | Add study: inference with certified exits and a compact recurrent core | 12 | **C** | Inference with certified exits — ML/systems |
| #477 | `feat/shtuka-laver-tensor-bedrock` | Add shtuka-laver-tensor-bedrock study: filtration axioms, Laver linearization, tensor rank bounds | 10 | **B** | Abstract Window filtration-axiom layer with rank_rigidity; explicitly does NOT formalize global shtuka existence (raw T^0 scope note) |
| #478 | `feat/cayley-degree-diameter-and-cages-wave2` | Add Cayley degree-diameter interconnects and girth-7 cage records (wave 2) | 173 | **C** | Cayley degree-diameter interconnects — network design |
| #479 | `feat/quantum-tcount-qcla-adder-exact` | Add verified 90-T qcla_adder_10 and 67-T qcla_com_7 Clifford+T circuits | 9 | **C** | Clifford+T qcla adder/composer — quantum circuits |
| #480 | `feat/butson-bh19-15-nonexistence-maxdet` | Butson BH(19,15) nonexistence certificate and improved order-65 maximal determinant bound | 9 | **C** | Butson BH(19,15) nonexistence — design theory |
| #481 | `feat/cyclotomic-autocorrelation-ramanujan-bridge` | Add cyclotomic autocorrelation bridge study | 12 | **C** | Finite Fourier autocorrelation in group algebras; 'Descent' module = group-algebra norms, 'Ramanujan' = graph eigenvalue sense — vocabulary traps |
| #482 | `feat/pqc-zk-circuit-soundness` | Add study: exact Poseidon2 depth schedules and certified lazy ML-KEM inverse NTT reduction | 14 | **C** | Poseidon2 / ML-KEM NTT circuits — cryptography |
| #483 | `feat/information-quotient-barrier-audit` | Add information-quotient barrier audit study with exact verification | 22 | **C** | Information-quotient barrier audit — information theory |
| #484 | `feat/fast-matrix-multiplication-sparsity-circuits` | Fast matrix multiplication sparsity and oblique-record circuits | 343 | **C** | Fast MM sparsity circuits — matrix multiplication |
| #485 | `feat/universal-pure-init-cert-kernel` | Add universal pure-Init certificate kernel study: 64 theorems over bare Init with fresh kernel replay and independent exact replay | 13 | **B** | Universal pure-Init certificate kernel: 64 theorems — formal verification tooling |
| #486 | `feat/sidon-ramsey-sr13-extremal-witnesses` | Add Sidon-Ramsey SR(13) >= 180 study with 13 tighter ex(n, C4) bounds | 12 | **C** | Sidon-Ramsey SR(13) — extremal combinatorics |
| #487 | `feat/bilayer-qldpc-circuit-codesign` | Bilayer qLDPC Circuit Co-Design: Exact Witnesses and Lean 4.37.1 Formalization | 117 | **C** | Bilayer qLDPC circuit co-design — quantum coding |
| #489 | `feat/quantum-holonomy-circuit-qldpc` | Add quantum holonomy circuit-distance certificates for bilayer qLDPC codes | 45 | **C** | Quantum holonomy circuit-distance — quantum coding |
| #490 | `feat/fmm-wave2-circuit-reductions` | Add exact matrix multiplication witnesses: 300 additions for 2x6x8, 616 nonzeros for 4x4x4 at rank 48 | 7 | **C** | FMM wave2 circuit reductions — matrix multiplication |
| #491 | `feat/butson-bh12-abelian-cores` | Bordered abelian-core search for BH(n, 12): exhaustive group cores, exact verifier, Init-only Lean certificates | 7 | **C** | Butson BH(n,12) abelian cores — design theory |
| #492 | `feat/corecert-kernel-v2-tier1` | Add CoreCertKernelV2 Tier-1: 345 pure-Init Lean 4.37.1 theorems (K9, K11a, GapRows) | 8 | **B** | CoreCertKernelV2: 345 pure-Init theorems — formal verification tooling |
| #493 | `feat/laver-a3-tensor-rank-bounds` | Study: Laver A_3 tensor rank is 13 over every field | 8 | **B** | Exact CP-rank-13 certificate for Laver A_3 multiplication tensor over every field — exact-operator tooling only |
| #494 | `feat/witt-golay-rank23-duality-cert` | Add Witt-Golay rank-23 duality certificate study with unconditional F4 [98,16] bound | 12 | **C** | Witt-Golay rank-23 duality, 'F4' = finite field GF(4) not the Lie group — coding theory vocabulary trap |
| #495 | `feat/binary-matroidal-kst-k35` | Add binary matroidal KST certificate study for Vec_2[K_{3,5}] over F_2 | 9 | **C** | Binary matroidal KST certificate — matroid/extremal combinatorics |
| #496 | `feat/open-quantum-problem-6-nonmonomial-neb` | OpenQuantumProblem6: non-monomial nice error basis in dimension 30, pure-Init Lean 4.37.1 with exact Python verifier | 25 | **C** | Nice error basis dimension 30 — quantum information |
| #497 | `feat/binary-deletion-covering-m8` | Exact binary single-deletion covering periods: M(2..7) and M(8) bracket | 9 | **C** | Binary single-deletion covering periods — coding theory |
| #498 | `feat/clifford-t-fixed-width-arithmetic-frontier` | Add fixed-width Clifford+T arithmetic frontier study (19 benchmarks, exact verification) | 141 | **C** | Clifford+T fixed-width frontier — quantum circuits |
| #499 | `feat/clifford-t-fixed-width-arithmetic-lean` | Add exact Clifford+T arithmetic proofs in Lean | 49 | **C** | Clifford+T arithmetic Lean proofs — quantum circuits |
| #500 | `feat/nonconvex-gd-hiding-platform-sharp-walls` | Add nonconvex GD hiding-platform sharp walls study | 11 | **C** | Nonconvex GD hiding-platform walls — ML theory |
| #501 | `feat/shtuka-jugendtraum-bedrock-comparison` | Add shtuka_jugendtraum_bedrock study: exact bedrock comparison | 11 | **A** | Direct comparison of two definitions of shtukas over Spec(Z) (Scholze Jugendtraum vs gln ShtukaCondition): Rees lattices over K[[t]], affine-Grassmannian relative positions, dominance leg fusion, balance_blind_to_twist obstruction |
| #502 | `feat/grothendieck-kg-4-to-8-exact-bounds` | Exact rational lower bounds for K_G(4) through K_G(8) | 12 | **C** | VOCABULARY TRAP: Grothendieck constant K_G (matrix norm), NOT Grothendieck schemes — exact-rational SDP bounds only |
| #503 | `feat/nonabelian-2bga-css-192-12-14` | Add study: exact verification of a [[192,12,14]] non-Abelian 2BGA CSS code | 75 | **C** | [[192,12,14]] non-Abelian 2BGA CSS code — quantum coding |
| #504 | `feat/grothendieck-real-9-10-complex-radial` | Exact lower bounds for real Grothendieck orders 9 and 10 and complex orders 2 to 6 | 21 | **C** | VOCABULARY TRAP: real/complex Grothendieck orders K_G — matrix norm, NOT schemes |
| #505 | `feat/saw-kagome-conflicting-detours` | Kagome connective constant: certified upper bound 2.56541168 via conflicting detours | 13 | **C** | Kagome connective constant — self-avoiding walks |
| #506 | `feat/grothendieck-kg3-werner-threshold` | grothendieck-kg3-werner-threshold: certified v_c >= 13839711/20000000 and K_G(3) < 1.4451166451 | 11 | **C** | VOCABULARY TRAP: K_G(3) < 1.4451166451, Werner threshold — Grothendieck constant, NOT schemes |
| #507 | `feat/tournament-flag-algebra-certificates` | Exact-rational tournament flag-algebra certificates: I(G3) = 7/64 and eleven companion bounds | 27 | **C** | Tournament flag-algebra certificates — extremal combinatorics |
| #508 | `feat/quantum-error-detection-bounds` | Quantum error-detection bounds: exact-rational certificates (3 N2 / 11 N0) | 34 | **C** | Quantum error-detection bounds — quantum information |
| #509 | `feat/qec-higher-distance-exact-sdp` | Add studies/qec-higher-distance-exact-sdp: 23 exact nonexistence certificates for higher-distance binary and qutrit QEC | 62 | **B** | 23 exact SDP nonexistence certificates (QEC) — exact SDP obstruction tooling |
| #510 | `feat/hypergraph-turan-ramsey-flags` | Add hypergraph Turan and K4 Ramsey flag algebra certificate suite | 32 | **C** | Hypergraph Turan + K4 Ramsey flags — extremal combinatorics |
| #511 | `feat/hagihara-example-3-7-sign-changes` | Add Hagihara Example 3.7 sign-change proof study with exact verifiers | 20 | **C** | Hagihara Example 3.7 sign changes — combinatorial geometry |
| #512 | `feat/hagihara-conjecture-3-3-case-ii2` | Add Hagihara Conjecture 3.3 case (II-2) necessity proof study with exact verifiers | 12 | **C** | Hagihara Conj 3.3 case (II-2) — combinatorial geometry |
| #513 | `feat/qec-terwilliger-grassl` | Add studies/qec-terwilliger-grassl: 350 exact-rational QEC Terwilliger and Grassl certificates | 361 | **B** | 350 exact-rational Terwilliger + Grassl certificates — Terwilliger algebra tooling |
| #514 | `feat/hr3519-all-ranks-gap3` | Add HR3519 study: all-ranks gap-three bound for the (k+2)-nd degree of an intersecting family | 11 | **C** | HR3519 all-ranks gap-three bound — extremal set theory |
| #515 | `feat/hagihara-conjecture-3-3-complete` | Add Hagihara Conjecture 3.3 complete all-cases necessity proof study | 11 | **C** | Hagihara Conj 3.3 complete — combinatorial geometry |
| #516 | `feat/kp599-wall-local-criteria` | KP599 wall-local criteria: proved Theorems A and B with exact-rational verification | 10 | **C** | KP599 = Kneser–Poulsen wall-local criteria — discrete geometry |
| #517 | `feat/fang-huang-3644-vt-graph-intersecting` | Fang-Huang Question 7.1 disproof and extensions: exact-arithmetic verification package | 13 | **C** | Fang-Huang 3644 disproof — combinatorics |
| #518 | `feat/jung-lew-3657-multipartite-rigidity` | Study: Jung-Lew 3657 multipartite rigidity classification for 2<=d<=8, with d=9 and d=13 findings | 8 | **C** | Jung-Lew 3657 multipartite rigidity — rigidity theory |
| #519 | `feat/glennie-g8-j3o-global` | Global supremum 4/27 of the Glennie G8 invariant on spin-1 triples in J3(O) | 9 | **B** | Exact global sup |Q|=4/27 of Glennie G8 on spin-1 triples of Albert algebra J3(O); feeds #531 Thm 5 motive-endomorphism obstruction witnesses |
| #520 | `feat/multipartite-d-rigidity-2-16` | Study: generic d-rigidity of complete multipartite graphs, exact classification for 2 <= d <= 16 | 12 | **C** | Multipartite d-rigidity classification — rigidity theory |
| #521 | `study/j3o-g9-octonionic-mubs` | Thirteen mutually unbiased frames, Glennie G9 and coordinate-free Q8 on J3(O) | 11 | **B** | Coordinate-free Q8 (unique F4-invariant of multidegree (3,3,3)) on J3(O) + 13 unbiased frames; feeds #531 Thm 5(b) Q8=-4-vs-0 witness pair |
| #524 | `study/equiangular-lines-1-7-nonattainment` | Add study: equiangular lines with common angle 1/7 and infinite non-attainment | 7 | **B** | Equiangular lines angle 1/7: N(14)=18 exact, 15 lowered bounds, infinite non-attainment family; feeds #531 Hodge-index line via SDP optimum identification |
| #525 | `study/lonely-runner-spectrum-n5` | Add studies/lonely-runner-spectrum-n5: Lonely Runner codimension-three classification below 1/4 | 12 | **C** | Lonely runner codimension-3 — combinatorics |
| #526 | `feat/slow-factorial-graph-powers` | Add study: slow factorial graph powers and neighbourhood complexity | 9 | **C** | Slow factorial graph powers — graph theory |
| #527 | `study/equiangular-3pt-sdp-separation-d30` | Add study: equiangular 3-point SDP separation at cosine 1/7, N_{1/7}(30) <= 74 | 7 | **B** | Exact 3-point SDP optimum 48d/(49-d) at a=7 and N_{1/7}(30)<=74 (baseline 75 excluded); #531 Thm 6 identifies this optimum with Hodge index on NS(E^d); directly attacks LPI-443 OPEN item 1 |
| #528 | `study/j3o-g9-supremum` | Add study: exact supremum of \|\|G_9\|\|^2 on spin-1 triples of J3(O) | 7 | **B** | Exact sup ||G9||^2 = (50053+95489*sqrt(2329))/6718464 on spin-1 triples of J3(O), attained, two F4-orbits; context for #531 Thm 5 |
| #529 | `study/cayley-432-congestion-certs` | Add studies/cayley-432-congestion-certs: exact Cayley-432 congestion certificates vs Kautz-432 | 11 | **C** | Cayley-432 congestion certificates — network design |
| #530 | `study/j3o-f4-reduction-g8-vector` | Add F4 reduction study: 81 to 29 dimensions on J3(O) triples and sharp vector Glennie bound 8/81 | 7 | **B** | F4-orbit reduction 81->29 dims on J3(O) triples; sharp universal Glennie bounds ||G8||^2<=det(G2)(det G3)^2/2592; #531 imports as normalized Hodge-Riemann form |
| #531 | `study/hodge-motives-corpus-bridge` | Add hodge-motives-corpus-bridge study | 8 | **A** | hodge-motives-corpus-bridge study — explicit Hodge/motives corpus bridge, core Tier A |
---

## Section 3 — Deep T^0 Structural Dossiers on Paradigm-Shift Convergences

Each dossier: exact bare operators (Law-5 stripped, zero vocabulary smuggling), verbatim key signatures from raw T^0 (file:line at PR head sha), and the LPI-443 linkage. "OPEN-item hit" refers to the 7 honest OPEN problems in `HG_FRONTIER_SYNTHESIS.md` §3.

### D1. #531 `hodge-motives-corpus-bridge` — motives, Jordan algebras of endomorphisms, K₀(Var), nef-cone CY3 obstruction (Tier A)

- **Bare object:** smooth projective threefolds X with N¹(X)_ℝ ≅ J₃(K) carrying the Albert cubic form; mixed Hodge structures on ℝ⊕J⊕J*⊕ℝ; Chow motives of E₆/P₁ and F₄/P₄; objects of ℚ-linear rigid symmetric monoidal categories (pure motives under any adequate equivalence).
- **Bare operators (verbatim):** inverse-Lefschetz-corrected cup product reconstructing the Jordan product — MANUSCRIPT.md:69 "is the Jordan product with unit E (the isotope of J)"; relative-position multiset `pos(P,Q)` = second differences of filtration dimensions.
- **Verified invariants/obstructions (verbatim):**
  - Thm 5(a), MANUSCRIPT.md:140: "the ψ-self-adjoint elements of End(M) form a **special Jordan algebra** under ½(fg+gf), and **G₈ = G₉ = 0** on them" — no Albert algebra embeds in motive endomorphisms.
  - Thm 4, MANUSCRIPT.md:99: "There is **no smooth complex projective threefold X with K_X ≡ 0**, with the cubic form of J₃(𝕆), and with **nef cone equal to Ω̄**" (K3-fibre c₂=24 bound vs m² growth of rank-one nef classes).
  - Prop 9(c), MANUSCRIPT.md:296: "In K₀(Var), **[E₆/P₁]−[F₄/P₄] = 𝕃⁸(1+𝕃⁴+𝕃⁸)** for the split forms. Over 𝔽₂ … 69888 = 2⁸·273 of trace 1."
  - Thm 7(d): `ShtukaCondition` certified **NOT** to match Griffiths transversality for continuous period maps (obstruction, not bridge); REJECTED_VOCAB_SMUGGLING for graph "Hodge decompositions" and p-adic "valuations".
- **LPI-443 linkage:** directly attacks **OPEN item 3** (smaller-nef-cone Albert CY3; its own strike #1 kill gate: "if g is primitive, nef, g^# = 0 and c₂·g > 0, then c₂·g = 24/r") and feeds V2 (Albert/CY3/F₄) via the imported Glennie inequalities of #530. **New paradigm axis unlocked:** motives + K₀(Var) + Jordan algebra of endomorphisms — not touched in Rounds 1–3.

### D2. #501 `shtuka-jugendtraum-bedrock-comparison` — two definitions of shtukas over Spec(ℤ) (Tier A)

- **Bare object:** jet filtrations indexed by a real scale (gln `ShtukaCondition`) vs Scholze's Jugendtraum definition; Rees lattices `reesLattice A` over K[[t]].
- **Bare operators (verbatim):** README.md:19 "`pos(A,B)` equals the **elementary-divisor exponents of the two Rees lattices** over `K[[t]]`"; README.md:21 "leg types are exactly the **relative positions of two lattices in the affine Grassmannian of GL_n over K((t))**"; leg fusion `pos(A,C) ⪯ pos(A,B)+pos(B,C)` in dominance order.
- **Verified obstruction (verbatim):** `balance_blind_to_twist` (ShtukaJugendtraumBedrock.lean:109) — **no degree-type invariant distinguishes identity-closing from Frobenius-twist-closing chains**; unique lattice pin iff disc(R) = ±1; Eichler order of level N sits in exactly 2 maximal orders at mutual index N. 156/156 checks, 34 pure-Init theorems.
- **LPI-443 linkage:** **new paradigm axis** — absolute shtuka legs over Spec(ℤ), the exact object the LPI-443 frontier program references (absolute shtuka Axiom 5) but has not formalized. Breaks no OPEN item directly; opens the mixed-characteristic leg-fusion test (Section 4, Strike 4).

### D3. #294 `hasse-weil-fe-and-modularity-refutation` — formalized Hasse–Weil functional equation (Tier A)

- **Bare object:** Hasse–Weil L-function L(E,s) of elliptic curves E/ℚ; completed Λ(N,L,s) = lim (N^{s/2}/(2π)^s·Γ(s)·L(s)).
- **Bare operators (verbatim):** `functionalEquation` (HasseWeilFE.lean:206-210): ∃N, w∈{±1}, L entire with Λ(2−s) = w·Λ(s); `Realized.support` (L223-225): level supported **exactly at bad primes** (good reduction ⟺ q∤N); `global_parity_conjecture` (HasseWeilGlobalParity.lean:62-66): (−1)^rank = sign E (conditional weak-BSD endpoint). Built from 1,405 of bsd-further's 14,016 modules.
- **Honesty flag:** `ModularityObstruction.refute` refutes only the formal-conjectures `modularityConjecture E` formulation (qExpansion-based), not modularity itself; exact conductor exponents left open.
- **LPI-443 linkage:** motivic L-function paradigm fuel (V3 cluster: HR/standard conjectures live on these L-functions). Complements definition's ROOT_ISOLATION trace (`riemannHypothesis`/`extendedRiemannHypothesis` → Castelnuovo–Severi call sites).

### D4. #463 + #456 — exact integral Sym^m-vs-Γ^m (divided power) comparisons (Tier A)

- **Bare operators (verbatim):** #463 REPORT.md:31 "DN=ND=fI, **DP=PD=LI**, N=(f/L)P" with pseudo-inverse `P = diag(L/binom(m,j))`, L = lcm(1,…,m+1)/(m+1); loss tightened from v_ℓ(m!) to **v_ℓ(lcm(1..m+1)/(m+1))** — "already at m=3, ℓ=2 the first map is invertible and the second vanishes modulo 2". #456 SHTUKA.md:22: ambient modules R⊕sl₂ and R⊕(Sym²⊗det⁻¹), sl₂ ≅ Γ²⊗det⁻¹; ambient indices **2 vs 8** over ℤ.
- **LPI-443 linkage:** core **integral p-adic Hodge content** (crystalline/Hodge–Tate symmetric vs divided powers) — a paradigm axis (crystalline/de Rham/ℓ-adic comparison) not touched in Rounds 1–3. Transfer test on record: apply to a shtuka's crystalline module over ℤ_ℓ and check digit loss against actual Hodge–Tate weights.

### D5. #469 `tensor-complexity-lower-bounds-shtuka` — excavation of the gln `Motives/AbelianVarieties/Shtukas` challenge source (Tier A)

- **Bare operators (verbatim):** SHTUKA.md:16 height test `height(Y'_i) = ∫ht(Y'_i(t))dt ≤ s_i√U_i/m_i`; ultralimit flag pairings ⟨,⟩_φ; Harder–Narasimhan spread on marks ρ(Frob_v)⊗m; charge accounting **D ≤ Δ + r b ≤ H + r b** (boxed, SHTUKA.md:110); rank theorem R_{b=1}(T^⊗k) = (q+1)d^k − h^k.
- **Honesty:** the study's own theorems are finite models; it excavates the genuine upstream source line-by-line (C 27747–59 etc.).
- **LPI-443 linkage:** the only PR that reads the actual shtuka-challenge source; feeds the shtuka paradigm axis (D2) and the HR-positivity bridge (V1.T3 one-directional spectral-purity).

### D6. #452 + #453 — ShtukaG2 chain classification, trace blindness, building apices, product formula (Tier A)

- **Bare operators (verbatim):** #452 `shtukaCondition_iff_chain` — complete classification (constant on bands, prescribed jumps, chain form); `extension_trace_blind` — block-parabolic extensions with matching A,D blocks indistinguishable by the trace functional; split-G2 rank-2 torus shtukas over ℤ² (240 metric-identical 3-forms, exact minimum 15 cubic queries). #453: building apices — exactly **l^r** apices at positive torus depth; **product formula** ∏ local apex masses · |x| = 1, Artin–Whaples lift; Kempf–Ness inversion; one-bit classification of upper-triangular extension algebras.
- **LPI-443 linkage:** Ext-visibility/trace-blindness is the exact shadow-principle substrate of **B1** (LPI-443's three-clause shadow principle — "trace blindness" is a clause-3 local-refinement shadow in shtuka clothing); building apices connect to Bruhat–Tits/affine-Grassmannian geometry of D2.

### D7. `definition` core bedrock — the universal-property substrate (main tree, Tier A-module)

- **Bare operators (verbatim from raw clone):** `BarePremodule` modular rank-nullity `val(mapSup)+val(infComap) = val A + val B` (Premodule.lean L51); `BareCatZeroCone` with provably non-cancellative `∔` (Witnesses.lean Tripod L386/L398); `truncatedIndex` saturation calculus (PlaceLattices.lean L302–L970); kernel-index height law `η(ker p)+index(p,A) ≤ η(A)+size(p)` (AdelicSlope.lean L36); master slope inequality as weighted per-place sum (`presentation_gap` L331); envelope submodularity (`lipschitz_submodularity_formula` L580); ResidualEqualizer pruned-axiom derivation (`mul_mem_derived_abs` L56).
- **LPI-443 linkage:** this is the **categorical/universal-property bedrock** the brief asked to mine — the exact substrate in which #531's "ℚ-linear rigid symmetric monoidal category of motives" could be hosted. **New paradigm axis:** definition ↔ motives bridge (Section 4, Strike 5). Also hosts genuine **Adams operations** (`AdamsSurvival.lean`: `psi1`, `adams2`, Dickson) — λ-ring/Adams-operation paradigm axis not touched in Rounds 1–3.

### D8. #527 + #524 — equiangular 3-point SDP at cosine 1/7, identified with Hodge index (Tier B, direct OPEN-item-1 attack)

- **Bare operators (verbatim):** #527 README.md:7 "the pair linear program, the spherical three-point SDP, and its one-anchor switching reduction share the **exact optimum (a²−1)d/(a²−d)** … even with every harmonic degree imposed. At a=7 this is 48d/(49−d)"; REPORT.md:236 "**Theorem 3. N_{1/7}(30) ≤ 74**" (public baseline 75 excluded). #524: N(14)=18 exact; infinite non-attainment family (a≡7 mod 18).
- **LPI-443 linkage:** #531 Thm 6 identifies this SDP optimum with the **Hodge index inequality on NS(E^d)** (kernel = positive multiple of Gegenbauer P₂^d); #531 strike #2: "at (a,d,n)=(7,30,75), find an exact feasible averaged four-point distribution — **the first Hodge–Riemann relation not covered by the three-point programme is the degree-2 (four-point) one**". This is precisely **OPEN item 1** (Case I/II 4-pt SDP verdict at (7,30,75)) and the killing mechanism behind V3.T1/T2's 74<75. **Directly breaks open OPEN item 1.**

### D9. #519 + #521 + #528 + #530 — exact Glennie/Q₈ invariant theory on the Albert algebra J₃(𝕆) (Tier B, feeds D1)

- **Bare operators (verbatim):** #519 MANUSCRIPT.md:35 "|Q(A,B,C)| ≤ **4/27** … equality occurs" (Q = ⅓⟨G₈,C⟩), maximisers = exactly two F₄-orbits, trivial stabilisers; #521: coordinate-free **Q₈ = unique F₄-invariant of multidegree (3,3,3) vanishing on quaternionic triples**, |Q₈| ≤ 4/27, 13 pairwise unbiased frames (26/2 bound); #528: sup ‖G₉‖² = **(50053+95489√2329)/6718464**, attained, two F₄-orbits; #530: F₄-orbit reduction 81→**29** dims, sharp bounds ‖G₈‖² ≤ det Γ₂(det Γ₃)²/2592 and Q₈² ≤ (det Γ₃)³/23328.
- **LPI-443 linkage:** #531 Thm 5(b) exhibits two exact triples sharing all 20 intersection numbers of 1,A,B,C but with **Q₈ = −4 vs 0** — the exact witness pair for **OPEN item 2** (Strike-3: is Q₈² dataset-determined?); #531 strike #3 poses the inverse-Lefschetz determination test. Feeds V1.T5/T6 (special-vs-exceptional obstruction) and OPEN items 2/5 (Stab Lie types, 27-dim Sp witness).

### D10. #210 + #268 — Belyi–Syzygy Riemann–Hurwitz defect law in pure rational arithmetic (Tier B)

- **Bare operators (verbatim):** #210 BelyiSyzygyMaster.lean:105-110 `belyi_syzygy_master_criterion`: Q_syz > 1 ⟺ s > 2 + R_out; riemann_hurwitz_genus_balance (L75-81); sharp reciprocal gaps **41/42** at (2,3,7) and 11/12 at (3,3,4); #268: exact abc slope **11799/1600 = 7.374375 < 7.5** with six-block margin 443/400000·B.
- **Honesty flag (raw T^0):** `orbifoldWeight` is rational bookkeeping D+2+R_out−s over `Rat` — **no scheme, stack, or orbifold structure is formalized**; Belyi–Syzygy rows are assumed-equation bookkeeping with "no proved link to any named identity".
- **LPI-443 linkage:** Belyi/dessins paradigm axis (anabelian-adjacent) — the rational RH-defect bookkeeping is a candidate substrate, but the scheme-theoretic RH instantiation test is on record and unperformed.

### D11. #97 `statements_only` — 41 unproved Mathlib scheme-language statements (Tier B)

- **Bare content (verbatim):** EffectiveFaltings.lean:16-21 `structure AbelianVariety (K) extends Grp (Over (Spec (.of K))) where proper : IsProper X.hom; integral : GeometricallyIntegral X.hom`; `value (P : Spec R ⟶ Y) (U : Y.Opens) (s : Γ(Y,U))` section-evaluation operator; `Charts` cocycle structures; Szpiro/Vojta/Bombieri–Lang/Zilber–Pink/ERH/Artin/Dedekind statements — **every one `:= sorry`**, byte-identical to alpo.ge release (SHA-256 pinned).
- **LPI-443 linkage:** a **ready-made formal target inventory** in genuine Grothendieck-scheme language (Scheme/Spec/Opens/Γ/IsProper cocycles) for the Grothendieck program — zero proofs, but the statement shapes are exactly the frontier's formalization targets.

### D12. `definition` explorations — rigidity/duality obstruction suite (main + PR #18)

- **Bare operators (verbatim):** `PlueckerTransposeRigidity`: `plucker_m2_crossing_identity`, `crossing_tensor_phase_transition_n1_and_n2`, `walsh_hadamard_four_point_curvature`; `Op2Duality`: forced-mode quotient duality (sequence strip = charpoly factor division = generating-function pole cancellation, `op2_genfunc_mul_cancels_pole_and_recovers_residue` L73); PR #18 `CyclotomicGluing`: central-involution fiber-product gluing `Z[C₂] = Z ×_{F₂} Z` and Rim–Milnor cyclotomic gluing Smith normal forms on Z[C_{p^a}] (C₄ top factor 4 OFF vs C₈ top factor 8 ON).
- **LPI-443 linkage:** the three-clause shadow principle (B1) has exact local-refinement instances here (finer local invariant vs coarser local data); cyclotomic gluing is **new paradigm axis** (gluing/fiber products in group-ring land).

### D13. #203 + #212 + `definition` CatZero — cone realization convergence (Tier B)

- **Bare operators (verbatim):** #203 README.md:18 exact sharp minima n_min(1..7) = 11,14,16,19,20,22,24; `Book Q κ` complete `CatZeroCone` with dual-cone support minimax law; #212: n_min(r) = **2r+3** for r ≥ 1369 matching the universal lower barrier n_min(r) > 2r+2 from #203 "on the nose"; `definition` `BareCatZeroCone` (CatZero.lean L17) is the axiomatic home of the same cone calculus.
- **LPI-443 linkage:** cone/signature realization tooling that feeds the PolPos characterization (V1.T1: ±S polarizes iff Q_S definite) — the CAT(0) cone bedrock is shared infrastructure between `definition` and math0's Hilbert-Book cluster.

### D14. #370 + #294 — elliptic-curve L-function/BSD cluster (Tier B + A)

- **Bare operators (verbatim):** #370 FINDINGS.md: "ICARM 5641 has k = 10214076922742683600412098584941792089884 and 18 exact points"; rank ≥ 36 over ℚ(√−3); OBSTRUCTION: the termwise absolute Mellin bound's first summand exceeds 23× the odd-square threshold — **the Mellin method cannot certify the odd-square BSD test at rank 18**; SquareGate.lean oddSquareGate. #294 supplies the formalized FE/parity side.
- **LPI-443 linkage:** BSD is the elliptic-curve case of the Grothendieck–Serre–Tate/Beilinson conjecture; the certified obstruction is exact-operator fuel for motivic L-value questions.

### D15. #509 + #467 + #513 — exact SDP / Terwilliger obstruction certificates (Tier B)

- **Bare content:** #509: 23 exact SDP nonexistence certificates (higher-distance QEC); #467: exact-rational flag-algebra SOS certificates; #513: 350 exact-rational Terwilliger + Grassl certificates (Terwilliger algebra = representation-theoretic).
- **LPI-443 linkage:** the exact-rational SDP obstruction methodology is the direct tooling for **OPEN item 1** (4-pt SDP verdict at (7,30,75)) — the same certificate style that produced N_{1/7}(30) ≤ 74 in #527.

### D16. `definition` merged-PR math cluster — discrete Hodge / homological algebra / Witt (Tier B-modules)

- **Bare content (verified from raw clone):** `discrete-hodge-spectral-expanders/Hodge.lean` (`Cochain`, `grad`, `curl`, `L0/L1/L2` Laplacians, Alon–Boppana); `coding-homology-bounds/Chain.lean` (`IsComplex`, `Cycle`, `Boundary`, `Homology`); `witt-pole-spectrum/Witt3Power.lean` (Witt 3-power filtration `filt`/`grad`, `IsSuperadditive`); merged PRs #62/#63/#49/#16.
- **LPI-443 linkage:** **new paradigm axes not touched in Rounds 1–3**: simplicial Hodge theory (discrete Hodge Laplacians), homological algebra of CSS codes (chain complexes as the categorical substrate), Witt-vector pole superadditivity — all with verified Lean declarations, all pure-Init.

### D17. Vocabulary traps — Law-5 audit results (all confirmed from raw T^0)

| PR(s) | Trap | Raw-T^0 verdict |
|---|---|---|
| #502, #504, #506 | "Grothendieck constant K_G" | Banach-space matrix-norm constant (1953 *résumé geometricum*), **not** Grothendieck schemes — Tier C confirmed |
| #136, #192 | "site" | websites (math0.fdn0.org; #192 has an empty diff vs main — no-op PR) |
| #241, #308, #481 | "descent" | combinatorial vertex-deletion / group-algebra norms, not Grothendieck descent |
| #473 | "Landau constant" | zeta zero-free W-constant, **not** K_G |
| #272 | "Minkowski" | geometry of numbers / Davenport constants |
| #117 | "Kummer selection rule" | irregular primes/Bernoulli numerators, not Kummer scheme theory |
| #360, #427, #460 | "inverse limit" | profinite limit of finite Laver tables (ℤ₂ with one operation) |
| #494 | "F4" | finite field GF(4) in a coding bound, not the Lie group |
| #471, #481 | "Ramanujan" | expander eigenvalue sense |
| #335 | "pushforward" | probability pushforward of measures (blog) |

---

## Section 4 — Top 5 Highest-EV Next Frontier Strikes

Ranked by structural EV; each has an exact kill gate and feeds directly into OPUS-72 / Round 4 of `hodge-grothendieck-frontier`.

1. **Smaller-nef-cone Albert CY3 candidate via #531's Thm 4 boundary (attacks LPI-443 OPEN item 3).** #531 proved no K_X≡0 threefold carries J₃(𝕆) with the *full* nef cone Ω̄ (K3-fibre c₂=24 bound vs m² growth). Kill gate (verbatim from #531): on the full lattice N¹(X)_ℤ of a simply connected X with Albert cubic form — "if g is primitive, nef, g^# = 0 and c₂·g > 0, then c₂·g = 24/r for an integer r ≥ 1"; first candidate construction = (Λ, D³=6k·det, c₂=12g≠0, polyhedral K ⊊ Ω̄) passing RR + Miyaoka + Hodge index + Wilson tests, now **against** the new c₂=24 obstruction. Highest-EV because it simultaneously attacks OPEN item 3 and stress-tests #531's new theorem.

2. **Degree-2 (four-point) Hodge–Riemann feasibility at (7,30,75) via #527+#531 Thm 6 (attacks OPEN item 1, Case I/II).** #527's exact 3-point SDP optimum 48d/(49−d) is identified by #531 Thm 6 with the Hodge index inequality on NS(E^d); #531 strike #2 states exactly where to look: "the first Hodge–Riemann relation not covered by the three-point programme is the degree-2 (four-point) one". Kill gate: exact-ℚ feasible averaged four-point distribution at (a,d,n)=(7,30,75), or a dual certificate — decides whether degree-2 HR detects the integral wall that degree-1 misses (the 74<75 mechanism).

3. **Strike-3 Q₈² determination via #531 strike #3 + #519/#521 witness pairs (attacks OPEN item 2).** #531 Thm 5(b) gives exact triples sharing all 20 intersection numbers of 1,A,B,C with Q₈ = −4 vs 0; #531 strike #3: "do the triple numbers of 1,A,B,C together with inverse-Lefschetz triples A⋆B, B⋆C, C⋆A (X⋆Y = L₁⁻¹(X·Y)) determine Q₈²?" Kill gate: an asymmetric colliding pair with distinct Q₈² (even-part direction per the dataset-EVEN/Q₈-ODD structure theorem), or a determination proof on the collision span. Uses the exact invariants of #519/#521/#528/#530 as the measuring instruments.

4. **Shtuka legs over Spec(ℤ) in mixed characteristic (new paradigm axis — absolute shtukas/legs).** #501 proves leg types = affine-Grassmannian relative positions of Rees lattices over K[[t]] and the dominance leg-fusion inequality, but only for char-0 jet filtrations; `balance_blind_to_twist` proves no degree-type invariant sees Frobenius twists. Kill gate: test the dominance leg-fusion T4 and the twist-blindness obstruction for **actual shtuka modification legs over Spec(ℤ)** in mixed characteristic — the first formalization of absolute shtuka legs in this corpus, directly serving the LPI-443 absolute-shtuka Axiom 5 / V1.T3 spectral-purity bridge.

5. **Host #531's motive category in `definition`'s universal-property bedrock (definition ↔ motives bridge — new paradigm axis).** `definition`'s `BarePremodule` provides an element-free modular lattice with exact rank-nullity and universal properties of mapSup/infComap, `BarePlaceModule`/`truncatedIndex` the local saturation calculus, and `BareAdelicHeight` the kernel-index height law — the exact substrate in which a ℚ-linear rigid monoidal category of Chow motives (per #531 Thm 5(a)) could be modeled, with its ψ-self-adjoint Jordan algebra. Kill gate: instantiate the modular rank-nullity + envelope submodularity on an explicit Chow motive (e.g. of an elliptic curve, tying to #294's formalized L-function) and verify the Jordan product of ψ-self-adjoint endomorphisms satisfies the special-Jordan identity ½(fg+gf) with G₈=G₉=0 — the first definition↔motives structural bridge in the corpus.

---

*Excavation complete: 162/162 math0 open PRs + 60/60 definition PRs + 182+60 branches + definition main tree (405 .lean files) + 44 raw-T^0 PR excerpt sets, all zero-drop. Cleanup and SHA256SUMS in `SHA256SUMS.txt`.*
