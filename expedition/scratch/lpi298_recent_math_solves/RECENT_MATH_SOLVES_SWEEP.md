# LPI-298 Recent Math Solves Sweep — Final Report (Pass 3)

**Compiled:** 2026-12-22 UTC, strictly from local harvest files (ZERO web fetches). Sources: `synth_out.txt` (48 strong-match arXiv solves from 994 unique recent papers), `sweep2_out.txt` (GitHub/erdosproblems.ai/erdosproblems.com/Tao/formal-conjectures/Palomar), `PASS1_HARVEST_SUMMARY.txt`, deduped against `cartography/frontier_portals.md` + `raw2/dedup_baseline.json` (299 URLs / 116 arXiv / 127 repos / 399 Erdos numbers already portalled).

## Executive Summary

- **145 genuinely NEW unportalled solves** inventory: **21 P0**, **49 P1**, **75 P2** (tracked/unverified).
- **3 collisions with the 14 active Erdos targets**: #616 (partial Lean results, Javilop) and #642 (claimed DISPROOF by Xiaolin Wang, arXiv:2612.28629 + Lean repo dumbjack/erdos-642-lean — UNVERIFIED, needs screen).
- Cross-checked as already portalled (excluded): `1337isnot1337/solved-conjectures` (LPI-297), `lsernau/abc-lean`, `lsernau/grh-lean` (flagged DUP in Pass 2 baseline).
- Headline: a Dec 2026 wave of AI-formalized conjecture solves (Lean 4) plus strong arXiv preprint solves — Vojta height/GCD (x2), Kalai 3^d certified, Borodin-Kostochka, Erdos #550, Erdos-Nesetril deg-4 + large-Delta, fractal uncertainty principle, Frankl k-Sperner, Lev, Bollobas-Leader, Graver, Iitaka, Rognes counterexample, big-line-big-clique Lean proof, Nagata Lean formalization, and a claimed ETH refutation (OpenAI/Anthropic, via Quanta Dec 21).

## Collision Check vs 14 Active Erdos Targets

Active targets: #49, #147, #223, #308, #361, #465, #478, #579, #616, #642, #724, #908, #1060, #1094.

| Item | Target | Detail | Status |
|---|---|---|---|
| `Javilop/erdos-616-local-transversals` | **#616** | Partial results: transversal bound + dense-core theorem with Lean proof for finite families | LEAN_FORMALIZATION (partial) |
| `2612.28629` (Xiaolin Wang, JSP-000522) | **#642** | Claimed DISPROOF of #642 | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `dumbjack/erdos-642-lean` | **#642** | Lean formalization of the #642 disproof claim | UNVERIFIED_CLAIM/NEEDS_SCREEN |

No collisions against #49, #147, #223, #308, #361, #465, #478, #579, #724, #908, #1060, #1094.

## Top P0 Table (Immediate Frontier Math / Direct Pillar Convergence)

| ID | Source | Date | Title | Status | Erdos |
|---|---|---|---|---|---|
| `2612.27652` | arxiv | 18 Dec 2026 | A Classical Proof of Vojta's Conjecture for Blowups of Abelian Surface | PREPRINT_SOLVE | — |
| `2612.28601` | arxiv | 18 Dec 2026 | Positivity of Hodge line bundles and an analytic proof of Iitaka subad | PREPRINT_SOLVE | — |
| `2612.28629` | arxiv | 2026-12-22 | Xiaolin Wang: claimed DISPROOF of Erdos #642 (active target), formaliz | UNVERIFIED_CLAIM/NEEDS_SCREEN | #642 **ACTIVE TARGET COLLISION** |
| `2612.31285` | arxiv | 21 Dec 2026 | The stable rank conjecture of Rognes is false | PREPRINT_SOLVE | — |
| `2612.32282` | arxiv | 22 Dec 2026 | A Short Certified Proof of Kalai's $3^d$ Conjecture in Dimension Five | PREPRINT_SOLVE | — |
| `2612.32313` | arxiv | 22 Dec 2026 | A proof of Graver's maximality conjecture | PREPRINT_SOLVE | — |
| `2612.33126` | arxiv | 22 Dec 2026 | A curvature proof of Vojta's geometric height inequality | PREPRINT_SOLVE | — |
| `2612.33339` | arxiv | 22 Dec 2026 | A proof of the Bollobás--Leader conjecture on subsequence sums | PREPRINT_SOLVE | — |
| `2612.33393` | arxiv | 22 Dec 2026 | Distinct partial sums of a random ordering of a finite abelian group:  | PREPRINT_SOLVE | — |
| `2612.33441` | arxiv | 22 Dec 2026 | The Erdős--Nešetřil conjecture for graphs of maximum degree four | PREPRINT_SOLVE | #550-adjacent (Erdos-Nesetril) |
| `2612.33470` | arxiv | 22 Dec 2026 | A proof of the Borodin--Kostochka conjecture | PREPRINT_SOLVE | — |
| `2612.34365` | arxiv | 22 Dec 2026 | A short proof of Erdős Problem 550 | PREPRINT_SOLVE | #550 |
| `2612.34910` | arxiv | 22 Dec 2026 | Proof of Frankl's conjectures on $k$-Sperner families with bounded uni | PREPRINT_SOLVE | — |
| `2612.35433` | arxiv | 22 Dec 2026 | A simple proof of the fractal uncertainty principle over $\mathbb{R}^d | PREPRINT_SOLVE | — |
| `FireflySentinel/bost-conjecture` | github | 2026-12-19 | A proof of the Bost conjecture, with a Lean formalization. | TRACKED_LOW_TRUST | — |
| `Javilop/erdos-616-local-transversals` | github | 2026-12-22 | Partial results on Erdős #616. A transversal bound and a dense-core th | LEAN_FORMALIZATION | #616 **ACTIVE TARGET COLLISION** |
| `dumbjack/erdos-642-lean` | github | 2026-12-22 | Lean formalization of claimed disproof of Erdos #642 (Xiaolin Wang, JS | UNVERIFIED_CLAIM/NEEDS_SCREEN | #642 **ACTIVE TARGET COLLISION** |
| `methuku-git-hub/erdos-nesetril-lean` | github | 2026-12-22 | A proof of the Erdős–Nešetřil conjecture for large Δ, by Ramon I. Garc | LEAN_FORMALIZATION | — |
| `n33levo/big-line-big-clique-lean` | github | 2026-12-16 | This is Neel Sarkar's Lean 4 proof solving the big-line–big-clique con | LEAN_FORMALIZATION | — |
| `openai/math (ETH disproof artifacts)` | github | 2026-12-21 | Quanta (Dec 21): OpenAI and Anthropic separately refuting Exponential  | PREPRINT_SOLVE | — |
| `theckl/NagataConjecture` | github | 2026-12-19 | A high-standard Lean formalization of Open AI's proof of Nagata's Conj | LEAN_FORMALIZATION | — |

## P1 Table (High-Signal Secondary Solves & Counterexamples)

| ID | Source | Date | Title | Status | Erdos |
|---|---|---|---|---|---|
| `2612.23622` | arxiv | 16 Dec 2026 | A Proof of the Codenotti-Santos Conjecture on the Three-Dimensional Fl | PREPRINT_SOLVE | — |
| `2612.24539` | arxiv | 16 Dec 2026 | An odd-order counterexample to supermonomiality | PREPRINT_SOLVE | — |
| `2612.24914` | arxiv | 16 Dec 2026 | Probing the Symmetries of Strongly Regular Graphs and a Resolution of  | PREPRINT_SOLVE | — |
| `2612.25632` | arxiv | 17 Dec 2026 | A Proof of a Conjecture by Loewner and Titus for Real Homogeneous Bina | PREPRINT_SOLVE | — |
| `2612.26206` | arxiv | 17 Dec 2026 | A conjecture of Erdős on products of terms in arithmetic progression | PREPRINT_SOLVE | — |
| `2612.26449` | arxiv | 17 Dec 2026 | A Lean Proof of the Brocard-Ramanujan Conjecture | PREPRINT_SOLVE | — |
| `2612.26560` | arxiv | 17 Dec 2026 | Kuznetsov's conjecture on jumping lines for $V_5$: minimal counterexam | PREPRINT_SOLVE | — |
| `2612.27021` | arxiv | 17 Dec 2026 | A solution to the Haar measure problem | PREPRINT_SOLVE | — |
| `2612.27953` | arxiv | 18 Dec 2026 | Boundary Covering Rigidity, Zonotope Characterization, and the Complet | PREPRINT_SOLVE | — |
| `2612.28467` | arxiv | 18 Dec 2026 | Two counterexamples to Exel's Effros--Hahn conjecture | PREPRINT_SOLVE | — |
| `2612.29265` | arxiv | 18 Dec 2026 | A solution to Dar's conjecture | PREPRINT_SOLVE | — |
| `2612.29989` | arxiv | 21 Dec 2026 | The Erdős-Nešetřil conjecture for graphs of large maximum degree | PREPRINT_SOLVE | — |
| `2612.30023` | arxiv | 21 Dec 2026 | A Fixed Point Proof of the Directed Grid Theorem | PREPRINT_SOLVE | — |
| `2612.30228` | arxiv | 21 Dec 2026 | A counterexample to the Fomin--Kirillov nonnegativity conjecture | PREPRINT_SOLVE | — |
| `2612.30807` | arxiv | 21 Dec 2026 | A short proof of the cycle--clique Ramsey conjecture | PREPRINT_SOLVE | — |
| `2612.30944` | arxiv | 21 Dec 2026 | Oddomorphing a Vortex: A Proof of the Weak Roberson Conjecture | PREPRINT_SOLVE | — |
| `2612.31205` | arxiv | 21 Dec 2026 | Counterexamples to the girth conjecture for stepwise transmission irre | PREPRINT_SOLVE | — |
| `2612.32204` | arxiv | 22 Dec 2026 | Proofs of Two Conjectural $q$-Generalizations of Van Hamme's Supercong | PREPRINT_SOLVE | — |
| `2612.32525` | arxiv | 22 Dec 2026 | A convex counterexample to the barker--larman problem in dimension 4 | PREPRINT_SOLVE | — |
| `2612.32679` | arxiv | 22 Dec 2026 | Proof of an Alder-type partition conjecture of Andrews | PREPRINT_SOLVE | — |
| `2612.32849` | arxiv | 22 Dec 2026 | Entropy Functions on Two-Dimensional Faces of Polymatroidal Region of  | PREPRINT_SOLVE | — |
| `2612.32930` | arxiv | 22 Dec 2026 | Regular bipartite counterexamples to Zaker's conjecture on the Grundy  | PREPRINT_SOLVE | — |
| `2612.33466` | arxiv | 22 Dec 2026 | Lean Proofs of Two Generalizations of the Brocard-Ramanujan Conjecture | PREPRINT_SOLVE | — |
| `2612.33471` | arxiv | 22 Dec 2026 | Proof of a refined decomposition conjecture for alternating sign matri | PREPRINT_SOLVE | — |
| `2612.33488` | arxiv | 22 Dec 2026 | Odd prime labelings of Cartesian products and a proof of the Carter-Fo | PREPRINT_SOLVE | — |
| `2612.33754` | arxiv | 22 Dec 2026 | Counterexamples to the Artinian Berger conjecture in characteristic ze | PREPRINT_SOLVE | — |
| `2612.34546` | arxiv | 22 Dec 2026 | A counterexample to the mass-Hom bound conjecture | PREPRINT_SOLVE | — |
| `2612.34634` | arxiv | 22 Dec 2026 | The Elementary Type Conjecture is True | PREPRINT_SOLVE | — |
| `2612.34732` | arxiv | 22 Dec 2026 | A Sharp Bound on the Palindromic Length of Factors and Binary Extremal | PREPRINT_SOLVE | — |
| `2612.35135` | arxiv | 22 Dec 2026 | Elementary modifications of Q-manifolds: untwisting Dotsenko's twisted | PREPRINT_SOLVE | — |
| `2612.35520` | arxiv | 22 Dec 2026 | New lower bounds for the parity of multipartitions | PREPRINT_SOLVE | — |
| `Ethan-prog-netizen/erdos-404-progress` | github | 2026-12-22 | Lean 4 formalization of Erdős Problem #404 (Parts I–III): unconditiona | LEAN_FORMALIZATION | #404 |
| `Ico-NLE/weighted-bernoulli-sums` | github | 2026-12-19 | A proof of the Milojević–Sudakov conjecture on weighted Bernoulli sums | GITHUB_SOLVE | — |
| `Ivaj1/erdos-629-lower-bounds` | github | 2026-12-22 | Erdős Problem 629: explicit lower bounds for the least non-k-choosable | LEAN_FORMALIZATION | #629 |
| `Ivaj1/erdos-876-reciprocal-sum` | github | 2026-12-22 | Erdős Problem 876: an infinite sum-free set with reciprocal sum > 2.06 | LEAN_FORMALIZATION | #876 |
| `Javilop/erdos-1154-hausdorff-dimension` | github | 2026-12-22 | Erdős #1154. A model with no real subring of intermediate Hausdorff di | GITHUB_SOLVE | #1154 |
| `ProjectThreefold/es34-independent-build` | github | 2026-12-22 | Independent build of Trybushnyi's Lean proof of the exponent 3/4 for E | LEAN_FORMALIZATION | — |
| `brainsandmolecules/shannon-c7-9a-lean` | github | 2026-12-22 | Potential major Lean claim: Shannon capacity C7/C9 formalization (flag | UNVERIFIED_CLAIM/NEEDS_SCREEN | — |
| `clnudt/A_Leaf_Condition_for_Bukh_Conlon_Conjecture` | github | 2026-12-22 | Proving the Bukh–Conlon conjecture for balanced leaf-rooted trees whos | GITHUB_SOLVE | — |
| `ctnyanya/invariant-spanning-trees` | github | 2026-12-22 | Settles a 2026 conjecture on invariant spanning trees: false for n = 5 | GITHUB_SOLVE | — |
| `haoruilee/jsp-000328-lean` | github | 2026-12-21 | Lean 4 formalization and mathematical proof of JSP-000328 (Brocard-Ram | LEAN_FORMALIZATION | — |
| `jrusakie/erdos-1073` | github | 2026-12-22 | Erdős problem #1073: an x/log x upper bound for A(x), exact values up  | LEAN_FORMALIZATION | #1073 |
| `jrusakie/erdos-278` | github | 2026-12-22 | Erdős 278 · Covered densities for prescribed moduli, an arithmetic for | LEAN_FORMALIZATION | #278 |
| `jsli-xili/matching-mimicking-networks` | github | 2026-12-20 | A proof of the polynomial-size existence conjecture for matching-mimic | GITHUB_SOLVE | — |
| `lispc/kepler-lean4` | github | 2026-12-22 | Potential major Lean claim: Kepler conjecture formalization (flagged i | UNVERIFIED_CLAIM/NEEDS_SCREEN | — |
| `methuku-git-hub/vu-list-coloring` | github | 2026-12-22 | Lean 4 formalization of Peter Bradshaw and Abhishek Methuku’s proof of | LEAN_FORMALIZATION | — |
| `quanta ETH/RH story` | web | 2026-12-21 | Quanta Dec 21 'Disproof of a Flagship Hypothesis': ETH refuted by Open | UNVERIFIED_CLAIM/NEEDS_SCREEN | — |
| `silverdavi/lonely-runner` | github | 2026-12-19 | Proofs, open cover certificates, and Lean 4 formalizations for the lon | LEAN_FORMALIZATION | — |
| `xiaruizhan/Bellissard` | github | 2026-12-22 | Lean 4 formalization accompanying A Proof of Bellissard’s Dimension Co | LEAN_FORMALIZATION | — |

## GitHub/Lean/Formalized Solves Delta

62 new unportalled GitHub repos (Lean 4 formalizations, solved-conjectures aggregates, Erdos problem campaigns). Notable: `methuku-git-hub/erdos-nesetril-lean` (pairs with arXiv 2612.29989/2612.33441), `n33levo/big-line-big-clique-lean` (Neel Sarkar), `theckl/NagataConjecture` (OpenAI Nagata proof), `ProjectThreefold/es34-independent-build` (independent replay of Erdos-Straus 3/4 exponent), teorth/erdosproblems formalization delta (PRs 778-791: Lean formalizations recorded for #320, #708, #833, #916, #1012, #1152, #1198, #800). High-volume low-trust campaigns tracked at P2: `0thernes/erdos-142-battlespace-campaign-v64/v65`.

## Caution / Unverified Preprints (Law 4 — never treat as proven)

| ID | Claim | Tag |
|---|---|---|
| `2612.28629` | Xiaolin Wang: claimed DISPROOF of Erdos #642 (active target), formalized in Lean | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `dumbjack/erdos-642-lean` | Lean formalization of claimed disproof of Erdos #642 (Xiaolin Wang, JSP-000522) | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `brainsandmolecules/shannon-c7-9a-lean` | Potential major Lean claim: Shannon capacity C7/C9 formalization (flagged in Pas | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `lispc/kepler-lean4` | Potential major Lean claim: Kepler conjecture formalization (flagged in Pass 1 n | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `quanta ETH/RH story` | Quanta Dec 21 'Disproof of a Flagship Hypothesis': ETH refuted by OpenAI and Ant | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `2612.23930` | Optical Resolution of Bartnik's Cosmological Splitting Conjecture | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `2612.25640` | On the Proof of the Twin Prime Conjecture | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `2612.28537` | A proof of DAO | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `2612.28560` | Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis,  | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `SpicyTrading/poincare-core` | Lean 4 proof of the topological Poincaré conjecture as one pinned library: 498 f | UNVERIFIED_CLAIM/NEEDS_SCREEN |
| `siqiliu-tsinghua/jc2` | Potential major Lean claim flagged in Pass 1 (jc2) | UNVERIFIED_CLAIM/NEEDS_SCREEN |

Notably: Twin Prime claimed proof `2612.25640` (crackpot-pattern), claimed Artin holomorphy/extended RH proofs `2612.28560`, claimed topological Poincare Lean proof `SpicyTrading/poincare-core` (498 files), claimed ABC/GRH Lean proofs (`lsernau`, already DUP-flagged), claimed Bost conjecture proof `FireflySentinel/bost-conjecture`, claimed Matveev-Jaco-Rubinstein AI proof `nijingxing/*`, and the Quanta-reported ETH refutation + November RH claim (secondary reporting; primary papers not yet located).

## SOP-19 Interpose Hits (Top 5 P0, domain-stripped per Law 5)

| Item | Pillar hits | Primitives | Action |
|---|---|---|---|
| `2612.33126` Vojta curvature proof | none | — | CONFIRM_NA (no exact-operator bridge yet) |
| `2612.27652` Vojta/Silverman GCD | none | — | CONFIRM_NA |
| `2612.32282` Kalai 3^d certified | optimization_quantization + pure_math_formal | minimax_lp_chebyshev, combinatorial_matroid_polytope | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION (nodes: track-s77, track-s204, track-s105, track-s21d) |
| `2612.35433` Fractal uncertainty principle | architecture_silicon + pure_math_formal | fast_transform_fourier_hadamard, spectral_inertia_duality | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION (nodes: track-s164, track-s156b, track-s204, track-s105) |
| `2612.33470` Borodin-Kostochka | none | — | CONFIRM_NA |

Law-5 guard on all runs: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

## Recommended Top 3 Portals to Excavate Next

1. **Erdos #642 disproof claim** (`2612.28629` + `dumbjack/erdos-642-lean`): an active target allegedly DISPROVED with a Lean certificate — highest-value verification target; screen the Lean repo and primary preprint before any portal write.
2. **Vojta height/GCD pair** (`2612.33126` + `2612.27652`): two independent December proofs of Vojta-type height inequalities and Silverman's GCD conjecture — direct convergence with the expedition's pure-math/formal pillar; excavate both and cross-check consistency.
3. **Kalai 3^d certified proof** (`2612.32282`): already interpose-positive against optimization_quantization (polytope/LP primitives) and pure_math_formal (matroid polytope) — a certified combinatorial proof with exact-operator transfer potential into SiliQuant/point-charges tracks.

---
*Inventory: `RECENT_MATH_SOLVES_INVENTORY.json` (all 145 items with id/source/date/title/url/tier/status_tag/erdos_collision/pillar_bridge).*