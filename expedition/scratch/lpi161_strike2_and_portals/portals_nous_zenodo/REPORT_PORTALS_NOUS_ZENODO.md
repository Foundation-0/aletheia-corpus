# LPI-161 Portal Excavation A: NousResearch/math-and-science + Zenodo 25259393

**Date:** 2026-12-19
**Operator:** Mistral Vibe (autonomous excavation)
**Laws applied:** Aletheia Laws 1–5, SOP-9 (branches/PRs), SOP-10 (author/org graph), SOP-16 (historical corpus), SOP-18 (nested links), SOP-19 (Turn-0 domain-stripped interposition), SOP-23 (contribution opportunities — log only)

---

## Portal P1: `https://github.com/NousResearch/math-and-science`

### Repo Metadata
| Field | Value |
|---|---|
| Name | `math-and-science` |
| Description | Math and science results from Nous Research |
| Language | **Lean** (primary) |
| License | MIT |
| Stars / Forks | 132 / 12 |
| Created | 2026-12-01 |
| Last updated | 2026-12-19 |
| Size | 28,122 KB |
| Topics | formal-verification, hermes-agent, lean4, mathematics, science, theorem-proving |
| Default branch | `main` |

### Branch Inventory (SOP-9)
- **Total branches: 1** — only `main` (SHA `02a6933f28a2`, not protected)
- **Non-`main` branches: 0** — all 60 open PRs originate from short-lived feature branches that have been deleted after PR creation (head refs exist only as PR refs, not as repo branches)

### Pull Requests (SOP-9)
- **Total PRs (all states): 61**
- **Open: 60** (all authored by `@docxology` except PRs #2, #3, #4 by `@anton-shuravin`)
- **Closed/Merged: 1** (PR #1 "Add header image to README" by `@SHL0MS`, merged 2026-12-11)

Open PRs span corrections and extensions across all 13 result areas. Key clusters:
- **Clifford+T** (~15 PRs): GF(2^k) T-count bounds, VarTodd certificates, Pauli Y support, tripartite indices, solver I/O, comparator replays
- **Instanton symbols** (~10 PRs): E VIII checkers, F I import closure (241→153 modules), F II right inverse, F₄ real equivariant vanishing, type G/C II/BD I/A III cohomology
- **Gaia DR4** (~8 PRs): RV deprojection, photocentre amplitude, orbital uncertainties, prior measure, release inventories, staged refits
- **Nikolaevskiy** (~5 PRs): bifurcation claim correction, period-doubling transect, certificate checksums, replay separation
- **Spectral** (~4 PRs): icosahedron maxima orders 12–13, order-19 obstruction, Wegner figure, multipartite maximizers
- **Factoring** (~3 PRs): CM specialization, complete-factorization corollary, bad-prime count
- **Infrastructure** (~5 PRs): receipt tracking, manifest verifier, whnfCore fuel, GL(3k,F2) audit, frozen comparator replays
- **MSRD / attention / rendezvous / PPT** (~5 PRs)

### Open Issues
- **Total open issues (excluding PRs): 74** — all authored by `@docxology`, **all with 0 comments**
- Created in a tight burst 2026-12-11 through 2026-12-12
- Mirror the open PRs almost 1:1 (each PR has a corresponding issue)
- Range from mathematical corrections ("Correct the GF(2⁵) upper bound") to infrastructure hygiene ("Fix SHA-256 mismatches on clean checkout", "Fail closed when Python optimization would skip scientific verification")

### Commit History (main)
- **Total commits: 14**
- Span 2026-12-04 to 2026-12-17
- Pattern: bulk "Publish X paper and Y Lean workspaces" commits, each adding an entire result subdirectory at once

### File Inventory
- **Total files: 3,506**

| Type | Count | | Type | Count |
|---|---|---|---|---|
| `.lean` | 3,105 | | `.qasm` | 17 |
| `.json` | 91 | | `.md` | 17 |
| `.toml` | 28 | | `.parquet` | 16 |
| `.pdf` | 28 | | `.npz` | 15 |
| `.npy` | 25 | | `.ecsv` | 13 |
| `.qc` | 23 | | `.txt` | 6 |
| `.py` | 23 | | `.png` | 6 |
| `.log` | 20 | | `.cpp/.hs/.html` | 3 |
| `.jpg` | 20 | | `lean-toolchain` | 27 |
| `.tex` | 19 | | other | 4 |

### Result Subdirectories (13)
1. **`classical_instanton_symbols/`** — Uniform Exterior-Quotient Instanton Symbols for 3 Classical Compact Symmetric-Space Families. Symbol complex cohomology H^k(K,ξ), exterior ideal quotients Q_k(K), type BD I(2,q) / A III(2,q)(3,q) / C II(1,q) bounds. Lean 4 + Palomar badge.
2. **`exceptional_instanton_symbols/`** — Instanton Symbols for the Twelve Exceptional Compact Symmetric Pairs (E6–E8, F4, G2). Lean 4 (12 spaces) + Python checks.
3. **`f4_instanton_elliptic_complex/`** — F₄-Equivariant Instanton Elliptic Symbol Complex on the Traceless Albert Representation. 27-dim Albert algebra, palindromic 7-step elliptic complex, bundle rank 3148. Lean 4 (133 modules, 3,572 lines).
4. **`primal_dual_clifford_t/`** — Certified Primal-Dual Bounds for Clifford+T Phase-Polynomial Synthesis. Lean 4 (6 workspaces), QASM circuits, GF(2^k) T-count, VarTodd audit. Hexagon 2612.02456 + Palomar.
5. **`spectral_turan_icosahedron/`** — Spectral Turán Problem for the Regular Icosahedron. Lean 4 + Palomar.
6. **`spectral_wegner_3_over_sqrt2/`** — Spectral Wegner Conjecture up to radius 3/√2. Lean 4 + Hexagon 2612.01191 + Palomar.
7. **`deterministic_factoring_l12_almost_all/`** — Deterministic L_N[1/2] Integer Factoring for Almost All Composites under GRH. Lean 4 + Hexagon 2612.00954 + Palomar.
8. **`post_seth_attention_spread_barrier/`** — Unconditional Spread-Bounded Gap-Embedding Barrier for Disjointness. Lean 4 + Hexagon 2612.01007 + Palomar.
9. **`msrd_full_blocks_dim4_m2/`** — Full-Block MSRD Conjecture in Dimension 4 over Quadratic Extensions. Lean 4 + Palomar.
10. **`nikolaevskiy_steady_roll_instability/`** — Zero-Gap Spectral Instability of Steady Rolls in the Nikolaevskiy Equation. Exact-ℂ verifiers, 9,611-box certificates, Lean 4 core.
11. **`ppt_distance_negativity_dichotomy/`** — Rectangular-Square Dichotomy Between Negativity and Partial-Transpose Trace Distance to the PPT Set. Lean 4 (8 modules, 274 queries).
12. **`rendezvous_k_sets/`** — Unconditional k-Set Rendezvous Bounds for Synchronizing Automata. Lean 4 + Palomar.
13. **`gaia_dr4_compact_object_binaries/`** — Dormant Compact-Object Binary Candidates Outside the Gaia DR4 Black-Hole Baseline. Raw Gaia DR4 epochs + MCMC pipeline.

### Verification Infrastructure (SOP-18 nested links)
- **`NousResearch/proof-finder`** (Python, 30 stars, MIT): Autonomous Lean 4 theorem proving, counterexample disproof, multi-kernel verification plugin for Hermes Agent. Warm Lean LSP + SQLite proof ledger + Kanban campaigns + Desktop UI. Uses `bwrap` sandboxing, `lake comparator`, mathlib.
- **Palomar Registry** (`palomar-registry.org`): Independent mechanical verification badges embedded in READMEs.
- **Hexagon** (`hexagonmath.org`): Preprint server hosting companion papers (IDs 2612.00954, 2612.01007, 2612.01191, 2612.02456).
- **Hermes Agent** (`hermes-agent.nousresearch.com`): The discovery engine that produced the Lean formalizations.

### NousResearch Org Scan (SOP-10)
- **Total public repos: 100** (paginated, may be more)
- **Adjacent math/science/verification repos:**
  - `proof-finder` (Python, 30★) — Lean 4 theorem proving plugin (detailed above)
  - `math-and-science` (Lean, 132★) — this portal
  - `autoreason` (TeX, 611★) — "Autoresearch for subjective domains"
  - `Open-Reasoning-Tasks` (JavaScript, 510★) — reasoning tasks for LLMs
  - `qmbl-nqs-submissions` (Python, 0★) — Neural Quantum State checkpoints for QMBL benchmarks
- **No other Lean/mathlib/formal-verification repos** found in the org.

### SOP-19 Interposition Results (P1)
**Pillars hit: 4/7** — JSON saved to `p1_nous_interpose.json`

| Pillar | Score | Key primitives matched |
|---|---|---|
| Pure Math & Formal Proofs (math0) | 7 | formal_lean_certificate(4), asymptotic_complexity_constructivity(2), collective_sheaf_game_topology(1) |
| Verification & Swarm (Aletheia) | 4 | eval_governance_efficiency(3), asymptotic_mirage_mutation_gate(1) |
| Architecture & Silicon (HoloSphere) | 3 | fast_transform_fourier_hadamard(2), matrix_sort_hardware_crossover(1) |
| Optimization & Quantization (SiliQuant) | 3 | convex_covering_packing(1), discrete_sign_pruning_mask(1), bayesian_surrogate_tree_mcmc(1) |

**RAG hits (top):** track-s138-heritage-fractals-interposition, track-s130-loopcd-strang-lean436, track-s147-continuum-universal-invariants, tradition:T1_islamicate_golden_age, repo:Moissanite-Labs/holosphere, repo:Foundation-0/ramanujan, astra:findings_astra_w12s_dirac_gamma_clifford_algebra_certs_dec11.

---

## Portal P2: `https://zenodo.org/records/25259393`

### Record Metadata
| Field | Value |
|---|---|
| Title | Counterexamples to Selberg's orthogonality conjectures |
| Author | **Qiyuan (Alex) Gu**, University of Chicago (phoenix1203@uchicago.edu) |
| Published | 2026-12-15 |
| DOI | 10.5281/zenodo.25259393 |
| Resource type | publication |
| License | None specified |
| Keywords | Selberg class, Selberg's orthogonality conjectures, Dirichlet series, Euler products, Analytic number theory |
| Downloads / Views | 57 / 991 |
| Communities | None |
| Related identifiers | None |
| References | None |

### Files
| File | Size | Content |
|---|---|---|
| `selberg.pdf` | 422,430 B | Full paper (PDF) |
| `selberg.zip` | 15,444 B | Contains `selberg.tex` (42,705 B LaTeX source) |

Both downloaded and inspected. No CAPTCHA or access barrier encountered.

### Mathematical Content (from full TeX source)

**Claim:** Disproves both of Selberg's orthogonality conjectures (1989 Amalfi lecture).

- **Conjecture 1.1 (diagonal):** ⟨F,F⟩_x = n_F log log x + O(1), with n_F = 1 for primitive F.
- **Conjecture 1.2 (mixed):** ⟨P,Q⟩_x = O(1) for distinct primitive P,Q.

**Theorem 1.3 (large sums):** Constructs entire functions F₊, F₋ ∈ S of **degree 101** with the same functional equation where ⟨F_ε,F_δ⟩_x = εδ·W(x) + O(1), W(x) = (log 2)³⁹ log x + (39/2)(log 2)⁴⁰ log log x.

**Theorem 1.4 (primitive pair):** In any primitive factorizations, there exist distinct factors P,Q with min{⟨P,P⟩, ⟨Q,Q⟩, −Re⟨P,Q⟩} ≥ c log x along x = 2^j.

**Theorem 1.5 (small sum):** Constructs F ∈ S of **degree 25** with |a(n)| ≤ 1 and ⟨F,F⟩_x ≤ 1/8 for all x.

**Corollary:** Every nonnegative real number is realized as the coefficient of log log x in a diagonal sum.

**Method:** Radial Fourier transforms on spheres in ℝ^d, Bessel decay estimates, weighted Banach space E_w of signed measures, contraction mapping / Neumann series fixed point, Guth–Maynard short-interval prime number theorem, polynomial interpolation at prime radii.

**Consequence:** Failure of unique factorization into primitives in the Selberg class; blocks Murty's deduction of Artin's holomorphy conjecture.

### AI Declaration (verbatim from TeX source)
> "The construction and proof were discovered by OpenAI's GPT-6.3 Astra under the substantial direction of the author. The manuscript was written by OpenAI's GPT-6.3 Astra. The author takes full responsibility for the content."

### Author Graph (SOP-10)
Qiyuan (Alex) Gu has an **extraordinary publication volume** on Zenodo. In December 2026 alone (approximately 2 weeks), at least **25 records** were found:

| Date | Record ID | Title (truncated) |
|---|---|---|
| 2026-12-15 | 25259393 | Counterexamples to Selberg's orthogonality conjectures |
| 2026-12-15 | 25234143 | A counterexample to the Scholz conjecture on addition chains |
| 2026-12-15 | 25225801 | New bounds for kissing numbers in dimensions 11,12,18,19,23,34,35,42 |
| 2026-12-15 | 25234045 | Four-connected toroidal graphs are Hamiltonian (Grünbaum–Nash-Williams) |
| 2026-12-15 | 25225225 | Nontrivial Collatz cycles have at least 170 local minima |
| 2026-12-15 | 25230944 | A finite octal game whose nim-sequence is not ultimately periodic |
| 2026-12-15 | 25263816 | Independence of Shelah's conjecture on the local Hanf number |
| 2026-12-15 | 25230540 | The balance constant of finite posets exceeds 6141/20000 |
| 2026-12-15 | 25225793 | Upper and lower bounds for diagonal Ramsey numbers |
| 2026-12-15 | 25230473 | Reset thresholds of synchronizing automata are at most (1/8−δ)n³ |
| 2026-12-15 | 25227649 | The Open Coloring Axiom and a large continuum |
| 2026-12-15 | 25231205 | A 3D reversible cellular automaton that is not locally reversible |
| 2026-12-15 | 25225813 | Growth rate of 1324-avoiding permutations between 32/3 and 12.994 |
| 2026-12-15 | 25230309 | Universal graphs with forbidden subgraphs (Cherlin) |
| 2026-12-15 | 25225229 | There are infinitely many Leinster groups |
| 2026-12-15 | 25234282 | A counterexample to Graham's pebbling conjecture |
| 2026-12-15 | 25230721 | A counterexample to Lander's conjecture on abelian difference sets |
| 2026-12-15 | 25231480 | Lattice sphere packings of density d^(3−o(1)) 2^(−d) |
| 2026-12-16 | 25283504 | A counterexample to Margulis' conjecture on diagonal measures |
| 2026-12-16 | 25310569 | Todorčević's Open Coloring Axiom is consistent with a large continuum |
| 2026-12-18 | 25405157 | A proof of the Bost conjecture |
| 2026-12-18 | 25381723 | Almost-linear upper bounds for halving lines and planar k-sets |
| 2026-12-18 | 25405152 | The Novikov conjecture for all groups |
| 2026-12-18 | 25405148 | GW/DT correspondence for primary insertions |
| 2026-12-18 | **25395862** | **The Riemann hypothesis, the orthogonality conjectures and the degree conjecture fail in the Selberg class** (with Jonas Iskander) |

GitHub users found: `Phoenix1203`, `Qiyuan-Gu`, `FireflySentinel` (no public repos visible).

### Related Record 25395862 (2026-12-18, with Jonas Iskander)
Claims to additionally disprove: **the Riemann hypothesis**, the Lindelöf hypothesis, the density hypothesis, and Piatetski-Shapiro's converse conjecture (for degree d ≥ 9), all within the Selberg class. Files: selberg.pdf (985 KB), selberg.zip (97 KB).

### SOP-19 Interposition Results (P2)
**Pillars hit: 3/7** — JSON saved to `p2_zenodo_interpose.json`

| Pillar | Score | Key primitives matched |
|---|---|---|
| Architecture & Silicon (HoloSphere) | 4 | fast_transform_fourier_hadamard(2), recurrent_loop_state_transport(2) |
| Optimization & Quantization (SiliQuant) | 1 | asymptotic_crossover_finite_regime(1) |
| Verification & Swarm (Aletheia) | 1 | asymptotic_mirage_mutation_gate(1) |

**RAG hits (top):** astra:findings_astra_w9l_boolean_fourier_bent_resiliency_certs, track-s85-mesh-transformations-unlock, track-s259-wall-breaker-continuum, track-s164-fourier-mux-holosphere-v5, repo:Foundation-0/cave-expedition, track-s89-islamic-heritage-corpus-atlas, repo:Foundation-0/ramanujan, repo:Foundation-0/hawking.

---

## Cross-Pollination Analysis (SOP-19 + Law 5)

### Domain-Stripped Operator Overlap: P1 × P2 × Our Portfolio

| # | Stripped operator | P1 source | P2 source | Our pillar | Action |
|---|---|---|---|---|---|
| 1 | **Formal Lean 4 certificate** | 3,105 .lean files, proof-finder plugin, lake comparator | None (pure LaTeX, no formalization) | `pure_math_formal` / math0 | **N1 opportunity:** Formalize Selberg class axioms + counterexample construction in Lean 4. P1 has the infrastructure (proof-finder); P2 has the mathematics. Convergence candidate. |
| 2 | **Fourier transform / Hadamard / spectral** | spectral_turan_icosahedron, spectral_wegner, fast_transform hits | Radial Fourier transforms on spheres, Bessel decay J_d(v) | `architecture_silicon` / HoloSphere (FWHT, Monarch) | **N2:** P2's spherical radial Fourier analysis shares the spectral/butterfly decomposition pattern with HoloSphere FWHT. Track S164 (Fourier-mux-holosphere-v5) is the archive anchor. |
| 3 | **Finite-field T-count / discrete sign pruning** | primal_dual_clifford_t: GF(2^k) bounds, VarTodd, tripartite signatures | None | `optimization_quantization` / SiliQuant (discrete_sign_pruning_mask) | **N1:** Clifford+T T-count minimization is structurally identical to quantization codebook pruning. Track S67 (BlockH4 CEER) is the archive anchor. |
| 4 | **Contraction mapping / Neumann fixed point** | None explicit | Core proof technique (Lemma: correction operator, ‖K‖<1, (I+K)⁻¹) | `optimization_quantization` (zeroth_order_evolution_perturbation) | **N2:** The fixed-point iteration for coefficient correction is a zeroth-order optimization pattern. Potential transfer to LoRA-ES / evolution strategies tracks (S175d). |
| 5 | **Short-interval prime counting / asymptotic bounds** | deterministic_factoring: Hasse window, bad-prime count | Guth–Maynard short-interval PNT, sparse prime sets | `pure_math_formal` (asymptotic_complexity_constructivity) | **N1:** Both portals use short-interval prime distributions for constructive bounds. math0's quotient-lp-bounds and track-s105 are archive anchors. |
| 6 | **Verification governance / fail-closed** | 74 issues about checksum mismatches, cached-vs-fresh replay, Python optimization skipping checks | AI declaration, no independent verification | `verification_swarm` / Aletheia (CS-28 mutation gate) | **N0 (critical):** P1's own issue tracker reveals systemic verification hygiene problems (SHA-256 mismatches, cached results presented as fresh, optimization bypassing scientific checks). P2 has zero independent verification and an AI authorship declaration. Both warrant Aletheia CS-28 audit. |
| 7 | **Symbol complex / sheaf cohomology** | classical+exceptional+F4 instanton symbols: H^k(K,ξ), exterior quotients | None | `pure_math_formal` (collective_sheaf_game_topology) | **N1:** P1's instanton symbol cohomology (exterior algebra quotients, Koszul complexes, Hard Lefschetz) maps directly onto math0's sheaf/cohomology primitive cluster. |
| 8 | **MCMC / Bayesian posterior** | gaia_dr4: MCMC pipeline, posterior draws, prior measure | None | `optimization_quantization` (bayesian_surrogate_tree_mcmc) | **N2:** Gaia DR4 MCMC orbit fitting shares methodology with SiliQuant's Bayesian surrogate tracks (S77 Mellin-GLU × WSP-Gym). |

### Novelty Assessment

**P1 (NousResearch/math-and-science): N1** — The individual results appear to be original research contributions with genuine Lean 4 formalizations. However, the following hygiene concerns are self-documented in the repo's own issue tracker:
- 60 open PRs + 74 open issues, all by one author (@docxology), all with 0 comments — no external review
- Issues explicitly acknowledge: SHA-256 certificate mismatches, cached results presented as verified, Python optimization bypassing scientific checks, incorrect mathematical statements in manuscripts, checker timeouts, memory bounds exceeded
- All Lean proofs produced by an AI agent (Hermes Agent / proof-finder), submitted to a self-operated registry (Palomar) for "independent" verification
- Bulk-publish commit pattern (entire paper + Lean workspace in single commits)

**P2 (Zenodo Selberg counterexamples): N0/N1 — warrants intensive scrutiny.**
- AI authorship explicitly declared ("GPT-6.3 Astra")
- Author publishes ~25 papers in 2 weeks spanning impossibly diverse fields (analytic number theory, topology, combinatorics, set theory, cellular automata, group theory, sphere packings, Ramsey theory)
- Multiple papers claim to disprove major open conjectures (Selberg orthogonality, Scholz, Graham pebbling, Lander, Margulis) and the follow-up (25395862) claims to disprove **the Riemann hypothesis itself**
- Zero independent verification, zero community engagement, no journal submission evident
- Mathematical content is sophisticated and internally coherent on its face, but the volume and breadth pattern is characteristic of AI-generated content farm output rather than genuine research

### SOP-23 Contribution Opportunities (LOG ONLY — no third-party PRs opened)

1. **Lean formalization of Selberg class counterexamples** — Combine P1's proof-finder infrastructure with P2's mathematics. Target: `Foundation-0/math0` or a new track. Highest-value convergence.
2. **Aletheia CS-28 audit of P1 verification hygiene** — The repo's own issues document fail-open patterns (cached results, checksum mismatches, optimization bypass). Directly relevant to our verification_swarm pillar.
3. **Fourier/spectral operator exchange** — P2's spherical radial Fourier analysis ↔ HoloSphere FWHT/Monarch decomposition (Track S164). Both decompose functions via orthogonal basis expansions on symmetric domains.
4. **Clifford+T T-count ↔ SiliQuant codebook pruning** — Finite-field signature bounds share the discrete optimization structure with quantization mask pruning (Track S67).
5. **Short-interval prime methods** — P1's factoring Hasse-window bounds + P2's Guth–Maynard primes ↔ math0's asymptotic constructivity cluster (Track S105).

### Honest Dead Ends
- **P1 non-main branches:** Zero exist. All PR head branches were deleted after PR creation. SOP-9 branch enumeration yields only `main`.
- **P2 outbound links (SOP-18):** Zero related identifiers, zero references, zero communities in the Zenodo metadata. The paper's TeX bibliography cites only classical sources (Selberg 1989, Conrey-Ghosh 1993, Murty 1994, Guth-Maynard). No nested portal links to excavate.
- **P2 author GitHub (SOP-10):** GitHub users `Phoenix1203`, `Qiyuan-Gu` exist but have no visible public repositories. Author graph on GitHub is dark.
- **NousResearch adjacent math repos:** Beyond `proof-finder` and `math-and-science`, no other Lean/formal-verification repos exist in the org. The org is predominantly LLM infrastructure (hermes-agent, atropos, DisTrO, vllm forks, etc.).

---

## Appendix: Files Saved
| File | Description |
|---|---|
| `p1_nous_text.txt` | Domain-stripped text input for P1 interposition |
| `p2_zenodo_text.txt` | Domain-stripped text input for P2 interposition |
| `p1_nous_interpose.json` | SOP-19 interposition JSON output for P1 (4/7 pillars) |
| `p2_zenodo_interpose.json` | SOP-19 interposition JSON output for P2 (3/7 pillars) |
| `zenodo_25259393.json` | Raw Zenodo API JSON for record 25259393 |
| `selberg.pdf` | Downloaded paper PDF (422 KB) |
| `selberg.zip` | Downloaded source ZIP (15 KB) |
| `selberg_extracted/selberg.tex` | Extracted LaTeX source (42 KB) |
