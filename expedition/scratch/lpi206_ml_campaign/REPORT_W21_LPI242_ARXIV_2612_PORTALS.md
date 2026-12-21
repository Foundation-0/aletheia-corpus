# REPORT W21 LPI-242 | Full-Text K-11 Excavation of arXiv:2612.21913v1 and arXiv:2612.30931v1 with SOP-18/SOP-19 Transfer Audit

Date: 2026-12-21. Worker: LPI-242. Scope: two arXiv HTML papers fetched in full, read cover to cover (K-11), outbound link excavation (SOP-18/SOP-9/SOP-10), Turn-0 domain-stripped interposition (SOP-19), and Law 5 (Stage A to Stage B) transfer audit against the LPI-239 bare-metal C++20 spherical-resolvent relaminarizing diffusion architecture. Zero em dashes in this report.

Method note: both papers were fetched as HTML to /tmp/lpi242/, converted to plain text, and read in full by two independent deep-read agents (one per paper) who wrote per-paper dossiers; the main agent then verified the dossiers, ran the SOP-19 interposition tool, and inspected all outbound repos via the GitHub API. /tmp/lpi242 was cleaned up after this report was written (step 6 of the task).

=====================================================================
## 1. Dossier: arXiv:2612.21913v1
=====================================================================

### 1.1 Bibliographic header

- Title: Arithmetic Tensor Geometry and the Cost of Sharing Information
- Author: Pengbin Feng, University of Southern California
- arXiv: 2612.21913v1 [stat.AP], submitted 14 Dec 2026
- License: arXiv.org perpetual non-exclusive license
- AI-assistance disclosure (verbatim from Acknowledgments): "The theoretical analysis and mathematical verification in this article were carried out with the help of GPT-6.3 Astra Ultra. Generative AI also assisted with drafting and revising the text."
- Subject keywords in metadata: "Tensor restriction, Diophantine approximation, statistical information and learning"

### 1.2 Structure (full map)

Twenty sections in six parts plus two appendices:

- I Tensor geometry: S1 Sharing a bit (the tensor Y, wire-capacity counting, half-perimeter 3/2); S2 The asymptotic spectrum of tensors (spectral points, Strassen duality, GHZ-to-W irreversibility); S3 The geometry of sharing (Euclidean prices, mean width, sum inequality 3.1, postselection); S4 Arithmetic stability under two kinds of error (rounding error L and divisibility error G, determinant measured two ways, Theorem 4.1 two-error bound); S5 Comparing one tensor across places (product formula, heights, adelic comparison inequality).
- II Finite precision: S6 Matrix multiplication, sunflowers and circuits (Strassen, proposed omega = 9/4, sunflower rho = 1/129, circuit hierarchies); S7 The abc conjecture (proposed proof, Witt coordinates, effective cutoff); S8 The extended Riemann hypothesis (proposed proof for Dedekind zeta, Vandermonde determinant, Artin primitive roots); S9 Periods, transcendence and Schanuel (proposed proof of Schanuel, period matrices, p-adic exponentials, proposed mu(pi) = 2).
- IV Model design: S10 Distances, traces and entropy; S11 Exact verification of a neural network; S12 Geometric limits on multimodal matching (correlation bounds, three-way matching bound, Appendix A optimum); S13 Model compression, task distributions and attention (Eckart-Young, tensor trains, attention rank).
- V Neural computation: S14 Width limits for two competing retrieval routes (central ML theorem, Theorem 14.3); S15 Two equivalent real encodings with opposite modular errors (Walsh/sign encoding); S16 What two attention positions can verify.
- VI Probability and PDEs: S17 What a statistic forgets; S18 What random observations reveal (Brownian paths, heat equation); S19 PDEs and tensor prices (subharmonicity, tangent-gap-equals-excess-log-loss, evolution variational inequality); S20 The price of a shared label (summary, open problems).
- Appendix A: exact optimum for two branches with crossed matches (max gamma^2 = 4/d^2, full proof). Appendix B: sources, derivations, formal statements, verification status, dependency maps.

### 1.3 Central definitions and exact equations

- Shared-bit tensor: Y_{ijk} = 1{i=j=k} on {0,1}^3; Y = e0⊗e0⊗e0 + e1⊗e1⊗e1 = D_{ABC}(2), where D_I(d) = sum_{j=1..d} bigotimes_{s in I} e_j.
- Tensor restriction: X ⪯ T means X = (A⊗B⊗C)T; key restriction D_{ABC}(d) ⪯ D_{AB}(d) ⊗ D_{BC}(d).
- Counting bound: a+c >= m, a+b >= m, b+c >= m hence a+b+c >= (3/2) m; a common bit on a unit equilateral triangle has price 3/2 versus 2 for two binary wires; asymptotic cost per bit approaches half the perimeter 3/2.
- Spectral point axioms (eq 2.1): phi(T⊕U) = phi(T)+phi(U); phi(T⊗U) = phi(T)phi(U); monotone under restriction. Strassen duality (eq 2.3): X ≲ T iff phi(X) <= phi(T) for all spectral points phi.
- Entropy formula (eq 2.2): log2(a+b) = max_p { h2(p) + p log2 a + (1-p) log2 b }.
- Sum/merge inequality (eq 3.1): H(sum_a T_a) <= Delta(S) log2 sum_a 2^{H(T_a)/Delta(S)} <= max_a H(T_a) + Delta(S) log2 m.
- Moving-a-copy price: w(h) = 1 + sqrt(1+h^2).
- Two-error determinant machinery (S4): with I_r = Z + G + L, Z in 2^{-b}Z, G in 2^q Z, ||L||_F <= eps sqrt(r): boxed rank bound R/r >= (1 - eps^2)(q - log2(1+eps))/(q + b). Theorem 4.1 (asymptotic, planar): if Y^{⊗n} = Z_n + G_n + L_n with b_n/q_n -> 0 and ||L_n||_F/||Y||_F^n -> 0, then liminf P(Z_n)/n >= w(Y), for 2^{o(n)} branches.
- Adelic comparison (S5, from unpublished preprint [38]): boxed 0 <= sum_v n_v E g_v <= lambda h_F(T).
- Matrix multiplication: T_n = sum e_{ij}⊗e_{jk}⊗e_{ki}; proposed omega_F = 9/4 via arm estimate 1 >= s - 1/(sum 1/a_i) >= (8/9) s.
- Matching/retrieval bounds (S12-S16): correlation theorem w(Y) <= P(X) + Delta(S) log2(gamma^{-2}); three-way matching bound (boxed, eq 12.4): gamma^2 <= min{ 1, (1/d) sum_a (r_a s_a t_a)^{2/3} }; additive optimum X*_{ijk} = (1{i=j}+1{j=k}+1{k=i})/d - 2/d^2 with gamma_*^2 = 3/d - 2/d^2; Appendix A exact optimum max gamma^2 = 4/d^2.
- Central ML result, Theorem 14.3: for the two-bank retrieval model X_{ijkl} = sum_{a=1..m} A^a_{ij} B^a_{kl} + sum_{c=1..v} C^c_{il} D^c_{jk} with modular decoding U = X + G, G in 2^q Z, d = 2^n, log2 m <= rho n + o(n), log2 v <= sigma n + o(n): if rho^2 + sigma^2 < 4 and b/q stays bounded, the optimal relative error E_n(m,v;b,q) -> 1 even at fixed precision; on the arc rho^2+sigma^2 = 4 exact integer constructions exist (shifted crossing construction). Proposition 14.1 (self-contained, determinant-only): if m v = o(d^2), q >= 1 and b/q bounded, the infimum of the relative error tends to 1. Proposition 14.2: at m = v = d all coordinate rank tests simultaneously pass.
- Walsh/sign encoding (S15): (-1)^{x.y} = prod_r (1 - 2 x_r y_r) = sum_{S subseteq [2n]} (-2)^{|S|} (prod_{r in S} x_r)(prod_{r in S} y_r); channel count sum_{r<q} binom(2n, r) < d^{0.402}.
- Probability/PDE results (S17-S19): expected half-perimeter limit sqrt(2 pi T) for Brownian paths; heat equation from circle averages; tangent-gap identity (eq 19.6): the gap above a tangent to the price curve is proportional to the excess expected log loss from using the wrong odds; evolution variational inequality.

### 1.4 Algorithms and pseudocode

No pseudocode blocks. Algorithmic constructions in prose: Strassen's 7-product scheme (full formulas plus numeric check); GHZ-to-W interpolation (evaluate F(t) = (e0 + t e1)^{⊗3} - e0^{⊗3} at 3n+1 points; m = n + ceil(log2(3n+1)) copies); arithmetic-progression sharing construction achieving cost per bit -> 3/2; shifted crossing construction on the arc; parallel-head verification circuit; Walsh/Hadamard sign encoding; block construction trading fractional bits for width.

### 1.5 Experimental / empirical content

None in the ML sense. The paper is purely theoretical. Quantitative content is limited to computed illustrative tables: GHZ copy counts (Table 2), finite price lower bounds (Table 5, e.g. price >= 1.4816 at n=1000), abc record triples (Table 8, ratios c/r^{4/3} up to ~1.3731), primitive-root shares vs the Hooley/Artin constant 0.3739558 (Table 9), matching squared cosines (Tables 12-13), relative-error lower bounds from bisection (Table 15, e.g. four copies raise guaranteed relative error from 0.06614 to 0.23902 at exponent 6/5, n=512), extra log loss in nats (Table 17). 27 figures, all schematic mathematics. No training runs, no baselines, no datasets, no hardware experiments.

### 1.6 Explicit limitations, failure modes, caveats (stated by the author)

1. Reliance on unverified OpenAI preprints: the repository "gives no record of peer review"; the core lower bound of Theorem 14.3 relies on proofs in preprint [43] whose general tensor bounds are NOT covered by the Lean checks.
2. AI assistance in mathematical verification and drafting (Acknowledgments).
3. Conditional results: network-verification decidability assumes real Schanuel (Macintyre-Wilkie); several propositions depend on unpublished preprints [38], [43].
4. Branch-count hypothesis: Theorem 4.1 needs 2^{o(n)} branches; 2^n branches trivialize the bound.
5. b/q hypothesis: two-error bound needs b/q -> 0; for b = q the 2x2 example keeps only half the rank.
6. Product-of-shared-labels hypothesis for Theorem 4.1.
7. Fixed-precision caveats: threshold exponents for fractional bits only bounded between sqrt(2)-7/5 ~ 0.0142 and 4/5 (open problem).
8. Tolerance sensitivity: no uniform tolerance bound for gate error; exponential amplification in squaring chains.
9. Gaussian probe caveat: adaptive tables with s < N invalidate the width test.
10. Open problems list in S20.1 (site placement, abc cutoff dominance, fractional-bit exponent infimum, minimum common width on the arc).
11. Scope caveats: VF ⊊ VBP ⊊ VP ⊊ VNP concerns specific polynomials, not P vs NP; tape multiplication bound assumes a weak exponential time hypothesis; ERH scope needs Dedekind zeta for all number fields.
12. Verification scope: Lean challenges state hypotheses and conclusion; some kernel replays were still running at time of writing; formal checks do not establish peer review.

### 1.7 Outbound links (SOP-18 excavation)

- github.com/openai/math (reference [49], "Mathematics manuscripts and proof artifacts"): the central repository. All four verification reports use pinned commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Specific files cited: lean/ComparatorChallenges/PiPolynomialApproximation.lean, lean/OAI/NumberTheory/Transcendence/CurvePeriods/PiApproximation.lean, lean/docs/017.md, 379.md, 382.md, 383.md, 384.md, and ~20 preprints under preprints/ (Arithmetic-tensor-geometry, Adelic-comparison-for-tensors-and-Hodge-filtrations, The-abc-conjecture, The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions, Schanuels-conjecture, The-matrix-multiplication-exponent-is-nine-fourths, The-irrationality-exponent-of-pi-is-2, Vojtas-conjecture-and-strong-Bombieri-Lang, Effective-Zilber-Pink-for-mixed-Shimura-varieties, Monodromy-and-algebraic-relations-among-periods, The-Mumford-Tate-conjecture-for-abelian-varieties, Algebraic-independence-of-odd-zeta-values, The-p-adic-Schanuel-conjecture, The-conjectures-of-Leopoldt-and-Gross-Kuzmin, An-exponential-bound-for-sunflowers, Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors, Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent, Paths-trees-and-grids-separate-Valiants-hierarchy, The-logarithmic-exponent-of-finite-Fourier-transforms, The-logarithmic-exponent-of-integer-multiplication-on-tapes, The-matrix-multiplication-exponent-is-nine-fourths October 2, plus a pinned commit link).
- Verification report pages: mrubinst.github.io/openai-erh-lean-check/ (Rubinstein ERH Lean check, 12 Dec 2026); math.mit.edu/~drew/abc/, /leopoldt/, /schanuel/ (Sutherland verification status reports, 12 Dec 2026).
- Hexagon preprints (self-described as AI-generated): hexagonmath.org/2612.01650v1, /2612.01557v1, /2611.01470v1.
- mathcommunity.github.io/oai-math-revised/ paper PDF (Euclidean geometry in the asymptotic spectrum of tensors).
- Classical references: DOIs, ACL Anthology (2026.findings-emnlp.1014), NeurIPS/ICML papers (Kairouz et al. federated learning; FlashAttention), Strassen 1969 PDF, Shannon zero-error PDF, Wigderson-Zu draft, etc. No Hugging Face links anywhere in the paper: no HF models, datasets, spaces, or collections to inspect.

Repo inspection of github.com/openai/math at the pinned commit 0a7d702ba75db81ba09de7600adeefcd637588c1 (depth 1, GitHub API, zero full clones):

- License: Apache License 2.0. Default branch: main (the only branch). Open PRs: 0. Open issues: 0. Created 2026-10-06, last pushed 2026-12-20.
- Repo README (verbatim key lines): "This repository contains mathematical manuscripts and supporting proof artifacts produced by an unnamed internal OpenAI model... Some outputs build upon earlier results produced by the models. This collection includes results at different stages of verification. Not all have accompanying Lean formalizations... Some of the unformalized results could have issues... these manuscripts are best understood as a form of raw research data, rather than polished academic papers."
- Scale at pinned commit: 779 preprint directories under preprints/ (CONTENTS.md at that commit describes 748 manuscripts in 379 result families); README states "~42% top-line results formalized" in Lean. lean/ contains ComparatorChallenges/ (thousands of .lean + .json challenge pairs, e.g. PiPolynomialApproximation), OAI/ (including Analysis/MatrixSigning/Machines/ with deterministic machine specs), and docs/ with 252 numbered markdown entries (017, 379, 382, 383, 384 among them).
- Assessment: the repo is real, public, Apache-2.0, but self-described as raw research data from an internal model with partial formalization. The paper's headline theorems depend on its least-verified preprints. Treat as speculative input, not as certified mathematics.

### 1.8 SOP-19 Turn-0 interposition results (domain-stripped)

Command run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/portal_ingest_interpose.py --title "Arithmetic Tensor Geometry and the Cost of Sharing Information" --file paper1.txt --json (full JSON retained during excavation; schema aletheia.turn0_interpose.v1, law5_guard TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION).

- Pillars hit: 5 of 7.
- pure_math_formal, score 4: matched primitives spectral_inertia_duality (term "zeta"), formal_lean_certificate (term "certificate"), symbolic_analytic_verification (terms "differential equations", "symbolic"). RAG archive nodes surfaced: Track S204 (Farkas peeling), Track S21h (Lean certificate compiler), Track S105 (dual Chow matroid tomography).
- architecture_silicon, score 3: fast_transform_fourier_hadamard ("spectral"), recurrent_loop_state_transport ("loop"), matrix_sort_hardware_crossover ("matrix multiplication"). RAG nodes: Track S164 (FWHT_256/Monarch-3 vs OpenAI FiniteFourier), Track S126 (HoloEmit PTX/AVX-512), Track S156b (Monarch-16x16 FWHT head), Track S189 (SiliSphere).
- optimization_quantization, score 1: asymptotic_crossover_finite_regime ("asymptotic"). RAG nodes: Track S77 (Mellin-GLU x WSP-Gym x siliquant), Track S67 (BlockH4 CEER), Track S175d (zero-backprop LoRA-ES).
- physical_engineering, score 1 and verification_swarm, score 1 (single weak primitive hits each).
- bio_connectome, historical_heritage: score 0, no hit.
- Top RAG hits included astra:findings_astra_frontier4_open_math_dec12 ("Frontier 4, 12 December 2026"), astra:findings_astra_w5b_transport_certs_dec11 ("Exact discrete transport certificates"), track:track-s152-3sat-timecut-audit, and others, all gated EXACT_OPERATOR_VERIFIED.

Law-5 reading of the hits: the pure_math_formal and architecture_silicon collisions are real primitive-level overlaps (spectral/zeta/lean-certificate vocabulary against math0; "spectral"/"loop"/"matrix multiplication" against HoloSphere/SiliKernels tracks), but per the Law-5 guard each candidate still requires an exact operator transfer or a named obstruction before it counts. The collisions are recorded below with their obstructions; none is promoted on vocabulary alone.

### 1.9 Stage A to Stage B transfers and obstructions for LPI-239

Real, checkable operators (self-contained in the paper, independent of the unverified preprints):

- T1 Tensor restriction X = (A⊗B⊗C)T as the per-cycle local-map primitive for the looped scan cycle (LPI-239 Subsystem C). The restriction D_{ABC}(d) ⪯ D_{AB}(d) ⊗ D_{BC}(d) is an exact, elementary statement.
- T2 Flattening-rank diagnostics as width diagnostics on pairwise codec couplings (Subsystems A/F): rank tests on submatrices, Proposition 14.2 showing all rank tests can pass simultaneously while modular error tends to 1 (a concrete falsifier pattern: rank tests alone do not certify retrievability).
- T3 Correlation bound (boxed eq 12.4): gamma^2 <= min{1, (1/d) sum_a (r_a s_a t_a)^{2/3}}, a provable ceiling on pairwise-shared latent models approximating equality/match tables. Directly relevant to multimodal matching limits and to outlier-free spherical training diagnostics (Subsystem D).
- T4 Two-error determinant bound R/r >= (1 - eps^2)(q - log2(1+eps))/(q + b): an exact fixed-point precision model for SIMD accumulators with divisibility wraparound (Subsystem E kernels, quant pillar). Self-contained proof sketch in S4.
- T5 Sum/merge inequality (eq 3.1) for combining branch outputs inside scan cycles.
- T6 Tangent-gap-equals-excess-log-loss identity (eq 19.6): calibration diagnostic relating price-curve tangent gaps to excess log loss; relevant to resolvent price curves on the sphere.
- T7 Gaussian probe sample-size laws (s >= N or row-norm bounded) for validating latent tables (S18.5).
- T8 Appendix A exact optimum max gamma^2 = 4/d^2 with full proof, a checkable small-d falsifier for crossed-match architectures.

Obstructions (must be named before any transfer):

- O1 The quarter-disk width threshold (Theorem 14.3) and all number-theoretic headline claims (abc, ERH, Schanuel, mu(pi)=2, omega=9/4) rest on unpublished, partially Lean-checked, AI-assisted OpenAI preprints with no peer review record; the repo itself warns some unformalized results "could have issues". Not load-bearing for architecture decisions.
- O2 Conceptual mismatch with spherical latents: the paper's prices are Euclidean half-perimeters of planar convex hulls. S^{d-1} has no native wire length or planar site placement; the half-perimeter price does not transfer directly. The mean-width formula generalizes to spheres but only the planar case is treated.
- O3 Divisibility/wraparound is register-specific: the two-error theory assumes integer grids 2^{-b}Z and 2^q Z. Spherical latents are real vectors; modular structure exists only through an external fixed-point codec, and the paper's own S13.7 caveat notes saturation and later nonlinearities can destroy divisibility.
- O4 No training laws: no gradient descent, loss landscapes, or optimization dynamics anywhere in the paper. The only training-law-like content is static (Eckart-Young compression, product-law matching bound).
- O5 The branch-count (2^{o(n)}) and b/q hypotheses are register-specific restrictions that must be re-derived for any LPI-239 instantiation.

=====================================================================
## 2. Dossier: arXiv:2612.30931v1
=====================================================================

### 2.1 Bibliographic header

- Title: Category theory meets linear algebra: a generalization of enrichment
- Author: Paolo Perrone, University of Oxford
- arXiv: 2612.30931v1 [math.CT], submitted 14 Dec 2026
- License: arXiv.org perpetual non-exclusive license
- Acknowledgments: Caio Alves, Tobias Fritz, Rostislav Matveev, Sean Moss, David Jaz Myers, Walter Tholen, Simon Willerton, and students of the Applied Category Theory course in Oxford.

### 2.2 Structure (full map)

- S1 Introduction: graph/adjacency motivation, composition as sum of products over intermediate objects, Bénabou matrices-as-monads, the guiding arithmetic rig example ([0,∞], ≤, +, ·) with Chapman-Kolmogorov interpretation, tropical rig and Lawvere metric spaces with Maslov dequantization; outline; prior art (Laplaza, Yau/Johnson, Kapranov-Voevodsky 2-vector spaces, Vasilakopoulou enriched cocategories, spans/relations/polynomials, framed bicategories, Fritz-Rischel infinite tensor products, partially additive categories).
- S2 Rig categories: definition 2.1 (bimonoidal category: symmetric monoidal (⊕,O), monoidal (⊗,I), distributivity and absorption); examples (ℕ, Boolean, arithmetic rig, tropical rig, distributive monoidal categories, Hilb_1); initiality of the zero; infinitary sums.
- S3 R-matrices: definition 3.1 (bicategory R-Mat), main constructions, matrices as graphs (walk formula, path matrix/Kleene star, trace), squares and chirality, double category structure, companions and conjoints.
- S4 R-categories: definition 4.1 (monads in R-Mat), comparison with enriched categories, R-functors and natural transformations.
- S5 Presheaves and the Yoneda lemma: presheaves as modules (not always functors), objects of natural transformations, Yoneda lemma, universal properties, weighted colimits, absolute weights.
- Appendices A.1-A.5: coherence details, infinitary inclusion maps, windowed coherence for matrix composition, construction of the double category of matrices.
- ~50 references, all classic category theory, semiring, Markov chain, and tropical literature.

### 2.3 Central definitions and exact constructions

- Rig category (Definition 2.1): a category R with symmetric monoidal (⊕,O) and monoidal (⊗,I), distributivity isomorphisms A⊗(B⊕C) ≅ (A⊗B)⊕(A⊗C), absorption A⊗O ≅ O.
- Infinitary sums (Construction 2.18): ⊕_{i∈S} A_i := colim over the directed poset of finite subsets F of ⊕_{i∈F} A_i, with transition maps from pointings o_A: O→A (requires O initial, Assumption 2.11).
- R-matrices (Definition 3.1): bicategory R-Mat, objects sets of cardinality <= κ, morphisms M: X↛Y are functions X×Y→Obj(R), identity the Kronecker matrix δ_X, composition (N∘M)(x,z) := ⊕_{y∈Y} M(x,y)⊗N(y,z) (diagrammatic order).
- Walk formula: M^{∘n}(x,y) ≅ ⊕ over walks of length n of the tensor products along the walk. Path matrix (Kleene star): M* := ⊕_{n∈ℕ} M^{∘n}. Trace tr(M) := ⊕_x M(x,x). Fixed-point identity (Proposition 3.12): M* ≅ δ ⊕ (M*∘M) ≅ δ ⊕ (M∘M*), which over the arithmetic rig is the discrete resolvent equation (1-M)G = I in first-step form G(x,z) = δ(x,z) + Σ_y M(x,y)G(y,z) (Example 3.13(iii)).
- Modules (Definition 3.19): a right module is Q: X↛1 with a 2-cell Q∘M⇒Q, no further axioms; over the arithmetic rig these are exactly superharmonic functions Σ_y M(x,y)Q(y) <= Q(x); over the tropical rig, consistent heuristics.
- Conjoint dichotomy (Theorem 3.41, verbatim): for a κ-summable rig category R, TFAE: (i) some non-injective function has a conjoint in Mat(R); (ii) every function has a conjoint (Mat(R) is an equipment); (iii) ⊕ is a coproduct in R. Over the arithmetic rig, conjoints exist exactly for injective functions (Proposition 3.40).
- R-categories (Definition 4.1): monads in R-Mat; unit j_x: I→M(x,x), multiplication μ_{x,z}: ⊕_y M(x,y)⊗M(y,z) → M(x,z).
- Theorem 4.6: if ⊕=⊔ is a coproduct, an R-category is exactly a category enriched in (R,⊗,I).
- Proposition 4.3 (arithmetic rig rigidity): an ([0,∞],≤,+,·)-category structure on X is exactly a matrix M(x,z) = ∞ if (x,z)∈T, 1 if x=z and (x,x)∉T, 0 otherwise, for a transitive relation T; the only finite-entry such category is δ_X.
- Information-loss caveat (S4.2, Remark 4.11, Example 4.12): every R-category has single-path composites making hom-objects into an enriched category, but "these single-path composites need not determine μ"; the total composition law "can contain information invisible on each individual path."
- Presheaves (Definition 5.1): P: X→Obj(R) with actions p_x: ⊕_y M(x,y)⊗P(y) → P(x); equivalently modules for the monad M.
- Yoneda lemma (Theorem 5.15, verbatim): for an R-category (X,M), x_0∈X, and presheaf (P,p): there is a bijection PSh(M)(M(−,x_0)⊗A, P) ≅ R(A, P(x_0)), natural in A and P; in particular Nat(M(−,x_0), P) ≅ P(x_0). Holds with no extra assumptions beyond κ-summability. Corollary 5.18: Nat(M(−,x_0), M(−,x_1)) ≅ M(x_0,x_1).
- Theorem 5.32 (arithmetic absolute weights): the absolute weights on an arithmetic R-category M = δ_X + ∞·T are exactly the finite positive rescalings of representables, W = r·M(−,s), 0<r<∞.

### 2.4 Algorithms and pseudocode

None. Purely theoretical category theory. Classical algorithms appear only as interpretations: Floyd-Warshall, shortest-path relaxation, the Neumann series/resolvent (1−M)^{-1}, first-step analysis of Markov chains, lumpability and bisimulation, zero-error coding and chromatic/clique numbers. No pseudocode, no implementation, no executable specification.

### 2.5 Experimental / empirical content

None. No experiments, no baselines, no quantitative results, no tables. All examples are worked mathematical specializations (arithmetic rig, tropical rig, Hilb_1, graphs/multigraphs, Markov chains, Lawvere metric spaces). The only numbers are small hand-computed illustrations (e.g. ω(B_2)=5, χ changing from 2 to 3).

### 2.6 Explicit limitations, failure modes, caveats (stated by the author)

1. Information loss: forming the underlying enriched category of single-path composites loses information in general; single-path composites need not determine μ (central caveat, abstract and S4.2).
2. Semicocartesianness (O initial) is assumed throughout for infinite sums; non-semicocartesian matrix theories need different techniques (Remark 2.15, left to future work; Example A.14 shows structural variation without initiality).
3. Missing conjoints: Mat(R) has all companions but in general not all conjoints; conjoints measure exactly how far ⊕ is from a coproduct (Theorem 3.41).
4. Componentwise square composition fails (Remark 3.34): no fold maps A⊕A→A in a non-coproduct ⊕; over the arithmetic rig this appears as the multiplicity factor |g^{-1}(w)|.
5. The Kleene star is not always the free category (Remark 3.14): walk concatenation would require fold maps.
6. Ordinary vs strong weighted colimits: the converse fails (Example 5.26 counterexamples).
7. Cauchy completion is not fully faithful over the arithmetic base (Remark 5.33): adjoining missing loops changes diagonal homs from 1 to ∞.
8. Rings with negatives such as (ℂ,+,·) fail Assumption 2.11, so infinitary sums as defined are unavailable there.
9. "Approximate categories" (composition inequality only to leading order, footnote 7) deferred to future work.
10. Various items explicitly left to future work: universal properties systematic study, projective spaces/Hilbert projective metric, non-semicocartesian complete-but-not-continuous rigs, path-integral analogy over rings with negatives.

### 2.7 Outbound links (SOP-18 excavation)

Essentially none. No GitHub links, no Hugging Face links, no project pages, no URLs to code or data in the paper body. Only arXiv identifiers of cited references (e.g. arXiv:2610.41551, arXiv:math/0608760, arXiv:1912.02769, arXiv:2107.10526, arXiv:1704.00329, arXiv:2410.08019 and others) and standard journal/book citations. There are no HF models or datasets to inspect. The "Report GitHub Issue" string at the top of the HTML is arXiv page chrome, not a paper link.

### 2.8 SOP-19 Turn-0 interposition results (domain-stripped)

Command run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/portal_ingest_interpose.py --title "Category theory meets linear algebra: a generalization of enrichment" --file paper2.txt --json (schema aletheia.turn0_interpose.v1, same law5_guard).

- Pillars hit: 3 of 7.
- architecture_silicon, score 3: recurrent_loop_state_transport ("looped"), matrix_sort_hardware_crossover ("matrix multiplication" x2, "matrix product"). RAG nodes: Track S164 (FWHT/Monarch vs OpenAI FiniteFourier), Track S126 (HoloEmit), Track S156b, Track S189 (SiliSphere).
- pure_math_formal, score 2: formal_lean_certificate ("axiom", "rigidity"). RAG nodes: Track S204, Track S21h, Track S105.
- optimization_quantization, score 1: convex_covering_packing ("quantized"). RAG nodes: Track S77, S31, S67, S175d.
- bio_connectome, historical_heritage, physical_engineering, verification_swarm: score 0, no hit.
- Top RAG hits included astra:findings_astra_w6a_homological_algebra_certs_dec11 ("Homological algebra certificates"), track:track-s90-heritage-exact-operators-lean4, track:track-s79-2dsd-multipole-dense-sparse-laws, repo:Foundation-0/cave-expedition, track:track-s97-recursive-weight-space-hill-climb, all gated EXACT_OPERATOR_VERIFIED.

Law-5 reading: the hits are vocabulary-level collisions ("looped", "matrix multiplication", "axiom", "rigidity", "quantized"). Per the guard, each requires an exact operator transfer or a named obstruction. The only substantive transfer is the resolvent/walk-kernel pattern recorded below; the rest is recorded as obstructions.

### 2.9 Stage A to Stage B transfers and obstructions for LPI-239

Transferable patterns (Stage A raw primitive level, all mathematical specifications, no code to port):

- P1 Sum-over-intermediates composition (N∘M)(x,z) = ⊕_y M(x,y)⊗N(y,z) with the Kleene star M* = ⊕_n M^{∘n} and the fixed-point identity M* ≅ δ ⊕ (M*∘M): over the arithmetic rig this is exactly the Neumann series / resolvent (1−M)G = I in first-step form. This is the most concrete transfer in the paper and matches the "spherical-resolvent" naming of LPI-239: a walk/transition kernel on a state set composed by sum-over-intermediate-states, with the resolvent computed as the Kleene star fixed point.
- P2 Infinitary sums as filtered colimits of finite partial sums (Construction 2.18): order-independent accumulators defined as suprema of finite partial sums. Design pattern for reductions that must be order-independent and defined for infinite families: accumulate over finite windows, take the monotone limit. Loosely relevant to SIMD/PTX reductions, not working GPU code.
- P3 Modules as laxly invariant vectors (Definition 3.19): over the arithmetic rig, superharmonic functions Σ_y M(x,y)Q(y) <= Q(x); over the tropical rig, consistent heuristics. For outlier-free spherical training (Subsystem D): value/potential functions invariant or superharmonic under the walk kernel of a Markov chain on the sphere's state graph is a genuine conceptual transfer.
- P4 Fiber-pushforward comparisons (Definition 3.15) and lumpability/bisimulation (Example 3.18): coarse-graining a chain along a partition map preserves the dynamics iff fiber sums match. Transferable consistency condition: when mapping latents on S^{d-1} through an external codec to a coarser space, require the pushforward (fiber-summed) kernel to match the codec's kernel (Subsystems A/F).
- P5 Chirality of squares (Definitions 3.24 vs 3.25) = strong vs exact lumpability: a coarse-graining operator has two natural directions that are not interchangeable; pick one explicitly and document it.
- P6 Conjoint dichotomy (Theorem 3.41) / Proposition 3.40: exact invertibility or adjointness of a compression map holds only under injectivity when aggregation is by addition rather than disjoint union. Codec design warning.
- P7 Yoneda lemma for modules (Theorem 5.15): representable kernels act as evaluation functionals; P(x_0) = sup{ c : c·M(·,x_0) <= P(·) } over the arithmetic base. Abstract calibration primitive: estimate a value at a point as the optimal multiplicative constant against the representable kernel row.
- P8 Absolute weights classification (Theorem 5.32): the only weighting schemes preserved by all downstream maps are rescaled point-evaluation kernels; a warning for training-objective design.

Obstructions:

- B1 The paper's concrete quantitative content lives on posetal/thin bases (arithmetic and tropical rigs are posets, so 2-cells are inequalities). A C++20 kernel-level implementation has no analogous thinness; the category wrapper adds no computational content by itself.
- B2 The information-loss caveat directly bears on looped scan cycles (Subsystem C): composing through all intermediate states at once is not the same as composing pairwise per-path; any design that tries to recover a total composition law from per-path behavior loses information in general.
- B3 Proposition 4.3 shows the arithmetic-base categories are rigid ({0,1,∞}-valued reachability structures); the rich quantitative behavior lives at the module/presheaf level, not the category level. Do not expect the category-level construction to carry continuous latent vectors.
- B4 Everything is set-indexed matrices over a fixed cardinal κ: no geometry of S^{d-1}, no SIMD/PTX, no codec interface, no training loop. Transfers P1-P8 are mathematical analogies at the primitive level, not implementations.
- B5 No quantitative benchmarks or kernel implementations: nothing to transfer quantitatively into math0, interp, or quant/kernels beyond the resolvent/Neumann fixed-point identity and the superharmonic-module characterization as reusable mathematical specifications.

=====================================================================
## 3. Direct actionable recommendations

### 3.1 For LPI-239 Stage-2 Round 2 (mistral-5-0-flash)

1. Do NOT adopt Theorem 14.3 (the rho^2+sigma^2<4 quarter-disk threshold) or any number-theoretic headline claim (abc, ERH, Schanuel, mu(pi)=2, omega=9/4) as load-bearing. They depend on unpublished, AI-assisted, partially Lean-checked OpenAI preprints with an explicit no-peer-review caveat and a repo README warning that unformalized results "could have issues". Record them as speculative context only.
2. DO adopt the self-contained, checkable results as Round-2 experiment candidates:
   - Proposition 14.1 (determinant-only regime: m v = o(d^2) with bounded b/q forces relative error to 1) as a falsifier template for two-bank retrieval-style latent couplings.
   - The correlation ceiling gamma^2 <= min{1, (1/d) sum_a (r_a s_a t_a)^{2/3}} (eq 12.4) and the Appendix A exact optimum 4/d^2 as provable ceilings for pairwise-shared latent matching models; small-d instances give exact falsifiers.
   - The two-error determinant bound R/r >= (1-eps^2)(q - log2(1+eps))/(q+b) as the fixed-point precision model for accumulator wraparound tests in Round 2.
   - The tangent-gap-equals-excess-log-loss identity (eq 19.6) as a calibration diagnostic for resolvent price curves.
3. From Paper 2, adopt as mathematical specifications (not code): the resolvent/Kleene-star fixed-point identity M* ≅ δ ⊕ (M*∘M) as the discrete resolvent equation for the spherical-resolvent kernel; superharmonic (module) value functions as an outlier-free spherical training diagnostic; the fiber-pushforward/lumpability consistency condition for any codec coarse-graining of S^{d-1} latents.
4. Respect the Paper 2 information-loss obstruction in the scan-cycle design: composing through all intermediate states at once is not recoverable from pairwise per-path composition; validate any looped-scan shortcut against the full sum-over-intermediates law.

### 3.2 For LPI-239 Stage-3 C++20 build

1. Implement the two-error determinant bound as a fixed-point wraparound precision model for SIMD accumulators (Subsystem E): it is the only exact, self-contained quantitative precision law in either paper, and it maps directly onto integer-grid accumulators with divisibility error G in 2^q Z and rounding error L.
2. Adopt the infinitary-sum-as-filtered-colimit pattern (Paper 2, Construction 2.18) as a design rule for order-independent reductions: finite-window partial sums combined by a monotone limit, which is directly implementable in C++20 SIMD reduction trees.
3. Keep the planar-price obstruction (O2) in view: do not port half-perimeter price geometry to S^{d-1} latents; if a spherical analogue of mean width is needed, derive it independently (normalized mean width on the sphere) rather than importing the planar formulas.
4. Codec boundary: apply the conjoint-dichotomy warning (P6): exact adjoint/invertible compression under additive aggregation requires injectivity; document which lumpability direction (strong vs exact, P5) each codec implements.

### 3.3 For Paper 3 v2 (diffusion architecture paper)

1. Add the correlation/flattening-rank ceilings (eq 12.4, Appendix A) as provable limits on pairwise-shared latent matching models; the paper's own Proposition 14.2 shows rank tests can all pass while modular error tends to 1, a concrete caution against rank-only diagnostics.
2. Include the information-loss caveat (Paper 2, S4.2) as a design constraint for any looped scan that composes through all intermediates at once.
3. Use the superharmonic value-function characterization as a training diagnostic for outlier-free spherical training (Subsystem D).

### 3.4 Cross-pillar transfers

- math0: Paper 1's dependency chain runs through github.com/openai/math (Apache-2.0, ~42% of top-line results Lean-formalized at the pinned commit, 252 docs entries, ComparatorChallenges .lean/.json pairs). The math0 pillar can use its ComparatorChallenges structure as a reference for challenge-based formalization tracking, but must treat the repo's unformalized preprints as unverified. Paper 2 offers Yoneda/resolvent specifications reusable as exact-operator specs for interpolation kernels.
- interp: Paper 2's module/superharmonic characterization and the Yoneda evaluation-constant primitive (P7) are the only interpolation-relevant patterns; nothing quantitative.
- quant/kernels: the two-error determinant bound (T4) is the single strongest kernel-level transfer; the order-independent finite-window accumulation pattern (P2) is the second. Paper 1's S15 Walsh/sign encoding gives a concrete low-channel signed-table construction (channel count < d^{0.402}) worth a kernel-level look.
- diffusion (Paper 3 v2): see 3.3. No training-law content exists in either paper; both are static/structural, so no optimization-dynamics transfer is possible.

=====================================================================
## 4. Ready-to-append block for cartography/frontier_portals.md

(Coordinator appends verbatim; placeholders [NEXT_ID_1] and [NEXT_ID_2] to be replaced with the next portal numbers. Zero em dashes. Do not edit this file concurrently; this block is collision-free because it is appended at the end.)

### W21 LPI-242 | arXiv 2612.21913v1 + 2612.30931v1 full-text excavation (2026-12-21)

- Portal [NEXT_ID_1]: [arXiv:2612.21913v1 "Arithmetic Tensor Geometry and the Cost of Sharing Information" (Pengbin Feng, USC, stat.AP, 14 Dec 2026)](https://arxiv.org/html/2612.21913v1) | purely theoretical, no experiments, AI-assisted verification disclosure | outbound: github.com/openai/math at pinned commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0, 1 branch (main), 0 open PRs, 0 open issues, 779 preprint dirs, ~42% Lean-formalized per README, repo self-describes as raw research data with possible issues | SOP-18 repo inspected via API depth 1, no HF links | SOP-19 hits 5/7 pillars: pure_math_formal score 4 (spectral_inertia_duality, formal_lean_certificate, symbolic_analytic_verification), architecture_silicon score 3 (fast_transform_fourier_hadamard, recurrent_loop_state_transport, matrix_sort_hardware_crossover), optimization_quantification 1, physical_engineering 1, verification_swarm 1 | Law-5 transfers: tensor restriction as scan-cycle primitive, flattening-rank diagnostics, correlation ceiling gamma^2 <= min{1,(1/d)sum(r_a s_a t_a)^{2/3}}, two-error determinant bound R/r >= (1-eps^2)(q-log2(1+eps))/(q+b) for fixed-point SIMD wraparound, merge inequality 3.1, tangent-gap-equals-excess-log-loss 19.6 | Obstructions: Theorem 14.3 quarter-disk threshold and abc/ERH/Schanuel/mu(pi)=2/omega=9/4 claims rest on unverified AI-assisted preprints, planar half-perimeter price does not transfer to S^{d-1}, divisibility needs external fixed-point codec, no training laws.
- Portal [NEXT_ID_2]: [arXiv:2612.30931v1 "Category theory meets linear algebra: a generalization of enrichment" (Paolo Perrone, Oxford, math.CT, 14 Dec 2026)](https://arxiv.org/html/2612.30931v1) | purely theoretical category theory, no experiments, no pseudocode, zero outbound code/HF links | SOP-19 hits 3/7 pillars: architecture_silicon score 3 (recurrent_loop_state_transport, matrix_sort_hardware_crossover), pure_math_formal score 2 (formal_lean_certificate), optimization_quantization score 1 (convex_covering_packing) | Law-5 transfers: sum-over-intermediates composition with Kleene star/resolvent fixed-point identity M* = delta + M*M (discrete resolvent (1-M)G = I), infinitary sums as filtered colimits of finite partial sums (order-independent accumulators), superharmonic module value functions for outlier-free spherical training, fiber-pushforward/lumpability consistency for codec coarse-graining, conjoint dichotomy (adjoints only under injectivity for additive aggregation) | Obstructions: posetal bases only, information loss when recovering total composition law from single-path composites (bears on looped scan design), arithmetic-base rigidity confines quantitative content to modules, no S^{d-1} geometry/SIMD/training loops, no quantitative benchmarks.
- LPI-242 source receipts, SOP-19 JSON, and full transfer audit: [REPORT_W21_LPI242_ARXIV_2612_PORTALS.md](../scratch/lpi206_ml_campaign/REPORT_W21_LPI242_ARXIV_2612_PORTALS.md).
