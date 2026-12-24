# Paper Outline and Claim Matrix

Companion to `PAPER_DRAFT_V1.md` and `paper.tex`. All repository citations are relative (`repo/src/...`, `astra_unlocks/...`). Provenance tags: **[V]** Verified Lean 4 · **[C]** Conditional Lean 4 · **[A]** Analytic Derivation · **[O]** Verified Obstruction. Standard axiom list for all compiled claims: `[propext, Classical.choice, Quot.sound]`, zero `sorry`.

## 1. Master Section Architecture

| Section | Content | Primary sources | Status |
|---|---|---|---|
| Abstract | Edifice, method, spine, ledger | all | drafted |
| 1. Introduction | 287 wrappers; axiom-clean ≠ true; peeling method | wrapper audit; trust taxonomy | drafted |
| 2. Dependency DAG & Trust Taxonomy | 287 wrappers + 5 probes; 69/140/78 semantic tiers; funnel DAG; braids speculative | wrapper audit; taxonomy treatise; braid treatise; adversarial audit | drafted |
| 3. Four-Arrow Core Spine | Arrow 1 diagonalisation + duality; Arrow 2 forced quadratic curvature; Arrow 3 adelic/CAT(0) lift; Arrow 4 bifurcation | seed metatheorem treatise; spine treatise; seam deep-dive | drafted |
| 4. Full-Norm Interface & Brownian–Gram | three inner products; bridge equality; Equation (A); Gram determinant; Dirichlet energy; Haar-vs-Gibbs obstruction | seam deep-dive; five-path treatise; adversarial audit | drafted; Strike 4 slot |
| 5. Effective abc Tightening & Optimality Wall | 89 → 84 → 74 → 72 → conditional 70; Legendre duality; `log₂m = D/512 + O(1)` | syzygy treatise; five-path treatise; seam deep-dive | drafted; Strikes 2, 4 slots |
| 6. Arithmetic Unlocks | syzygy master criterion; Erdős large-prime order-class; Equation (G); uniformity statements | syzygy treatise; five-path treatise | drafted; Strikes 1, 3 slots |
| 7. Cross-Domain Verdicts & Obstructions | catalytic square; multiplicativity vs SSA; Ihara/Ramanujan; beyond-quadratic | seed metatheorem treatise; adversarial audit | drafted |
| 8. Discussion & Open Horizon | five strike slots; kill gates | strike prompts | drafted; all five slots open |
| Appendix A. Provenance Ledger | 37 tagged claims with locations | this matrix §3 | drafted |

## 2. Equation and Statement Register

| Label | Statement | Location in paper | Tag |
|---|---|---|---|
| (four-point) | `d02 + d13 > max(d01 + d23, d03 + d12)` | §3, Arrow 1 | [V] |
| (curvature) | `ν(t,1) = 1 + t² + o(t²)`, `κ > 0` | §3, Arrow 2 | [V] |
| (convexity) | `δ² ≤ 32² · L · (L − d(p,q))` | §3, Arrow 2 | [V] |
| (Gaussian) | self-rate subtraction → `(s−t)²/2` | §3, Arrow 2 | [V] |
| (entropy) | `‖𝓘(Z)‖² = H(Z)` | §3, Arrow 3 | [V] |
| (bridge) | `⟪ζ(a,V), 𝓘(Y)⟫ = profileMass(a) = Σ_k ∫ Σ_i a_{ki}(μ) dμ/μ` | §4 | [V] |
| (A) | `⟨ζ_{b_s}, ζ_{b_z}⟩ = logInner(b_s,b_z) = (log q)·E(min(s,z))` | §4 | [A] |
| (Gram) | `G_{ij} = t_min(i,j)`, `det G = ∏ δ_i > 0` | §4 | [A] |
| (Dirichlet) | `vᵀG⁻¹v = Σ_i (v_i − v_{i−1})²/δ_i` | §4 | [A] |
| (Legendre) | `sup_z(qz − E(z)) = min{E[Uf] : 0≤f≤1, Ef=q}` | §5 | [A] |
| (wall) | `log₂ m = D/512 + O(1)`; `β p^m = log 2 / 512` | §5 | [A] |
| (tower-72) | `log₂ T ≤ 20·211815584·4000·6400·129·263 < 2^72` | §5 | [A] |
| (at70) | `absLogHeight₁ x ≤ 2·logRadical x + 2^(2^70)` under `Few p`, `p > 1800` | §5 | [C] |
| (sharp-84) | FLT for `n > 2^(2^84) + 6` via `⌊23n/2⌋ + 84` | §5 | [V] |
| (syz) | `Q_syz > 1 ⟺ s > 2 + R_out` | §6 | [A] |
| (order-class) | `log rad V ≤ τ(m)·√(Y log Y log 2) = o(n)` | §6 | [A] |
| (G) | `Σ{log p : p∥a^n±1, p > n^(2−η)} = n log a − o(n)` | §6 | [A] |

## 3. Exhaustive Claim-Status Table (mirrors Appendix A of the draft)

Axioms for every [V] and [C] row: `[propext, Classical.choice, Quot.sound]`; no `sorry`.

| # | Claim | Lean file : line | Axioms | Tag |
|---|---|---|---|---|
| V1 | 287 wrappers axiom-clean; no `sorry`/`axiom` | checking file (1,714 lines); statements file (3,672 lines) | standard | [V] |
| V2 | `hasNonTreeFunctional`; `HasNonTreeFunctional` def | `repo/src/New/Seed/Main.lean:116`; `repo/src/New/Seed/Tensor/Functional.lean:355` | standard | [V] |
| V3 | Cantor `+1/4 mod 1`; `exists_not_reducesVertices` | `repo/src/New/Seed/Diagonalization/NoVertexReduction.lean` | standard | [V] |
| V4 | Pratt Shellsort; `exists_passes_eq_iff` | `repo/src/Lib/Circuit/Shellsort.lean` | standard | [V] |
| V5 | `rel_of_forall_lt` | `repo/src/New/Seed/Tensor/Duality.lean:217–245` | standard | [V] |
| V6 | `exists_isCurved_isMinimal`; `curvature_pos` | `repo/src/New/Model/Geodesic/NormedPlane/Minimal.lean:86` | standard | [V] |
| V7 | `uniform_convexity` | `repo/src/New/Model/Geodesic/Convexity.lean:232–260` | standard | [V] |
| V8 | `tendsto_netRate` | `repo/src/New/Model/Gaussian/Rank/Edge.lean:325` | standard | [V] |
| V9 | `AdelicModel.nonempty` | `repo/src/New/Model/Adelic/Main.lean:83` | standard | [V] |
| V10 | `CatZeroCone`; `inner_add_inner_le` | `repo/src/Lib/CatZero/Basic.lean:70,89` | standard | [V] |
| V11 | `Discrete.Uniform.norm_info_sq` | `repo/src/New/ModP/Family/Entropy.lean:91` | standard | [V] |
| V12 | `logInner`; `digitPoint`; `HasFullNorm` | `repo/src/New/ModP/DigitProfile/Integral.lean:35`; `repo/src/New/Lift/DigitPoint/Basic.lean:69`; `repo/src/New/Lift/DigitPoint/DigitFiltration.lean:328` | standard | [V] |
| V13 | `HasFullNorm.inner_digitPoint_info` | `repo/src/New/Lift/DigitPoint/Basic.lean:279` | standard | [V] |
| V14 | `catalytic_square_obstruction`; `tight_catalytic_iff` | `astra_unlocks/SeedCatalytic.lean` | standard | [V] |
| V15 | `finite_power_tight_moves` | `astra_unlocks/PQ07TightMoves.lean` | standard | [V] |
| V16 | `fermat_last_theorem_sharp` | `astra_unlocks/FermatSharp.lean` | standard | [V] |
| C1 | `at70` + `window_gram` stack, under `Few p` (`p > 1800`) | conditional unlock file | standard | [C] |
| C2 | `factorial_of_abc` under `AbcConjecture` | `astra_unlocks/Erdos977FromAbc.lean` | standard | [C] |
| C3 | powerful-values under `AbcConjecture` | `astra_unlocks/Erdos936FromAbc.lean` | standard | [C] |
| C4 | `beal_conjecture.variants.finite_of_abc` | `astra_unlocks/BealOfABC.lean` | standard | [C] |
| A1 | Equation (A), exact under quantifiers | paper §4; core stack checked | — | [A] |
| A2 | Gram determinant and Dirichlet inverse form | paper §4 | — | [A] |
| A3 | Gibbs–Legendre duality | paper §5 | — | [A] |
| A4 | Optimality wall; 512 fixed point | paper §5 | — | [A] |
| A5 | stages 74, 72 (parameters `m=128, D=5632, r=6400`) | paper §5 | — | [A] |
| A6 | syzygy master criterion; 8 unified applications; new syzygies | paper §6 | — | [A] |
| A7 | order-class refinement; Equation (G) | paper §6 | — | [A] |
| A8 | `four_uniform`; `factorial_three_high`; `many_uniform`; `nf_power_ratios` | paper §§6, 8 | — | [A] |
| A9 | explicit unconditional height bounds (Beal, Fermat–Catalan, named problems) | paper §5 | — | [A] |
| O1 | Haar `dμ/μ` vs discrete Boltzmann–Gibbs | paper §4 | — | [O] |
| O2 | `map_add_eq_mul'` vs SSA; no functional→entropy morphism | paper §7 | — | [O] |
| O3 | crossing witness vs noncrossing monotonicity | paper §7 | — | [O] |
| O4 | four-point inequality used in exactly one file; no k-corner uncrossing | paper §3 | — | [O] |
| O5 | `|t|^p`, `p ≠ 2`, fails quadratic expansion | paper §3 | — | [O] |
| O6 | Ihara/Ramanujan missing Galois/Frobenius/product-formula inputs | paper §7 | — | [O] |
| O7 | consecutiveness `Q = 1` at squares; Pell exponent-two obstruction | paper §6 | — | [O] |
| O8 | only first non-vanishing order accessible | paper §7 | — | [O] |

Supplementary compiled artefacts cited in the corpus but not claimed as paper theorems: `astra_unlocks/Erdos936Unconditional.lean`, `astra_unlocks/FCBridge.lean`; a pilot check of the sparse-overlap bound with the three standard axioms is recorded in the corpus notes (full formalisation is Strike 3).

## 4. Reserved Slots for the Five Parallel Strikes

| Strike | Target | Slot in paper | Current state |
|---|---|---|---|
| 1 | Erdős large-prime `#977` and Equation (G): filtered order product, multiplicity lemma, then conditional (G) | §6, rows A7; equation (G) | compiling; claims remain [A] until receipt |
| 2 | `at70` unconditional attempt | §5, row C1 | compiling; claim remains [C] until receipt |
| 3 | `sparse_overlap`, `four_uniform`, `factorial_three_high` via many-terms machinery | §6, row A8; §8 | compiling; claims remain [A] until receipt |
| 4 | Brownian–Gram Dirichlet-energy Lean proof; Gaussian GHZ/SSA peel | §4, rows A1–A2; §7 SSA seam | compiling; claims remain [A] until receipt |
| 5 | Meta-primitives / puzzle-artwork synthesis | §8 reflective account | compiling; no formal claim attached |

Rule for updates: when a strike receipt lands, move the corresponding row's tag ([A] → [V], or [C] → [V] for Strike 2), update the counts in Appendix A and in `SUMMARY_PAPER_V1.md`, and replace the slot note in §8.
