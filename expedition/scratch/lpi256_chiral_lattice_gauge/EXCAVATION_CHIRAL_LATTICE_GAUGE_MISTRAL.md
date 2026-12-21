# LPI-256 Excavation Report: Hamiltonian Formulation of Chiral Lattice Gauge Theories

## 0. Bibliographic Record

| Field | Value |
|---|---|
| Title | Hamiltonian Formulation of Chiral Lattice Gauge Theories |
| Author | Nathaniel Craig (KITP/UCSB + OpenAI) |
| PDF creation date | 2026-12-21 (D:20261221043416Z) |
| Producer | xdvipdfmx (20260317), LaTeX with hyperref |
| Pages | 224 |
| PDF SHA-256 | `edc1017dc3439a2aac5f2e74d99513d01d2fcb70858bc2a075acf28f4df08caa` |
| Text extraction | `pdftotext -layout`, 16682 lines, 1755813 bytes |
| AI disclosure | GPT-Ada (OpenAI Voyager program) extensively assisted; main manuscript primarily human-written and AI-edited, supplement primarily AI-written and human-edited |

## 1. Section Map

### Main Letter (pages 1-7)
- Abstract and introduction: the Nielsen-Ninomiya obstruction, overlap fermions, reflection positivity problems
- Hamiltonian formulation overview: periodic SU(5) gauge fields, antiperiodic fermions, three generations of 10 + 5-bar
- Pairing the mirror fermions: Kitaev-Wen symmetric mass generation, pairing field X on S^9
- Proof of principle: exactly solvable model, entangled ground state, finite range and gauge invariance
- A practical construction: raising the mirror threshold, spacing the rotors, real-time tests
- Conclusions

### Supplemental Material (pages S1-S224)
| Section | Title | Page |
|---|---|---|
| S1 | Hamiltonian, physical states and common parameters | S3 |
| S2 | Construction and stability of the finite matter interaction | S5 |
| S3 | The threshold for mirror excitations | S24 |
| S4 | Comparison of the low-energy spectra | S79 |
| S5 | Handedness from the physical spectrum | S88 |
| S6 | Interacting doubling arguments and the sign of screening | S97 |
| S7 | Gauge anomaly cancellation and topological spectral flow | S107 |
| S8 | Gauging the Standard Model subgroup | S113 |
| S9 | Propagation and approximate microcausality | S117 |
| S10 | Simultaneous bounds on the common parameters | S139 |
| S11 | The practical Hamiltonian | S147 |
| S12 | Dynamics of the pairing field | S153 |
| S13 | Spectroscopy of the mirror fermions | S158 |
| S14 | Real-time conversion of a gauge wave | S167 |
| S15 | Scattering and recoil in the singlet sector | S197 |
| S16 | Fermion number in a gauge background with winding | S203 |
| S17 | The pairing field and the continuum limit | S211 |

## 2. Law 5 Stage A to B: Bare-Operator Distillation

### 2.1 The No-Go Theorem (Stage A: Obstruction)

**Nielsen-Ninomiya theorem (1981) and its interacting generalization (Shamir 1993, Golterman-Shamir 2024):**

On a periodic discrete manifold (lattice), any local, translation-invariant, Hermitian one-particle Hamiltonian whose dispersion has an isolated zero (a signed Weyl point) forces compensating zeros of opposite sign elsewhere in the Brillouin zone.

**Mathematical mechanism (Berry flux / first Chern number):**
- Each isolated zero of the dispersion carries a first Chern number equal to its handedness sign (+1 or -1).
- The Berry flux of occupied bands through a small sphere around the zero equals 2*pi times the Chern number.
- Stokes theorem on the punctured momentum torus forces the total flux in each symmetry sector to zero.
- Therefore: sum of chiralities over all zeros = 0. A single Weyl point is impossible.

**Interacting generalization:** The inverse retarded propagator at zero frequency, treated as a one-particle Hamiltonian, if regular throughout the Brillouin zone, forces massless partners of opposite handedness. Zeros of the propagator (singularities of the inverse) evade this conclusion by rendering the inverse singular without introducing additional particle poles. However, the net Berry flux of the Weyl poles forces the inverse propagator to be singular for any finite set of local fields that resolves both spin amplitudes of each generation.

### 2.2 The Structural Move (Stage B: Dissolution)

The paper circumvents the no-go theorem NOT by violating it but by satisfying its premises differently. The key insight: the theorem assumes the state space factorizes as a tensor product of local finite-dimensional algebras with a fixed-particle-number ground state (a single Slater determinant). The dissolution relaxes this assumption.

**Move 1: Symmetric pairing via a compact quantum rotor (Kitaev-Wen mechanism)**
- Adjoin an internal compact symmetric space S^9 subset C^5 carrying a unit-norm vector X.
- X transforms in the fundamental representation of the symmetry group.
- The orientation of X selects which pairing channel is active.
- Promote X to a quantum rotor with rotationally invariant ground state (s-wave).
- Fixing X gaps all 16 auxiliary modes at the expense of symmetry; letting X fluctuate quantum-mechanically restores the symmetry while preserving the gap.

**Move 2: Two-scale lattice split**
- Auxiliary degrees of freedom (L', R') live on a finer sublattice of spacing a/K (K=19).
- The pairing field rotors live on the coarser gauge lattice.
- Interpolation between rotor orientations at fixed pairing strength (|X| = 1 always).
- The fermions change partners in the very transition that reorients the rotor.

**Move 3: Entangled ground state via unitary conjugation**
- Start with decoupled fermions and rotors: H_0 = D_0 + delta * sum_j (1 - P_j).
- Conjugate by a unitary V that entangles them: |Psi_0> = integral [dX] |X> tensor |Omega(X)>.
- V rotates the occupied fermion states as the rotor turns, so the fermions change partners without creating excitations.
- The ground state is a superposition across different particle-number sectors.

**Move 4: Propagator zeros instead of poles**
- The inverse propagator develops zeros (singularities) rather than additional poles.
- This evades the doubled-pole conclusion of Nielsen-Ninomiya while respecting the Berry flux constraint.
- "Reader, we cannot [eliminate all zeros]" - the net Berry flux forces singularity of the inverse propagator for any finite set of local fields.

**Move 5: Anomaly inflow via spectral flow of the Dirac sea**
- Pairing breaks particle number while preserving particle parity.
- The vacuum is a superposition of states with different particle numbers.
- The Dirac sea can surrender 4 particles per generation (3 in the antisymmetric square, 1 in the conjugate fundamental) without leaving holes behind.
- Exact discrete index relation: (Delta N_10, Delta N_5bar) = (3, 1) * nu for topological charge nu.

### 2.3 Verbatim Key Equations

**Pairing Hamiltonian (Eq. 2):**
```
hpair(X) = s' F_a' X^a - T'_ab F'_a' X^{*b} - (1/8) epsilon_{abcde} T'_ab T'_cd X^e + h.c.
```
where s', T', F' are the 1, 10, 5 components of the auxiliary field R', with a,b = 1,...,5.

**Entangled ground state (Eq. 3):**
```
|Psi_0> = integral [dX] |X> tensor |Omega(X)>
```

**Ideal decoupled Hamiltonian (Eq. 4):**
```
D_ideal = V (D_0 + delta * sum_j (1 - P_j)) V^dagger
```

**Mirror threshold (Eq. 7):**
```
E_mir = sqrt(delta) * b_0 * sqrt(2v) / (a * (1+v))
```

**Rotor Hamiltonian (Eq. 11):**
```
H_rot = (2/a) * sum_j (1 - P_j)
```

**Cubic trace cancellation (Eq. S109):**
```
tr_10 Z^3 = (5-4) * sum_i u_i^3 = sum_i u_i^3
tr_5bar Z^3 = -sum_i u_i^3
```
For traceless Hermitian Z with fundamental eigenvalues u_i (sum u_i = 0), the antisymmetric square (10) has eigenvalues u_i + u_j (i < j) and the conjugate fundamental (5-bar) has eigenvalues -u_i. The cubic traces cancel exactly.

**Quadratic traces (Eq. S110):**
```
tr_10 Z^2 = 3 * sum_i u_i^2
tr_5bar Z^2 = sum_i u_i^2
```

**Index relation (Eq. S111):**
```
nu = (1/(8 pi^2)) * integral tr_5 F wedge F
(Delta N_10, Delta N_5bar) = (3, 1) * nu
```

**Full Hamiltonian (Eq. S25-S26):**
```
H = -(1/2) * sum_{l,f} e_f * Delta_{l,f} + sum_p V_G(U_p) + sum_A D_A[rho U]
```

**Gauss law (Eq. S2):**
```
Psi(kU) = D(rho k) Psi(U),  where D(rho k) = prod_j D_j(rho k_j)
```

**Commutator bound (Eq. S9):**
```
||[U_w, T]|| <= 1.442
```

**Gap bound (Eq. S10):**
```
||P_R' (A_var - i*omega)^{-1}|| <= (0.51762 + omega^2)^{-1/2}
A^2_var >= 0.1642
```

### 2.4 Structural Signature

| Property | Value |
|---|---|
| Linearity | The one-particle Hamiltonian is linear in momentum near zero; the full Hamiltonian is quadratic in creation/annihilation operators plus quartic pairing terms |
| Commutativity | Link operators at different links commute; matter operators at different sites anticommute (graded tensor product); Gauss law projections at adjacent sites commute |
| Non-abelianity | SU(5) gauge group is non-abelian; link matrices U_l are SU(5)-valued; electric fields E_l^alpha generate non-commuting rotations |
| Dimension | Finite-dimensional matter space per site (truncated rotor + finite fermion modes); infinite-dimensional link Hilbert space L^2(G^{3n^3}) |
| Sign/phase cancellation | Cubic traces: tr_10(Z^3) + tr_5bar(Z^3) = 0 (exact); Berry flux: sum of chiralities = 0 (topological); quadratic traces: tr_10(Z^2) = 3 * tr_5bar(Z^2) (3:1 ratio) |

## 3. SOP-27 Recursive Why Peeling + T1-T4 False-Bedrock Sieve

### 3.1 Recursive Why Peeling

**Why 0:** What does the paper claim?
A Hamiltonian lattice formulation of chiral gauge theories in 3+1 dimensions that evades fermion doubling.

**Why 1:** Why did prior lattice formulations fail?
The Nielsen-Ninomiya theorem proves that any local, translation-invariant, Hermitian one-particle Hamiltonian on a periodic lattice with a single isolated zero must have compensating opposite-signed zeros (doublers).

**Why 2:** Why does Nielsen-Ninomiya apply?
Because the Berry flux (first Chern number) through a small sphere around each zero equals its chirality sign, and Stokes theorem on the punctured momentum torus forces the total flux to zero in each symmetry sector.

**Why 3:** Why can't we just remove the doublers?
Because the theorem is topological: the total Chern number is a homotopy invariant. Any local deformation of the Hamiltonian preserves the total flux.

**Why 4:** What assumption does the theorem rely on?
That the state space factorizes as a tensor product of local finite-dimensional algebras, and that the ground state is a single Slater determinant (fixed particle number). The theorem treats the inverse propagator as a one-particle Hamiltonian on this factorized space.

**Why 5:** What happens if we relax the factorization assumption?
The ground state can be an entangled superposition across particle-number sectors, mediated by an auxiliary compact degree of freedom (quantum rotor on S^9) that carries the representation indices needed to make pairing terms invariant. The inverse propagator develops zeros (singularities) rather than poles, evading the doubled-pole conclusion while respecting the Berry flux constraint.

**Why 6 (bedrock):** What is the irreducible mathematical core?
The interplay of three independent mathematical structures:
(a) Topological: Berry curvature and Chern number on the momentum torus (cannot be removed by local deformations).
(b) Algebraic: Trace identities for representations of the symmetry group (cubic traces cancel, quadratic traces give the 3:1 ratio).
(c) Operator-algebraic: Non-factorizing ground state as an entangled superposition across number sectors, constructed by unitary conjugation of a decoupled Hamiltonian.

### 3.2 The 45-Year Hidden Assumption

The field assumed for 45 years (since Nielsen-Ninomiya 1981) that:
1. The Hilbert space must factorize as a tensor product of local finite-dimensional spaces.
2. The fermionic Fock space must be built from local creation/annihilation operators.
3. The vacuum must be a single Slater determinant with fixed particle number.
4. The inverse propagator must be a regular one-particle Hamiltonian.

The paper's move: relax assumption 3 (and consequently 4). The vacuum is an entangled superposition across different particle-number sectors, and the inverse propagator is allowed to be singular (have zeros) rather than regular.

### 3.3 T1-T4 False-Bedrock Sieve

| Test | Question | Verdict |
|---|---|---|
| T1 | Is the obstruction a prototype/discretization bug? | NO. Nielsen-Ninomiya is a theorem, not a bug. No discretization improvement can circumvent it within its assumptions. |
| T2 | Is it a basis/representation/Euclidean-vs-Hamiltonian swap? | PARTIAL. The Euclidean-vs-Hamiltonian swap matters (overlap fermions work in Euclidean but fail reflection positivity at finite spacing). But the core move is deeper: it changes the structure of the ground state itself. |
| T3 | Is it a dual/quotient/anomaly-inflow flip? | YES. The anomaly inflow perspective (Dirac sea spectral flow, entangled vacuum across number sectors, propagator zeros instead of poles) is the key conceptual flip. The obstruction is not removed but relocated: from pole-doubling to propagator zeros. |
| T4 | Is there a true mathematical bedrock theorem? | YES. Three independent bedrock structures: (a) Chern number / Berry flux obstruction on the momentum torus (topological invariant), (b) trace identity cancellation for anomaly freedom (algebraic invariant), (c) non-factorizing entangled ground state via unitary conjugation (operator-algebraic construction). The paper does not violate any of these; it satisfies them in a new way. |

## 4. Turn-0 7-Pillar Interposition (SOP-19)

Four runs of `portal_ingest_interpose.py` were executed with different domain-stripped primitive texts. Combined results:

| Pillar | Hit | Score | Matched Primitives | Relevant Connections |
|---|---|---|---|---|
| pure_math_formal (math0/incentre-lattices/point-charges/continuum) | YES | 7+3 | spectral_inertia_duality, collective_sheaf_game_topology, formal_lean_certificate | Chern number as discrete index, spectral inertia of one-particle Hamiltonian, Hodge Laplacian on discrete graph, exact rational trace identities, Lean 4 formalization |
| optimization_quantization (SiliQuant) | YES | 2+1 | convex_covering_packing, minimax_lp_chebyshev, zeroth_order_evolution_perturbation | Lattice discretization as covering/packing of momentum space, Chebyshev polynomial bounds for hopping truncation |
| physical_engineering (point-charges) | YES | 2+1 | physical_mechanics_field, theoretical_field_manybody_physics, kinematic_morphology_control | Hamiltonian dynamics on a lattice, degrees of freedom counting, field-theoretic many-body structure |
| architecture_silicon (HoloSphere) | YES | 3+1 | fast_transform_fourier_hadamard, recurrent_loop_state_transport | Spectral methods on the momentum torus, state-space transport under unitary conjugation |
| verification_swarm (Aletheia) | YES | 4 | eval_governance_efficiency, asymptotic_mirage_mutation_gate | Exact rational arithmetic verification, mutation testing of gap bounds, cross-mode SHA-256 identity |
| historical_heritage (Bayt al-Hikma) | YES | 2 | classical_exact_operators | Al-Kashi exact decimal arithmetic parallel, systematic verification methodology |
| bio_connectome | NO | 0 | (none) | No direct connection; the paper's mathematical structures do not map to neural/connectome primitives |

**Total: 6/7 pillars hit across all runs.**

### Concrete Law-5 Transfer Analysis

**math0 / incentre-lattices / point-charges / continuum:**
- Discrete lattice vs continuum index: The paper's index theorem (Delta N = (3,1)*nu) is a discrete analog of the continuum Atiyah-Singer index. The lattice preserves the index exactly at finite spacing.
- Sign/chirality cancellation: The cubic trace cancellation tr_10(Z^3) + tr_5bar(Z^3) = 0 is an exact algebraic identity on the finite lattice, verified by our R4 script on 12921 test cases.
- Non-abelian polarization: The SU(5) link variables and non-commuting electric fields have direct analogs in point-charges systems with non-abelian symmetry.
- Finite-graph vs continuous operators: The momentum torus is a finite graph at finite lattice spacing; the Berry flux sum-to-zero is a discrete Stokes theorem on this graph.

**LPI-255 (S65/S71 short-range vs long-range two-regime crossover):**
- The paper has two regimes: the proof-of-principle construction (extreme parameters, 10^45 sites, rigorous bounds) and the practical construction (32^3 lattice, g_0 = 0.01, numerical estimates). This is a sharp two-regime crossover analogous to LPI-255's short-range/long-range transition.
- The mirror threshold E_mir = sqrt(delta) * b_0 * sqrt(2v) / (a*(1+v)) exhibits a crossover as delta varies: small delta gives rigorous control but low threshold; large delta gives high threshold but loss of rigorous control.

**LPI-239 Tidepool (bare-metal discrete lattice/spherical dynamics):**
- The quantum rotor on S^9 is a bare-metal spherical dynamics object: a compact symmetric space with rotationally invariant ground state.
- Local vs global operator decoupling: The unitary V decouples local fermion operations from global rotor orientations, then re-entangles them.
- Exact conservation/gauge-constraint invariants on discrete meshes: Gauss law is imposed exactly at finite lattice spacing via Haar-averaged projection.

**quant / SiliQuant / HoloSphere / Bayt al-Hikma:**
- SiliQuant: The Chebyshev polynomial truncation of hopping functions (degree M ~ 8.34*10^44) is a quantization of the dispersion relation.
- HoloSphere: The spectral decomposition on the momentum torus and the FWHT-like structure of the finite Fourier transform on the lattice.
- Bayt al-Hikma: The exact rational arithmetic verification parallels Al-Kashi's exact decimal computations; the systematic bounding methodology parallels Ibn al-Haytham's verification approach.

## 5. R4-Compliant Verification

Script: `verify_lpi256_chiral_operator.py`

**Compliance:**
- Exact `int` and `fractions.Fraction` arithmetic only
- 0 floats
- 0 bare `assert` statements (uses explicit `_check` with `SystemExit`)
- 3-mode R4 parity verified: `-I -B`, `-I -O -B`, `-I -B -W error`
- Identical stdout SHA-256 across all three modes: `2f8cbbc829da73e6da872103762c6ebf5c07bf59bde87a0cd2f5ffe155bc4708`

**Identities verified (12921 checks, 0 failures):**

| ID | Identity | Source |
|---|---|---|
| A | tr_10(Z^3) = sum u_i^3, tr_5bar(Z^3) = -sum u_i^3, sum = 0 | Eq. S109 |
| B | tr_10(Z^2) = 3 * sum u_i^2, tr_5bar(Z^2) = sum u_i^2, ratio 3:1 | Eq. S110 |
| C | (Delta N_10, Delta N_5bar) = (3,1)*nu; 3-gen totals (9,3); 12 't Hooft legs | Eq. S111 |
| D | epsilon_{abcde} singlet contraction invariant under SU(5) permutation | Eq. (2) |
| E | Berry flux / Chern number sum-to-zero: 1+1D (2 zeros), 3+1D (16 zeros, 8+8-) | Nielsen-Ninomiya |
| F | Rotor s-wave projector: P^2=P, P^dagger=P, (1-P)^2=1-P, tr(P)=1 | Eq. (4) |

## 6. File Manifest

| File | SHA-256 | Description |
|---|---|---|
| hamiltonian-formulation-of-chiral-lattice-gauge-theories.pdf | `edc1017dc3439a2aac5f2e74d99513d01d2fcb70858bc2a075acf28f4df08caa` | Source PDF (224 pages) |
| paper_text.txt | (see below) | Full text extraction (16682 lines) |
| verify_lpi256_chiral_operator.py | (see below) | R4-compliant verifier |
| out_mode1.txt / out_mode2.txt / out_mode3.txt | `2f8cbbc829da73e6da872103762c6ebf5c07bf59bde87a0cd2f5ffe155bc4708` | Verifier output (identical across modes) |
