[← Back to Repository Overview](../README.md) · Previous: [← Paper I](../01_spectral_gradient_mechanics/) · Next: [Paper III — Dynamical Fields →](../03_dynamical_fields/)

# Paper II: Quaternionic Reformulation of the Dirac Equation

### *Deriving force laws from a quaternionic reformulation of the Dirac equation*

| Dimension | Scope |
| :--- | :--- |
| **Editions** | Full Reference (94 pp.) · Medium Journal Edition (17 pp.) · 4-Page PRL Summary |
| **Python Verification** | **[`verification/sgm_wavefn_check.py`](verification/sgm_wavefn_check.py)** — **`1,682 / 1,682`** passing SymPy/NumPy/SciPy checks across 402 blocks + spectral testbench [`verification/worked_example.py`](verification/worked_example.py) ([reproduction guide](verification/README.md)) |
| **Lean 4 Formalization** | **[`lean/`](lean/)** (`SGMPaper2`: 6 exclusive modules, **44** public proofs) + shared **[`../common/lean/`](../common/lean/)** (`PhysicsCommon`: 7 modules used by Paper II) — sorry-free, standard axioms only |
| **Bibliography** | [`references-sgm-wavefn.bib`](references-sgm-wavefn.bib) (self-contained, 127 verified citations) |

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (94 pp.)</th>
      <th width="33%" align="center">Medium Paper (17 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="sgm_wavefn_full.pdf"><img src="sgm_wavefn_full_thumb.png" alt="Quaternionic Dirac Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="sgm_wavefn_medium.pdf"><img src="sgm_wavefn_medium_thumb.png" alt="Quaternionic Dirac Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="sgm_wavefn_short.pdf"><img src="sgm_wavefn_short_thumb.png" alt="Quaternionic Dirac Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="sgm_wavefn_full.pdf"><strong>PDF</strong></a> · <a href="sgm_wavefn_full.tex">LaTeX</a><br><code>sgm_wavefn_full.pdf</code></td>
      <td width="33%" align="center"><a href="sgm_wavefn_medium.pdf"><strong>PDF</strong></a> · <a href="sgm_wavefn_medium.tex">LaTeX</a><br><code>sgm_wavefn_medium.pdf</code></td>
      <td width="33%" align="center"><a href="sgm_wavefn_short.pdf"><strong>PDF</strong></a> · <a href="sgm_wavefn_short.tex">LaTeX</a><br><code>sgm_wavefn_short.pdf</code></td>
    </tr>
  </tbody>
</table>

---

## Overview

Separating positive-energy particle states from antiparticle states in the curved-spacetime Dirac equation normally relies on formal Foldy–Wouthuysen expansions that diverge in strong fields and obscure why spacetime rotations commute with internal gauge phases. **Paper II** reformulates the minimally coupled curved-spacetime Dirac equation—under simultaneous electromagnetic, Lorentz-scalar, and stationary gravitational fields—over the associative real quaternions ($`\mathbb{H}`$).

This formulation collapses the Dirac dynamics into a single second-order quaternionic wave equation, yields an exact non-perturbative positive-frequency operator deriving [Paper I](../01_spectral_gradient_mechanics/)'s gravitational rest-frequency dilation directly from Dirac theory, and establishes why continuous unitary time evolution uniquely requires quaternionic associativity. External spacetime and gauge fields remain prescribed backgrounds here and are derived dynamically in [Paper III](../03_dynamical_fields/).

---

## Significant Findings

- **Left–right separation of spacetime and gauge actions:** Representing each two-component chiral spinor as a real quaternion uses associativity to separate left-acting spacetime rotations, spin, and gravity from commuting right-acting phase and gauge couplings ($`\mathrm{U}(1)_\text{em}`$ and $`\mathrm{SU}(3)_c`$ color). In the same framework, all four flat-space Maxwell equations compress into a single biquaternionic wave equation, and charge conjugation yields the exact curved Majorana equation.
- **Exact non-perturbative particle–antiparticle decoupling:** Solving an exact operator Riccati equation establishes a unique, self-adjoint positive-frequency operator across the $`2mc^2`$ spectral gap—valid for both bounded and unbounded momentum operators—eliminating formal series divergences. In the classical limit ($`\hbar \to 0`$), this directly derives Paper I's static rest-frequency dilation $`\hbar\omega = V + mc^2\alpha`$ to all orders in $`1/c^2`$.
- **Convergent catalog of all nineteen non-nuclear forces:** Expanding the decoupled frequency operator in $`1/c^2`$ produces a convergent, pole-free catalog covering all nineteen classical and relativistic forces and spin precessions outside the nuclear interactions (plus the non-Abelian Wong color force). A single dressed operator product simultaneously generates Darwin, Pauli, Thomas ($`\tfrac{1}{2}`$), nuclear scalar, and Fokker–de Sitter geodetic ($`\gamma_\text{PPN} + \tfrac{1}{2}`$) couplings, reproducing Gravity Probe B geodetic precession across both isotropic and flat Painlevé–Gullstrand slices as well as the exact $`j`$-only hydrogen fine structure.
- **All-speeds spin precession and four exact $`O(\hbar^2)`$ quantization theorems:** Semiclassical analysis yields a unified all-speeds spin precession law (encompassing Thomas–BMT and relativistic gravitational precession) and four rigorous one-to-one $`O(\hbar^2)`$ relativistic Bohr–Sommerfeld quantization theorems across inhomogeneous magnetic, electric, crossed, and static 1D gravitational fields—with exact zero-remainder spectra for uniform and hyperbolic-tangent magnetic profiles.
- **Nonperturbative Dirac/Wolff regime benchmarks in Bismuth and strained graphene:** The $`1/c^2`$ Pauli expansion breaks down whenever $`B > m^2c^2/(2q\hbar)`$—at $`2.2\times 10^9\,\mathrm{T}`$ for free electrons, but at just $`0.30\,\mathrm{T}`$ for Bismuth $`L`$-point carriers—providing direct solid-state benchmarks of exact nonperturbative Dirac–Landau levels versus truncated $`1/c^2`$ expansions. In gapped 2D Dirac materials with spatially varying Fermi velocity, operator ordering yields an $`O(\hbar)`$ level shift on closed orbits relative to naive square-root quantization.
- **Hurwitz uniqueness of quaternions for continuous time:** Among the normed division algebras ($`\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}`$), requiring both spin non-commutativity and associative unitary time evolution uniquely selects the quaternions $`\mathbb{H}`$. Over the non-associative octonions $`\mathbb{O}`$, no commuting complex phase exists and the 7D Dirac operator is strictly elliptic with no light cones—explaining why spacetime dynamics inhabits $`\mathbb{H}`$ while octonions organize internal symmetry in [Papers V–VI](../05_particle_theory/).
- **Unitary optical-gravity evolution and horizon decoupling floor:** Curved Dirac, curved optical-gravity Maxwell, and Schrödinger dynamics all generate strongly continuous unitary time-evolution groups on general anisotropic spatial metrics with causal wavefront speed $`c`$. Near an event horizon, the coordinate Zitterbewegung frequency slows linearly with the lapse down to the Tolman–Unruh temperature where single-particle decoupling gives way to pair creation.

---

## Resolved long-standing questions

- **Why spacetime spin rotations commute with internal gauge phases** *(Unconditional; Lean 4 verified)*: Quaternionic associativity, $`(q\cdot\psi)\cdot g = q\cdot(\psi\cdot g)`$, automatically separates left-acting spacetime rotations and gravity from right-acting internal gauge phases without extra postulates.
- **Why continuous unitary time evolution requires quaternions ($`\mathbb{H}`$) rather than octonions ($`\mathbb{O}`$)** *(Unconditional among Hurwitz algebras; Lean 4 verified)*: Strongly continuous unitary time evolution via Stone's theorem requires an associative division algebra supplying a commuting complex structure; over non-associative octonions, the left commutant collapses to scalars, Jacobi closure fails, and the 7D Dirac operator is strictly elliptic with no light cones.
- **Strong-field divergence of Foldy–Wouthuysen expansions** *(Unconditional; Lean 4 verified)*: Exact operator Riccati decoupling across the $`2mc^2`$ spectral gap proves unique non-perturbative particle–antiparticle separation even for unbounded momentum operators, eliminating formal $`1/c^2`$ series failure and exposing a tabletop non-perturbative regime in Bismuth above $`0.30\,\mathrm{T}`$.
- **Origin of the Thomas $`\tfrac{1}{2}`$ factor, electric-only Darwin Weyl symbol, and geodetic precession on flat Painlevé–Gullstrand slices** *(Unconditional; Lean 4 verified operator/coefficient core in `CInverseSeries.lean` + full 19-force expansion in `sgm_wavefn_check.py`)*: A single dressed operator product generates Darwin, Thomas, nuclear scalar, and Fokker–de Sitter couplings simultaneously, showing why spatially flat Painlevé–Gullstrand coordinates still reproduce full GR geodetic precession (through symmetric shift strain) and why gravitational, curvature, and scalar Darwin terms cancel identically in the $`O(c^{-2})`$ Weyl symbol.
- **Exact correspondence between Bohr–Sommerfeld quantization and relativistic Dirac spectra, and the horizon Zitterbewegung floor** *(Unconditional for stated 1D classes; Lean 4 verified two-way transfer framework in `LevelTheorems.lean` taking Olver's uniform Airy matching as an explicit typed hypothesis structure, plus horizon gap in `CurvedKinematics.lean`)*: Four exact two-way $`O(\hbar^2)`$ theorems guarantee one-to-one level matching with zero missing or doubled states, while near an event horizon the slowed Zitterbewegung frequency meets the Tolman–Unruh temperature where single-particle decoupling gives way to pair creation.

---

## Nonperturbative Dirac/Wolff regime benchmarks and experimental tests

- **Nonperturbative Dirac–Landau regime in Bismuth ($`B_c = 0.30\,\mathrm{T}`$):** Benchmarks exact nonperturbative Dirac/Wolff quantization against truncated $`1/c^2`$ Pauli expansions (which fail whenever $`B > m^2 c^2/(2q\hbar)`$: $`2.2\times 10^9\,\mathrm{T}`$ for free electrons, dropping to $`0.30\,\mathrm{T}`$ in Bismuth $`L`$-point carriers with $`\Delta_\text{gap} = 7\,\mathrm{meV}`$, $`m_c = 0.01 m_e`$), illustrating the established relativistic Dirac–Landau crossover rather than new beyond-Dirac physics.
- **Strained gapped-graphene & static-gravity $`O(\hbar)`$ commutator shift:** Benchmarks the exact leading discrepancy $`E_\text{root} - E_\text{full} = -s\hbar\Theta_W/(2T) + O(\hbar^2)`$ between full Dirac quantization and naive square-root quantization in gapped 2D Dirac materials with spatially varying Fermi velocity $`v_\text{F}(x) = c/W(x)`$.
- **Geodetic & fine-structure precision:** Reproduces Gravity Probe B geodetic precession ($`6{,}601.8 \pm 18.3`$ vs. GR $`6{,}606.1\,\mathrm{mas/yr}`$) across both isotropic and flat Painlevé–Gullstrand slices, plus the exact $`j`$-only hydrogen fine-structure spectrum and electric-only Darwin Weyl symbol.

---

## Symbolic & Numerical Verification Suite

Every displayed equation, operator identity, asymptotic bound, and spectral theorem in [`sgm_wavefn_full.tex`](sgm_wavefn_full.tex) is verified in manuscript order with mandatory negative-control mutants, paired with an independent numerical Fourier-grid spectral diagonalization testbench:

| Script / Audit | Size | Checks | Coverage |
| :--- | ---: | ---: | :--- |
| [`verification/sgm_wavefn_check.py`](verification/sgm_wavefn_check.py) | 11,412 lines / 402 blocks | **1,682 / 1,682** | [`sgm_wavefn_full.tex`](sgm_wavefn_full.tex) in manuscript order: quaternionic Weyl/Dirac & Maxwell biquaternions, Riccati/Eriksen decoupling, unbounded Lyapunov gap, $`c^{-2}`$ operators, WKB & Bohr–Sommerfeld Theorems 1–4, Fano octonion obstructions, and horizon Zitterbewegung limits. |
| [`verification/worked_example.py`](verification/worked_example.py) | 296 lines | Spectral bench | Fourier-grid diagonalization testbench for Paper II Theorems 1, 2, and 4 across inhomogeneous magnetic, electric, and curved static gravitational profiles. |
| [`../common/verification/dag_check.py`](../common/verification/dag_check.py) | 561 lines | 402 blocks + 3 editions | Verifies manuscript-order alignment & acyclic backward `Derived from` DAG on `sgm_wavefn_full.tex` + `sgm_wavefn_check.py`, plus `\label`/`\ref` checks on `sgm_wavefn_medium.tex` and `sgm_wavefn_short.tex` (`0` violations). |

---

## Lean 4 Formalization (`SGMPaper2` + `PhysicsCommon`)

Paper II's formalization compiles on `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) with `0` errors, `0` `sorry`s, and `0` custom axioms (`propext`, `Classical.choice`, `Quot.sound` only). External classical-analysis inputs (such as Olver's uniform Airy matching in the Bohr–Sommerfeld assembly) are never declared as global axioms; they are passed explicitly as typed hypothesis structures (`MonotoneScalarMatchingData` in [`lean/SGM/Semiclassical/LevelTheorems.lean`](lean/SGM/Semiclassical/LevelTheorems.lean)) so every assumption remains visible in each theorem's signature.

Package [`lean/`](lean/) (`SGMPaper2`) contains Paper II's **6 exclusive modules** (`2,401` leaf lines, **44** public proofs) and depends on shared [`../common/lean/`](../common/lean/) (`PhysicsCommon`, 7 modules co-used with Papers I, III, and V):

| Module | Lines | Proofs | Core Theorems Formalized |
| :--- | ---: | ---: | :--- |
| [`lean/SGM/Differential/AbstractDerivations.lean`](lean/SGM/Differential/AbstractDerivations.lean) | 116 | 3 pub | `operator_jacobi`, `deriv_right_fe3_commutator`, `four_by_four_operator_table` |
| [`lean/SGM/Operators/RiccatiDecoupling.lean`](lean/SGM/Operators/RiccatiDecoupling.lean) | 623 | 12 pub | `riccatiMap_norm_le`, `riccatiMap_lipschitz`, `riccati_exists_unique_fixed_point`, `eriksen_block_decoupling` (full 2×2 matrix unitarity, diagonal & off-diagonal identities), `eriksen_real_part_lower_bound`, `unbounded_P_lyapunov_coercivity`, `unbounded_P_spectral_gap`, `unbounded_P_graph_contraction` |
| [`lean/SGM/Semiclassical/WKBPrecession.lean`](lean/SGM/Semiclassical/WKBPrecession.lean) | 280 | 9 pub | `wkb_square_terminates_hbar2`, `quasimode_spectral_distance_sq`, `lem_grav_spin_identities`, `crossed_field_ellipse_and_spin_angle`, `crossed_tanh_shape_invariance`, `crossed_tanh_zero_remainder`, `crossed_tanh_termination_positivity` |
| [`lean/SGM/Semiclassical/ActionAndLabels.lean`](lean/SGM/Semiclassical/ActionAndLabels.lean) | 602 | 10 pub | `lem_levels_action_one_to_one`, `mod_pi_unique_continuous_rep`, `lem_phase_action`, `continuous_int_valued_const_on_Icc`, `lem_labels_part_b`, `lem_labels_part_c`, `lem_monotone_quadratic_bound` |
| [`lean/SGM/Semiclassical/SturmComparison.lean`](lean/SGM/Semiclassical/SturmComparison.lean) | 182 | 4 pub | `prufer_angle_ode`, `sturm_comparison_source_positivity`, `riccati_tail_band_invariance`, `wronskian_vanish_iff_angle_diff` |
| [`lean/SGM/Semiclassical/LevelTheorems.lean`](lean/SGM/Semiclassical/LevelTheorems.lean) | 598 | 6 pub | `crossed_field_boost_congruence`, `hellmann_feynman_strict_negativity`, `strictly_neg_deriv_at_zeros_at_most_one_zero`, `thm_levels_crossed_one_to_one` (full two-way `def:two_way`), `grav_unweighted_weyl_form_identity` (full kernel bijection), `thm_levels_monotone_one_to_one` (full two-way `def:two_way`) |
| *Shared via [`../common/lean/`](../common/lean/) (`PhysicsCommon`)* | 2,340 | 146 pub | `QuaternionSpinor` (25), `BimoduleOctonions` (79), `WeylUniqueness` (6), `MaxwellBiquat` (8), `CurvedKinematics` (15), `WeightedHilbert` (5), `CInverseSeries` (8) — see [`../common/README.md`](../common/README.md) |

**Certificate scope:** Paper II's Lean proofs (`SGMPaper2`) establish exact symbolic/operator-theoretic bounds (`unbounded_P_spectral_gap`, `eriksen_real_part_lower_bound`, `lem_monotone_quadratic_bound`, `W_binomial_ball_bound`, and two-way Bohr–Sommerfeld transfer) with zero floating-point reliance, paired with the independent Fourier-grid numerical spectral diagonalization bench ([`verification/worked_example.py`](verification/worked_example.py)) and 1,682-check symbolic/mutant suite ([`verification/sgm_wavefn_check.py`](verification/sgm_wavefn_check.py)).

---

## Reproducing Checks & Building from Source

For exact commands to run the 1,682-check Python suite, Fourier spectral testbench, DAG audits across all three editions, Lean 4 build & kernel axiom audit, and LaTeX PDF compilation, see **[`verification/README.md`](verification/README.md)**.
