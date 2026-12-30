[← Back to Repository Overview](../README.md) · Next: [Paper II — Quaternionic Dirac →](../02_quaternionic_dirac/)

# Paper I: Spectral Gradient Mechanics

### *Force as the gradient of wave function frequency, and time dilation as the origin of gravity and inertia*

| Dimension | Scope |
| :--- | :--- |
| **Editions** | Full Reference (85 pp.) · Medium Journal Edition (19 pp.) · 4-Page PRL Summary |
| **Python Verification** | **[`verification/sgm_check.py`](verification/sgm_check.py)** — **`1,026 / 1,026`** passing SymPy/NumPy/SciPy checks across 203 blocks with negative-control mutants ([reproduction guide](verification/README.md)) |
| **Lean 4 Formalization** | **[`lean/`](lean/)** (`SGMPaper1`: 2 exclusive modules, **13** proofs: 12 public + 1 private) + shared **[`../common/lean/`](../common/lean/)** (`PhysicsCommon`: 5 modules used by Paper I) — sorry-free, standard axioms only |
| **Bibliography** | [`references-sgm.bib`](references-sgm.bib) (self-contained, 203 verified citations) |

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (85 pp.)</th>
      <th width="33%" align="center">Medium Paper (19 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="sgm_full.pdf"><img src="sgm_full_thumb.png" alt="SGM Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="sgm_medium.pdf"><img src="sgm_medium_thumb.png" alt="SGM Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="sgm_short.pdf"><img src="sgm_short_thumb.png" alt="SGM Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="sgm_full.pdf"><strong>PDF</strong></a> · <a href="sgm_full.tex">LaTeX</a><br><code>sgm_full.pdf</code></td>
      <td width="33%" align="center"><a href="sgm_medium.pdf"><strong>PDF</strong></a> · <a href="sgm_medium.tex">LaTeX</a><br><code>sgm_medium.pdf</code></td>
      <td width="33%" align="center"><a href="sgm_short.pdf"><strong>PDF</strong></a> · <a href="sgm_short.tex">LaTeX</a><br><code>sgm_short.pdf</code></td>
    </tr>
  </tbody>
</table>

---

## Overview

Nonrelativistic quantum mechanics discards a particle's rest-mass oscillation frequency $`\omega_0 = mc^2/\hbar`$ as an unobservable constant, whereas general relativity makes local clock rates vary with position through the lapse $`\alpha(\mathbf{x}) = d\tau/dt`$. **Paper I** shows that promoting $`\omega_0\alpha(\mathbf{x})`$ to a spatially varying wave-frequency field unifies classical mechanics, electromagnetism, inertia, and gravity under a single frequency-gradient law:

$$
\mathbf{F} = -\hbar\,\nabla\omega\big|_{\mathbf{p}}
$$

On a prescribed spacetime metric under local position invariance (universal proper-time coupling), both gravitational attraction and inertial reaction emerge from the same clock-rate gradient ($`-mc^2\nabla\alpha`$), explaining weak equivalence ($`m_g = m_i`$) directly from quantum phase. Spatial curvature ($`W`$) supplies half of weak-field light deflection and $`\tfrac{2}{3}`$ of geodetic precession; local position invariance and the field equations that determine the metric from matter are treated as external inputs here and derived in [Paper II](../02_quaternionic_dirac/) and [Paper III](../03_dynamical_fields/).

---

## Significant Findings

- **One universal force law:** Four independent frameworks—Hamiltonian mechanics, eikonal ray optics, Lagrangian mechanics, and Ehrenfest's theorem—all yield $`\mathbf{F} = -\hbar\nabla\omega|_{\mathbf{p}}`$, together with its relativistic four-vector and rotational counterparts.
- **Gravity and inertia share a single time-dilation origin ($`m_g = m_i`$):** Under local position invariance on a prescribed static metric, $`\mathbf{F}_\text{grav} = -mc^2\nabla\alpha`$ reproduces Newtonian gravity and the exact strong-field Schwarzschild proper weight without invoking the geodesic equation. In a uniformly accelerating Rindler frame, the same gradient yields the inertial force $`\mathbf{F}_\text{in} = -m\mathbf{a}`$ with the identical rest-frequency prefactor, making universal free fall an identity; gravity and inertia separate only at second order through tidal curvature.
- **Exact cancellation of $`\hbar`$ and absence of a gravitational action constant:** Because rest frequency scales as $`1/\hbar`$ while momentum scales as $`\hbar`$, Planck's constant cancels identically from $`-mc^2\nabla\alpha`$. Dimensional analysis further shows that no combination of $`G`$ and $`c`$ alone carries the dimensions of action (a dimensional property shared by $`\{c, \varepsilon_0\}`$ in classical electrodynamics), explaining why classical gravitational acceleration is independent of $`\hbar`$ rather than barring gravity from being quantized.
- **Catalog of nineteen non-nuclear forces and single-equation Maxwell:** Combined with the curved-spacetime Dirac frequency operator derived in [Paper II](../02_quaternionic_dirac/), the law organizes all nineteen classical and relativistic forces and spin precessions outside the nuclear interactions into three coupling classes (geometric, gauge-additive, and Lorentz-scalar), while compressing all four Maxwell equations into a single biquaternionic wave equation.
- **Gravitational optics and experimental benchmarks:** Massless wave refraction reproduces full general-relativistic light deflection (with time dilation $`\alpha`$ and spatial curvature $`W`$ each supplying half), Shapiro time delay, gravitational-wave tidal forcing, and constant vacuum impedance with zero classical birefringence. The frequency-gradient framework quantitatively reproduces neutron and atom interferometry, millimeter-scale optical-clock redshift, Aharonov–Bohm holonomy versus Sagnac rotation, and Gravity Probe B / LAGEOS frame dragging.
- **Unitary gravitational entanglement without virtual gravitons:** Static and first post-Newtonian pairwise gravity act unitarily on multi-particle configuration space without introducing virtual graviton states, generating Bose–Marletto–Vedral (BMV) entanglement with reduced single-mass purity $`\mathrm{tr}(\hat{\rho}_1^2) = 1 - \frac{1}{2}\sin^2(\Delta\theta_\text{grav}/2)`$ while reproducing Bekenstein-to-black-hole horizon entropy saturation.
- **Exclusion of deterministic nonlinear mean-field gravity:** Sourcing gravity from quantum expectation values—whether statically (Schrödinger–Newton) or radiatively—breaks linear quantum evolution, drives non-orthogonal states to exact orthogonality in finite time, and permits superluminal Bell signaling. Propagating gravitational waves therefore require either quantized modes or linear stochastic dynamics (analyzed in [Paper III](../03_dynamical_fields/)).
- **Operational localization bounds and declared external inputs:** Finite-support truncation of a wave function alters any single-instant measurement probability by at most $`\sqrt{P_\text{tail}}`$. The gravitational field equations fixing the metric, Newton's constant $`G`$, local position invariance, inhomogeneous electromagnetic source laws, and dynamical gravitational radiation are explicit external inputs closed in [Papers II–III](../03_dynamical_fields/).

---

## Resolved long-standing questions

- **Why gravitational mass equals inertial mass ($`m_g = m_i`$) and free fall is universal** *(Unconditional on a prescribed metric under local position invariance; Lean 4 verified algebraic/analytic core in `CurvedKinematics.lean`)*: Both static gravitational attraction and Rindler inertial reaction arise from the exact same spatial gradient of the time-dilated rest frequency ($`-mc^2\nabla\alpha`$) with the identical rest-frequency prefactor $`\omega_0 = mc^2/\hbar`$, making universal free fall an identity at first order while distinguishing curved gravity from acceleration via second-order tidal curvature (taking local position invariance and the metric field equations as external inputs; spatial curvature $`W`$ supplies half of weak-field light deflection and $`\tfrac{2}{3}`$ of geodetic precession).
- **Why classical gravity is independent of $`\hbar`$ despite arising from quantum phase** *(Unconditional; Lean 4 verified in `Dimensions.lean`)*: Rest frequency scales as $`1/\hbar`$ while canonical momentum scales as $`\hbar`$, so $`\hbar`$ cancels identically from $`-mc^2\nabla\alpha`$; dimensional analysis further proves that no combination of $`G`$ and $`c`$ alone carries the dimensions of action (a dimensional property shared by $`\{c, \varepsilon_0\}`$ in classical electrodynamics).
- **How gravity can entangle superposed masses (BMV) without virtual gravitons** *(Under configuration-space static/1PN pair gravity; Lean 4 verified partial-trace purity and horizon-saturation algebra in `CurvedKinematics.lean`)*: Static and first post-Newtonian pairwise potentials act unitarily on multi-particle configuration space without introducing virtual graviton states, generating coherent Bose–Marletto–Vedral entanglement while matching Bekenstein-to-black-hole horizon entropy saturation.
- **Semiclassical mean-field gravity and superluminal signaling paradox (Schrödinger–Newton & radiative)** *(Unconditional; Lean 4 verified nonlinear two-site `HasDerivAt` ODE solution, finite-time orthogonalization, and radiative power-bias algebra in `CurvedKinematics.lean`)*: Sourcing gravity deterministically from quantum expectation values—whether statically or via radiative quadrupoles—drives initially non-orthogonal states to exact orthogonality in finite time and enables superluminal Bell signaling, deductively excluding nonlinear mean-field gravity.
- **Unbounded wave-function tails and local measurement bounds** *(Unconditional; Lean 4 verified in `TraceDistance.lean`)*: Proves that truncating an unbounded wave function to a finite core alters any single-instant measurement probability by at most $`\sqrt{P_\text{tail}}`$ (and tail phase perturbations by at most $`2\sqrt{P_\text{tail}}`$).
- **Aharonov–Bohm zero-force holonomy vs. rotational Sagnac phase** *(Unconditional; Python verified in `sgm_check.py`)*: Separates flat-connection electromagnetic holonomy (zero local force or arrival-time shift) from gravitomagnetic Sagnac rotation (nonzero Coriolis curl $`\mathbf{B}_g = 2\boldsymbol{\Omega}`$), and distinguishes additive $`q\mathbf{A}`$ holonomy from multiplicative gravitational redshift shifts ($`\omega_0\alpha`$).

---

## Falsifiable hypotheses and proposed lab tests

- **BMV entanglement & mean-field exclusions:** Screened superposition interferometry separates unitary configuration-space pair gravity ($`\mathrm{tr}(\hat{\rho}_1(\tau)^2) = 1 - \frac{1}{2}\sin^2(\Delta\theta_\text{grav}/2)`$, $`S_\text{CHSH} \le 2\sqrt{2}`$, **falsifiable by a calibrated coherent BMV null**) from strictly classical–quantum gravity (zero BMV entanglement) and deterministic nonlinear mean-field gravity (excluded via finite-time orthogonalization and superluminal Bell signaling).
- **Weak Equivalence Principle & virial binding-energy universality:** Under local position invariance, predicts exact $`m_g = m_i`$ for matter, antimatter, and electrostatically bound composites (consistent with MICROSCOPE $`10^{-15}`$ and ALPHA-g; **falsifiable by any composition- or binding-energy-dependent WEP violation**, with nuclear QCD clock extensions analyzed in [Papers III–V](../05_particle_theory/)).
- **Interferometric & gravitomagnetic phase benchmarks:** Reproduces COW neutron interferometry, Peters–Chung–Chu Cs fountain ($`3\times 10^{-9}`$), Dobkowski $`^{87}\text{Rb}`$ cubic $`T_\text{fall}^3`$ phase, Bothwell $`1\,\mathrm{mm}`$ optical-clock redshift, Aharonov–Bohm zero arrival-time shift vs. Sagnac rotation, LAGEOS, and Gravity Probe B frame dragging.

---

## Symbolic & Numerical Verification Suite

Every displayed equation, numerical estimate, and supplement in [`sgm_full.tex`](sgm_full.tex) is verified in manuscript order with mandatory negative-control mutants (`mutant` / `numutant` deliberately corrupt a sign, coefficient, or factor and fail the suite unless caught):

| Script / Audit | Size | Checks | Coverage |
| :--- | ---: | ---: | :--- |
| [`verification/sgm_check.py`](verification/sgm_check.py) | 6,621 lines / 203 blocks | **1,026 / 1,026** | [`sgm_full.tex`](sgm_full.tex) in manuscript order: four force routes, trace distance, strong-field Schwarzschild triad, CODATA/experimental benchmarks, Compton–Planck ratios, BMV purity, SN & radiative mean-field exclusions, 1PN EIH operator, and Supplements S1–S8. |
| [`../common/verification/dag_check.py`](../common/verification/dag_check.py) | 561 lines | 203 blocks + 3 editions | Verifies manuscript-order alignment & acyclic backward `Derived from` DAG on `sgm_full.tex` + `sgm_check.py`, plus `\label`/`\ref` checks on `sgm_medium.tex` and `sgm_short.tex` (`0` violations). |

---

## Lean 4 Formalization (`SGMPaper1` + `PhysicsCommon`)

Paper I's formalization compiles on `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) with `0` errors, `0` `sorry`s, and `0` custom axioms (`propext`, `Classical.choice`, `Quot.sound` only). Package [`lean/`](lean/) (`SGMPaper1`) contains Paper I's **2 exclusive modules** (`498` leaf lines, **12** public + **1** private = **13** proofs) and depends on shared [`../common/lean/`](../common/lean/) (`PhysicsCommon`, which holds the 5 shared modules co-used with Papers II–V):

| Module | Lines | Proofs | Core Theorems Formalized |
| :--- | ---: | ---: | :--- |
| [`lean/SGM/Basic/TraceDistance.lean`](lean/SGM/Basic/TraceDistance.lean) | 339 | 3 pub + 1 priv | `tail_phase_trace_distance`, `box_truncation_trace_distance` ($`d_\text{tr} = \sqrt{P_\text{tail}}`$), `pure_state_measurement_prob_diff_le_trace_distance` |
| [`lean/SGM/Basic/PhaseSpace.lean`](lean/SGM/Basic/PhaseSpace.lean) | 159 | 9 pub | `route_I_force_frequency`, `route_II_convective_cancellation`, `route_II_convective_cancellation_C2` (`ContDiffAt`), `legendre_bridge`, `legendre_bridge_hasDerivAt`, `isotropic_refractive_index_expansion`, `magnetic_lorentz_zero_work`, `spectral_third_law`, `spectral_third_law_hasDerivAt` |
| *Shared via [`../common/lean/`](../common/lean/) (`PhysicsCommon`)* | 1,542 | 64 pub | `Dimensions.lean` (11), `QuaternionSpinor.lean` (25), `MaxwellBiquat.lean` (8), `CurvedKinematics.lean` (15), `WeightedHilbert.lean` (5) — see [`../common/README.md`](../common/README.md) |

**Certificate scope:** Paper I's Lean proofs (`SGMPaper1` + `PhysicsCommon`) are exact symbolic/analytic derivations (including exact rational dimensional-matrix inversion `dimMatrix_det` / `dimMatrix_mul_inv` in `PhysicsCommon`), while CODATA/experimental numerical benchmarks and negative-control mutants are checked in [`verification/sgm_check.py`](verification/sgm_check.py).

---

## Reproducing Checks & Building from Source

For exact commands to run the 1,026-check Python suite, DAG audits across all three editions, Lean 4 build & kernel axiom audit, and LaTeX PDF compilation, see **[`verification/README.md`](verification/README.md)**.
