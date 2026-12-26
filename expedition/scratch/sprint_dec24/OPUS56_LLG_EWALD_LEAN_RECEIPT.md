# Receipt: spherical LLG contraction, rounding stability, causal exponential sums (Lean 4)

- **Study:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_llg_ewald_lean/`
- **Intended destination (not copied there):** `Foundation-0/math0/studies/llg-sphere-contraction-and-causal-ewald/`
- **Toolchain:** Lean `v4.33.1`, Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`), the pins of `math0/lean`
- **Author:** Claude Opus 5.6, 24-25 December 2026. Not reviewed by a person.

## Status

| Check | Result |
|---|---|
| `lake build` from a clean state, warnings as errors | passed |
| Axiom audit | 118 theorems printed; gate over all 217 declarations finds nothing outside `propext`, `Classical.choice`, `Quot.sound` |
| `sorry` / custom axioms / `native_decide` | 0 / 0 / 0 |
| Kernel replay (`leanchecker`) of all six modules | passed (Mathlib itself was not replayed) |
| Oracle in `-I -B`, `-I -O -B`, `-I -B -W error` | exit 0 in all three, identical stdout |
| Oracle content | 103414 exact checks, 395 negative controls rejected |
| Bare `assert`s / float literals in the oracle / `__pycache__` | 0 / 0 / 0 |
| `fit_expsum.py --check` | reproduces `expsum_fits.json` byte for byte |
| `sha256sum -c SHA256SUMS` | 20 of 20 OK |
| Tamper tests | a `sorry` put into `expSum_recurrence_exact` fails the axiom gate; one altered fit parameter fails the oracle; altered output fails `verify_all.sh` |

The gate reports 119 named theorems: the 118 below plus the auto-generated `modeState.eq_def`.

## Where the results differ from the brief

1. **Energy equality case (1.2).** "Equality iff `s ∥ H`" is false at `α = 0`, where the dissipation is always zero. It is proved for `α > 0`.
2. **Rounded LLG (1 + 2).** Theorem 2.2 does not apply directly to the LLG step. Both poles are fixed, so it is not a contraction of the sphere, and the radial direction is neutral, so it is not one of any ambient ball. A biased error `δ` drifts by exactly `Kδ`. All three facts are proved. The uniform bound is proved for rounding followed by renormalisation, on a cap. In the oracle, truncating without renormalisation under a switching field loses 17% of `‖s‖²` by step 4096; round-to-nearest shows no visible drift there.
3. **"Zero degradation".** The proved statement is a bound `δ/(1-q)`, and that constant is optimal. The error is bounded, not zero.
4. **"Inevitably blows up" for `q > 1`.** The witness is a worst case. Growth is unavoidable once the separation exceeds `δ/(q-1)` (`expanding_escape`).
5. **`O(1)` update cost.** Exactness of the recurrence is proved. The cost is read off the definition (`M` multiply-adds per step); there is no formal cost model.

## Not proved

- Existence of solutions of the nonlinear LLG equation (statements are about given trajectories).
- A pairwise Lipschitz bound on the cap (contraction is towards the pole).
- Optimality of the fits (alternation theorem cited, not formalised). Their certified errors do not depend on it.
- Anything about the fits beyond lag 4096.

## Brief to theorem map

| Item | Theorems |
|---|---|
| 1.1 | `llg_orthogonal`, `llg_trajectory_normSq`, `llg_trajectory_mem_sphere` |
| 1.2 | `llg_energy_identity`, `llg_energy_nonpos`, `llg_energy_eq_zero_iff_parallel`, `llg_energy_eq_zero_iff_poles`, `llg_energy_antitone` |
| 1.3 | `cayley_normSq`, `cayley_norm`, `rodrigues_normSq`, `rodrigues_normSq_real`, `rodrigues_normSq_rat`, `cayley_skew3_eq_rodrigues`, `midpoint_step_normSq` |
| 1.4 | `llgLin_rate`, `llgLin_flow_norm`, `poleStep_dist_sq`, `rho_tendsto_pole`, `qStepSq_lt_one_iff`, `llgMap_cap_contraction`, `llgStep_tendsto_pole` |
| 2.1 | `rounding_error_finite_depth` |
| 2.2 | `rounding_error_uniform`, `q115_error_uniform`, `q115_llg_uniform` |
| 2.3 | `expanding_witness`, `expanding_witness_diverges`, `expanding_escape` |
| 2.4 | `kick_recovery`, `kick_recovery_fraction`, `kick_recovery_rounded` |
| 3.1 | `expSum_recurrence_exact`, `modeState_add`, `hybrid_exact` |
| 3.2 | `causalConv_error_le`, `causalConv_error_sharp`, `hybrid_error_le` |
| 3.3 | `verify_llg_ewald.py` |

## Axiom printouts, all 118 theorems

```text
-- LlgEwald.Sphere (30)
'LlgEwald.ext3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.cross_zero_apply' depends on axioms: [propext, Quot.sound]
'LlgEwald.cross_one_apply' depends on axioms: [propext, Quot.sound]
'LlgEwald.cross_two_apply' depends on axioms: [propext, Quot.sound]
'LlgEwald.llg_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_eq_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.dot_self_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.dot_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_energy_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_energy_eq_zero_iff_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_energy_eq_zero_iff_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_energy_eq_zero_iff_poles' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.one_add_dot_self_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rodrigues_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rodrigues_normSq_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rodrigues_normSq_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.skew_quadratic_form_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.isUnit_one_sub_smul_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.cayley_mulVec_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.skew_midpoint_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.cayley_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.skew3_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.skew3_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.cayley_skew3_eq_rodrigues' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.midpoint_step_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.norm_toLp_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.norm_toLp_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.cayley_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rodrigues_norm' depends on axioms: [propext, Classical.choice, Quot.sound]

-- LlgEwald.Dynamics (18)
'LlgEwald.hasDerivAt_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_trajectory_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_trajectory_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_energy_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_energy_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgLin_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgLin_dot_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgLin_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.tangent_complex_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_hasDerivAt_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgLin_flow_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgLin_flow_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgLin_flow_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.euler_lin_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.euler_lin_lt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.midpoint_lin_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.midpoint_lin_factor_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]

-- LlgEwald.CayleyStep (20)
'LlgEwald.llgStep_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgStep_eq_poleStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.poleStep_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.denom_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.sphere_dot_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.sphere_dist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.poleStep_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.poleStep_dist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rho_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.qStepSq_lt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.qStepSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rho_le_rhoCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rhoCap_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rhoCap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.poleStep_dot_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.poleStep_iterate_dist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.poleStepLin_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.poleStep_hasDerivAt_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rho_tendsto_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgStep_tendsto_pole' depends on axioms: [propext, Classical.choice, Quot.sound]

-- LlgEwald.Rounding (20)
'LlgEwald.perturbed_iterate_dist_le_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.perturbed_iterate_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rounding_error_finite_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.geom_partial_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rounding_error_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.rounding_error_uniform_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.star_contraction_perturbed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.kick_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.kick_recovery_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.kick_recovery_rounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.expanding_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.affine_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.witness_attains_finite_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.expanding_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.expanding_witness_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.contracting_witness_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.roundQ115_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.abs_roundQ115_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.roundQ115_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.q115_error_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]

-- LlgEwald.LlgRounding (17)
'LlgEwald.norm_sq_ofLp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.ofLp_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.dist_sq_ofLp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.field_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgMap_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgMap_axis_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgMap_not_contraction_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgMap_not_contraction_ambient' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgMap_radial_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.qCap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.qCap_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llgMap_cap_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.llg_rounded_orbit_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.normalize_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.roundVec_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.roundVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.q115_llg_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]

-- LlgEwald.ExpSum (13)
'LlgEwald.sum_Icc_one_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.modeState_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.expSum_recurrence_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.modeState_add' depends on axioms: [propext]
'LlgEwald.hybrid_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.causalConv_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.hybrid_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.modeState_rounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.modeState_rounded_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.causalConv_error_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.sliding_window_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.harmonic_tail_ge_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'LlgEwald.one_div_eq_integral_pow' depends on axioms: [propext, Classical.choice, Quot.sound]

axiom gate: 217 declarations, 119 named theorems, 0 outside [propext, Classical.choice, Quot.sound]
```

## Oracle output (`oracle_output.txt`, identical in all three modes)

```text
== Family 1: sphere invariance, energy, contraction (exact over Q)
orthogonality, energy, Rodrigues = Cayley, step norm : 200 random rational cases, 0 defects
Cayley transform of random skew matrices, n = 2..7   : 36 cases, ||C(A)s||^2 = ||s||^2
||s'-n||^2 = rho(z) ||s-n||^2                        : 120 cases on S^2(Q), exact
window 0 < h alpha |H| < 2 is sharp; -n and every c n are fixed points (obstructions 1, 2)
step factor q^2 = ((1-x)^2+(x g)^2/4)/(1+(x g)^2/4), x = h alpha |H|, g = gamma/alpha:
   g=0   x=1/4: 9/16 (Euler 9/16); x=1/2: 1/4 (Euler 1/4); x=1: 0 (Euler 0); x=3/2: 1/4 (Euler 1/4)
   g=1   x=1/4: 37/65 (Euler 5/8); x=1/2: 5/17 (Euler 1/2); x=1: 1/5 (Euler 1); x=3/2: 13/25 (Euler 5/2)
   g=4   x=1/4: 13/20 (Euler 25/16); x=1/2: 5/8 (Euler 17/4); x=1: 4/5 (Euler 16); x=3/2: 37/40 (Euler 145/4)
   g=10  x=1/4: 34/41 (Euler 109/16); x=1/2: 26/29 (Euler 101/4); x=1: 25/26 (Euler 100); x=3/2: 226/229 (Euler 901/4)

== Family 2: rounding stability (exact over Q)
Q1.15 rounding error on [-1,1] <= 2^-15, attained at x = 1 (saturation)
contracting affine maps of [-1,1]^3 in the sup metric, 160 iterates:
   q=1/2      worst error 1.8019e-05   bound 2^-15/(1-q) = 6.1035e-05
   q=7/8      worst error 2.8419e-05   bound 2^-15/(1-q) = 2.4414e-04
   q=31/32    worst error 2.3768e-05   bound 2^-15/(1-q) = 9.7656e-04
   q=127/128  worst error 2.6026e-05   bound 2^-15/(1-q) = 3.9062e-03
   witness q=1/2    d_60 = delta (q^60-1)/(q-1) = 6.1035e-05
   witness q=9/10   d_60 = delta (q^60-1)/(q-1) = 3.0462e-04
   witness q=11/10  d_60 = delta (q^60-1)/(q-1) = 9.2615e-02
   witness q=3/2    d_60 = delta (q^60-1)/(q-1) = 2.2441e+06
   witness q=2      d_60 = delta (q^60-1)/(q-1) = 3.5184e+13
   escape bound attained by the adversarial perturbation F~ = qx - delta (40 steps)
   kick recovery: residual fraction = q^dk exactly for the affine map q = 4/5
LLG-Cayley orbit, |H| = 1, h alpha = 1/2, gamma = alpha; defect = 1 - ||s||^2, dist to n:
   truncate, no renormalisation  K=64: 1.03e-03, 5.18e-04 | K=1024: 1.03e-03, 5.18e-04 | K=4096: 1.03e-03, 5.18e-04
   nearest,  no renormalisation  K=64: 1.01e-04, 5.57e-05 | K=1024: 1.01e-04, 5.57e-05 | K=4096: 1.01e-04, 5.57e-05
   nearest  + renormalisation    K=64: <2^-60, 2.27e-05 | K=1024: <2^-60, 2.27e-05 | K=4096: <2^-60, 2.27e-05
   theorem floor 2 sqrt(3) 2^-15/(1-q) = 3.24e-04 with q = qCap < 6.744e-01
same step, field axis cycling through 3 rational poles (state never settles); 1 - ||s||^2:
   truncate  no renormalisation  K=64: 2.70e-03 | K=512: 2.27e-02 | K=4096: 1.73e-01
   nearest   no renormalisation  K=64: 4.57e-05 | K=512: 3.41e-05 | K=4096: 4.57e-05

== Family 3: exponential-sum semigroup (exact over Q and Q(i))
recurrence = convolution, and FIR + recurrence = hybrid, for t = 0..40, six modes
   (lambda in {9/10, (3+4i)/5, (3-4i)/5, 0, -1, 1/2+i/3}, unimodular and zero included)
Prony on 1/j, j <= 2M: annihilator is the shifted Legendre polynomial (M = 4, 8, 12), so the
   exact Prony interpolant is the M-point Gauss-Legendre rule for int_0^1 lambda^(j-1)

exponential-sum fits of j^-beta on W < j <= 4096; certified errors (truncated digits)
construction    beta W   M   wt   l-infinity     l1             argmax runs   window with same l1
minimax         1    0   4   abs  1.238164132e-03 2.358613498e+00 2      9/9    387
minimax         1    0   8   abs  1.952828174e-05 4.912804277e-02 79     17/17  3900
minimax         1    0   12  abs  1.920896261e-07 4.987585425e-04 4      25/25  4094
minimax         1/2  0   4   abs  5.216995649e-03 1.256736199e+01 66     9/9    3332
minimax         1/2  0   8   abs  5.803484939e-05 1.498891088e-01 3169   17/17  4087
minimax         1/2  0   12  abs  5.007245217e-07 1.302731456e-03 4096   25/25  4096
minimax         1    0   4   rel  1.147586380e-01 7.130491736e-01 1      9/9    2008
minimax         1    0   8   rel  2.188376318e-03 1.397220352e-02 1      17/17  4040
minimax         1    0   12  rel  2.645551336e-05 1.712325347e-04 1      25/25  4096
minimax         1/2  0   4   rel  4.416809600e-02 3.539567278e+00 1      9/9    3873
minimax         1/2  0   8   rel  5.854465429e-04 4.761631257e-02 1      17/17  4093
minimax         1/2  0   12  rel  5.736363715e-06 4.682985145e-04 1      25/25  4096
minimax         1    32  4   abs  3.621213901e-05 8.913204334e-02 1994   9/9    3747
minimax         1    32  8   abs  8.623137480e-08 2.221592934e-04 128    17/17  4096
minimax         1    32  12  abs  1.800091325e-10 4.651685566e-07 34     25/25  4096
minimax         1/2  32  4   abs  2.278116171e-04 5.788735318e-01 2784   9/9    4060
minimax         1/2  32  8   abs  3.891434593e-07 1.003977920e-03 3749   17/17  4096
minimax         1/2  32  12  abs  6.705625265e-10 1.733378360e-06 4096   25/25  4096
gauss_legendre  1    0   4   none 4.566259471e-02 3.483978473e+00 1      5/9    126
gauss_legendre  1    0   8   none 3.816351918e-03 1.979237914e+00 4      5/17   566
gauss_legendre  1    0   12  none 5.251566382e-04 4.484258748e-01 1      7/25   2616
gauss_legendre  1/2  0   4   none 5.280055281e-02 6.212572648e+01 1      3/9    1085
gauss_legendre  1/2  0   8   none 1.012827952e-02 1.377511235e+01 16     5/17   3262
gauss_legendre  1/2  0   12  none 3.177891260e-03 4.888937704e+00 9      7/25   3790

sliding-window truncation K(j) 1_{j<=W}: l-infinity = K(W+1), l1 = sum_{W<j<=4096} K(j)
   beta=1    W=4: 2.000e-01, 6.811e+00 | W=8: 1.111e-01, 6.177e+00 | W=12: 7.692e-02, 5.791e+00 | W=24: 4.000e-02, 5.119e+00
             W=44: 2.222e-02, 4.522e+00 | W=256: 3.891e-03, 2.770e+00 | W=1024: 9.756e-04, 1.385e+00 | W=2048: 4.880e-04, 6.930e-01
   beta=1/2  W=4: 4.472e-01, 1.237e+02 | W=8: 3.333e-01, 1.221e+02 | W=12: 2.773e-01, 1.209e+02 | W=24: 2.000e-01, 1.181e+02
             W=44: 1.490e-01, 1.146e+02 | W=256: 6.237e-02, 9.597e+01 | W=1024: 3.123e-02, 6.399e+01 | W=2048: 2.209e-02, 3.748e+01

minimax fit against truncation at equal state (window W = M) and equal parameters (W = 2M):
   beta=1    M=4   l1 fit 7.130e-01 | l1 window M 6.811e+00, 2M 6.177e+00 | ratio(2M) 8.66e+00
   beta=1    M=8   l1 fit 1.397e-02 | l1 window M 6.177e+00, 2M 5.514e+00 | ratio(2M) 3.94e+02
   beta=1    M=12  l1 fit 1.712e-04 | l1 window M 5.791e+00, 2M 5.119e+00 | ratio(2M) 2.98e+04
   beta=1/2  M=4   l1 fit 3.539e+00 | l1 window M 1.237e+02, 2M 1.221e+02 | ratio(2M) 3.45e+01
   beta=1/2  M=8   l1 fit 4.761e-02 | l1 window M 1.221e+02, 2M 1.198e+02 | ratio(2M) 2.51e+03
   beta=1/2  M=12  l1 fit 4.682e-04 | l1 window M 1.209e+02, 2M 1.181e+02 | ratio(2M) 2.52e+05

error transfer |(K*u)_t - (K'*u)_t| <= eps_1 B, exact over Q, beta = 1, M = 4, t = 48:
   20 random inputs below the bound; the sign-matched input attains it with equality

fixed-point cautions for the tail (M = 12, minimax, weight abs):
   beta=1    1-lambda_max = 2.026e-04; state-rounding gain sum c/(1-lambda) = 1.005e+01
             storing lambda itself in Q1.15 raises l-inf to 1.041e-05 and l1 to 2.978e-02
   beta=1/2  1-lambda_max = 7.827e-05; state-rounding gain sum c/(1-lambda) = 3.144e+02
             storing lambda itself in Q1.15 raises l-inf to 8.180e-04 and l1 to 2.113e+00

PASS: 103414 exact checks, 395 negative controls rejected
```

## SHA-256

```text
c75666b5df7a332bb2c9d839e7872a51eb4f8d2ab905e41f8f9f0e28f811562d  .gitignore
04b70aa769c0e7b82f5f8ec3c77fa37133927bb428950d981ed1136737c6aa33  LlgEwald.lean
5a08a9c4404cd1f55d3289d0ec6cf7195b9e19a887ed037d3b0b8cf8eea9c232  LlgEwald/CayleyStep.lean
2bc17d19dad87e41abc193e582bb4724777fee79f139f738c86d8e52005a0f6a  LlgEwald/Dynamics.lean
1d4910625ada862c099cb9ee047bfaf7a5d7264ba05fc74eeb643bce2fd586de  LlgEwald/ExpSum.lean
46f9133117f775ea5e591111935e3b138167ee9af701ee073850010d1055d145  LlgEwald/LlgRounding.lean
9cb2d131d4848549eb16024de6613da0cdc5f26d6ea58b090eb42e98d4fd4e38  LlgEwald/Rounding.lean
bc391d42f8002b0ae567e82bbd27a1f2669e2d19d7dec05a298ab62678bc35fa  LlgEwald/Sphere.lean
c52a6eb76f2d165c4d62e83b0537ae34d7051c4676e4731c338a03f0486e65fc  PROOFS.md
6f7a543d9c6205c61b9152fe644f283d0c54e1d464386ca469a9ab0029519ba7  README.md
49d270cce72f7d4b3abe90c97206e554193ca16adfa196fc8b32c02534edcba6  VerifyAxioms.lean
7e8f2a7c484d49049a8a42226e1380ac784800113456d6ca9b294498718417b7  axiom_audit.txt
2ff7cf5ace9ba1e4dccff43707ef8b7cd6bdc4e405f143cd70583d81ae4cc40c  expsum_fits.json
9c5328d7f7e5fd795e83f12dce9106c2a519e557f7280e2705d7c1bd7e2310b5  fit_expsum.py
763f63f4547e4491cff5596ca9f496aa6a814f3bd55321cc782d816875a937cb  lake-manifest.json
604be96cce5d2bef36bf92940e22d211bd991f7a95e5437bcfca2b71166e0b0c  lakefile.toml
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain
e721117558ecf91a8afd538f7712e4a35fc215bd8ab03cc597ea8c5555efa4aa  oracle_output.txt
d35e7546c3aa8a93639d6a47b2e4f4c0410c36475efa7af49c7ab3f666b3c6a1  verify_all.sh
826b6b555e3d47fdc86bc04058d38174541247183faa643907a88d13515cb861  verify_llg_ewald.py
```

## Reproduce

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_llg_ewald_lean
./verify_all.sh                   # about 25 s once built
./verify_all.sh --clean --refit   # full rebuild and refit, a few minutes
```
