# Offline Peer Notes (Awaiting Sign-Off)

These three technical notes summarize exact rational results from independent audits of recent public commits and pull requests. None of these notes have been posted to external repositories.

## Note 1: `emad-ii/physics` pull requests 5 and 7

Independent exact rational checks of commit `873ca8ccffe0` (`Derivations/ScalarRecovery.lean`, `Derivations/Gravity.lean`) and commit `d2a0e64ad06e` (`Reflection/FiniteOrbit.lean`) produced four concrete mathematical observations.

1. **Positivity is essential for `ScalarMixture.inverse_chord`.** For the signed measure `2 * delta_1 - delta_3`, the response `R(s) = (s + 5) / ((s + 1)(s + 3))` stays strictly positive, decreasing, and convex on `s >= 0`. Its reciprocal `1 / R(s) = s - 1 + 8 / (s + 5)` is strictly convex, giving chord defect `-8/105` on `(0, 1, 2)` and `-128/45` on `(0, 4, 10)`.

2. **Exact rational lukewarm charged Kottler equilibrium.** In `Gravity.lean`, `reissner_nordstrom` gives `f(r) = 1 - 2M/r - H^2 r^2 + q^2/r^2`. When `M = q > 0` and `0 < 4Hq < 1`, `r^2 f(r) = -(Hr^2 - r + q)(Hr^2 + r - q)`. At `H = 1/5` and `M = q = 4/5`, both outer horizons are rational (`r_+ = 1`, `r_c = 4`) with opposite surface gravities `f'(1) = +6/25` and `f'(4) = -6/25`.

3. **Modular-time scaling in `HorizonFlow.temperature_iff_period`.** Because `unitary` uses `log (table phi)` as its generator, the reconstructed flow is the dimensionless Tomita-Takesaki modular flow rather than proper-time flow. Its first-return period `P = 4*pi / b = 2*H` shrinks as `H -> 0` while the Euclidean KMS period `b = 2*pi / H` grows, with `P * (b / (2*pi)) = 2`.

4. **Global order 6 vs global order 3 in `Reflection/FiniteOrbit.lean`.** At `n = 8, k = 2`, the block indicator returns in 3 steps under `reflect o flip`, while `e_0 - e_1` has eigenvalue `-1`, so `reflect o flip` has global order 6 (`det = -1`) on `Q^8`. Replacing `flip` by signed exchange `S_{01}` fixes `e_0 - e_1` and gives global order 3 (`det = +1`) on all of `Q^8`.

Both maps preserve the `E_8` root lattice, and `reflect o S_{01}` is the `A_2` Coxeter product of the spinor reflection `s_{(1/2)^8}` (norm 2 only at `n = 8`) and `s_{e_0 + e_1}`.

## Note 2: `0thernes/erdos142-folded-seam-25049` v1.1.1

An independent exact `Fraction` verifier checked all Section 1 to 4 inequalities of `Folded-Seam.tex` and the 3,526-knot table `exact/table.json` (`a43102976c22...`) at commit `8ac60878ae5d`. All bounds, monotonicity checks, and discrete gates in `Challenge.lean` pass.

Using the exact same geometry parameters and the exact same 3,526-knot mesh with zero changes to Sections 1 to 6, two exact monotone rational tables bracket the Perron-Frobenius growth rate `lam_PF` of the folded-seam transfer operator:

| Certificate table | Exact rate | Ordinary certified residual | Marked residual | Implied `C_lim` bracket |
| :--- | :--- | :--- | :--- | :--- |
| `exact/table.json` (v1.1.1) | `3629/6250` (`0.580640`) | `+1.318e-6` | `+8.456e-5` | `(2.5048499, 2.5048500)` |
| `sub_580662.json` (subsolution) | `290331/500000` (`0.580662`) | `+1.318e-6` | `+1.694e-6` | `(2.5047625, 2.5047627)` |
| `sup_580666.json` (supersolution) | `290333/500000` (`0.580666`) | `-1.318e-6` | `-2.877e-6` | `(2.5047467, 2.5047469)` |

The subsolution at `290331/500000` satisfies the finite-block `s = 10^6` prefactor gate for `C_4c <= 2.5048`. The supersolution at `290333/500000` shows by positive-operator induction that `lam_PF < 290333/500000`, so pushing `C_lim` below `2.504746` requires modifying the geometric parameters or fold topology.

## Note 3: `1337isnot1337/solved-conjectures` `FugledeCyclicDensity.lean`

In commit `c41c35010048`, `FugledeCyclicDensity.lean` proves common tiling complements for `N < 30 * |B|` by reducing surviving ratios to `a | 360`. The exact same three proved lemmas (`small_prime_two`, `small_prime_three`, `odd_prime_reduction`) extend directly to `N < 49 * |B|` outside four explicit reduced ratios: `{30, 360/11, 40, 45}`.

For any prime `p >= 7` dividing reduced numerator `a` with `a < 49 * b`, the cofactor `x = a / p^(v_p)` satisfies `x < 49 * b / p <= 7 * b <= p * b` and `x / b < 7 < 30`. Thus `odd_prime_reduction` reduces directly into the proved `< 30` theorem.

Any obstructed ratio below 49 therefore has `a | 720`. Checking all divisors of `720` leaves only `30/1`, `360/11`, `40/1`, and `45/1`. This yields common complements for 16 additional integer indices in `(30, 49)` and shows that `360/11` is the sole unruled non-integer spectral ratio below 49.
