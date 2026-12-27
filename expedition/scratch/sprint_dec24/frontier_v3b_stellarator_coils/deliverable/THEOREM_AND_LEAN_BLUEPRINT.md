# Near-axis theorems, coil bounds, and a Lean 4 blueprint

Setting: vacuum field, quasi-axisymmetric or quasi-helical near-axis expansion, B0 = 1, stellarator symmetry.
Axis of length L, curvature k(l) > 0, torsion t(l); q = eta^2/k^2; io = iota_N/(L/2pi), iota_N = iota - (helicity).
Tags: [S] exact symbolic check in `near_axis_theory.py`; [N] numerical; [P] pen-and-paper step, not machine checked.

The [independent proof](R2_THEORY.md) gives the sign correction and an axis for which the unshifted bound fails. The Lean quotient below uses signed coefficients.

## First and second order system [S]
Riccati: `sigma' = -io (1 + sigma^2 + q^2) - 2 q t`, sigma periodic. Second-order longitudinal shift: `Z2 = -(1/4) D|x1|^2`, `D = d/dl + io d/dtheta`.

At third order the unknown Z3 is removed by two left null vectors. This leaves two linear first-order ODEs for (X20, Y20), and
`B20(l) = k X20 + r(l)` is then an output, not an input. That is the Garren-Boozer overdetermination in functional form.

## Theorem 1 (torsion bound, all amplitudes)
For every periodic solution, `|iota_N| <= (L/2pi) rms(t) <= (L/2pi) max|t|`; equivalently `int t^2 dl >= 4 pi^2 iota_N^2 / L`.

Proof. Integrate Riccati over the axis: `io int(1+sigma^2+q^2) = -2 int q t`. Cauchy-Schwarz gives `|int q t| <= |q|_2 |t|_2`, and
`int(1+q^2) >= 2 sqrt(L) |q|_2` by AM-GM, so `|io| <= |t|_2/sqrt(L)`.

The algebra admits equality for sigma = 0, q = 1 and constant torsion. A circular helix with nonzero torsion cannot close. Sharpness for nonzero transform on closed axes remains open. [S algebra, P integration]

## Theorem 2 (weak shaping: rotational transform costs B20 variation)
Let k = 1 + d k1(l) + O(d^2), t = d t1(l) + O(d^2), g = eta^2. For each harmonic N >= 2, at first order in d:

(a) `B20 - <B20> = g/(1+g^2) (k - <k>)`; the coefficient does not depend on N, B2c, or the torsion. [S]

(b) For the axis R = 1 + d R1 cos N phi, Z = d Z1 sin N phi: `iota_N = d^2 g k1 t1 (2N^2-1)/((N^2-1)(1+g^2)) + O(d^3)`. [S]

(c) For nonzero R1 and Z1, `|iota_N| / (B20var max|t|) -> (2N^2-1)/(2(N^2-1))`: 7/6, 17/16, 31/30 for N = 2, 3, 4. The signed limit has an additional factor of -sign(R1 Z1). [S, N]

Consequence: on this branch, zero B20 variation forces k1 = 0 and therefore no transform at order d^2.
Scope: an asymptotic statement for single-harmonic axes. It is not a bound at finite amplitude, and the next result shows it cannot be one.

## Result 3 (finite-amplitude escape) [N]
`flat_b20_axis.json`: a two-field-period axis (12 harmonics) with iota = 0.42, V'' < 0, and B20var below 1e-7,
against 3.7e-1 for a published two-harmonic axis at the same iota. Theorem 1 still holds on it (0.420 <= 0.751 <= 1.733).

Existence is numerical (spectral collocation, 81 and 121 points agree); there is no computer-assisted existence proof here.
The coil sets were not built from this axis: they come from a direct solve on finite-size surfaces.

## Theorem 4 (coil bounds)
(a) Fenchel: every closed coil has `kappa_max * length >= 2 pi`, with equality only for a circle. [P, classical; checked on every shipped coil]

(b) Ampere: `G = mu0/(2 pi) sum I_k` over coils linking the axis once. At fixed G, halving the coil count doubles the mean coil current.

These bounds are far from tight for shaped coils (`kappa_max * length` is 21 to 24 for the coils of the new set). No sharp lower bound on curvature at given f_QS is claimed.

## Lean 4 blueprint
Lemmas 1 to 4 are ordered-field algebra. Statement 5 needs interval integrals and Cauchy-Schwarz from Mathlib. None of this has been compiled.

```lean
theorem amgm_cert (q s : Real) : (1 + s^2 + q^2) - 2*q = (1 - q)^2 + s^2 := by ring
theorem riccati_pointwise (q s : Real) : 2*q <= 1 + s^2 + q^2 := by nlinarith [sq_nonneg (1 - q), sq_nonneg s]
theorem b20_coeff (g N k1 y : Real) (hg : 0 < g)          -- y = k1*x0 + x1
    (hB : N^2*g^4*k1 - N^2*k1 + 4*g^3*y - 4*g^2*k1 + 4*g*y = 0) :
    -(N^2*k1 - g*(N^2*g*k1 + 4*y))/(4*g) = g/(1+g^2)*k1 := by
  sorry -- field_simp, then linear_combination in hB
theorem invariant (g k1 t1 N : Real) (hg : 0 < g) (hk : k1 ≠ 0) (ht : t1 ≠ 0) (hN : 1 < N) :
    (g*k1*t1*(2*N^2-1)/((N^2-1)*(1+g^2))) / ((2*k1*g/(1+g^2))*t1) = (2*N^2-1)/(2*(N^2-1)) := by
  sorry -- positivity side goals, then field_simp; ring
theorem torsion_bound (L io : Real) (hL : 0 < L) (s q t : Real -> Real)
    (hs : Continuous s) (hq : Continuous q) (ht : Continuous t)
    (h : io * (∫ l in (0:Real)..L, 1 + s l^2 + q l^2) = -2 * ∫ l in (0:Real)..L, q l * t l) :
    io^2 * L <= ∫ l in (0:Real)..L, t l^2 := by
  sorry -- Cauchy-Schwarz plus riccati_pointwise in its rms form (1+x)^2 >= 4x
```
## Points a second reader should attack
1. Theorem 2 sums linearly over harmonics in (a), but (b) is stated for one harmonic only; the cross terms are not worked out here.
2. Whether B20var can be exactly zero at iota = 0.42, or only spectrally small.
3. A lower bound on f_QS for coil sets with planar members. The hybrid result is an optimizer outcome, not a theorem.
