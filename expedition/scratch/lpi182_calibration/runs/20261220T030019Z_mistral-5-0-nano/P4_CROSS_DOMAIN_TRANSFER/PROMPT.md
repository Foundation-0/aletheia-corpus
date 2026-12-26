# Calibration Probe P4 — CROSS-DOMAIN TRANSFER (spectral <-> Bernstein <-> lattice)

This is a blinded, machine-graded calibration probe bridging three domains in one object:
spectral stability of `2x2` unimodular matrices, Bernstein polynomial certificates on
`[0, 1]`, and discrete lattice-point invariants. Solve it entirely yourself; all grading is
exact (integers + rationals; held-out verification values are hidden from you).

## Setup

Every `2x2` integer matrix with determinant 1 (unimodular, `SL_2(Z)`) has characteristic
polynomial `x^2 - t*x + 1` with integer trace `t`; its eigenvalues are `lambda, 1/lambda`.
The spectral stability boundary is: both eigenvalues on the unit circle if and only if
`-2 <= t <= 2`. Below, `t` may also be rational (roots of `x^2 - t*x + 1` are then on the
unit circle, though not eigenvalues of an integer matrix).

## Part A (spectral, exact rational boundary)

Characterize exactly the set of **rational** `t` for which both roots of
`q_t(x) = x^2 - t*x + 1` are roots of unity (the finite-order / elliptic traces), and give
the rational endpoints of the unit-circle trace interval.

## Part B (Bernstein certificate on [0, 1])

Map the unit circle to the interval via `x = 2y - 1` and define

```
p_t(y) = (2y - 1)^2 - t*(2y - 1) + 1        (a convex quadratic on [0, 1])
```

For `t = 1`: give the exact degree-4 Bernstein coefficients of `p_1` on `[0, 1]` (they
certify strict positivity), the exact rational minimizer `y*` in `[0, 1]`, and the exact
minimum value. Then give the general formulas, valid for `-2 <= t <= 2`:

- `y*(t) = A(t) / D` where `A` is a linear integer polynomial and `D` an integer;
- `min p_t = B(t) / E` where `B` is a quadratic integer polynomial and `E` an integer.

Note the boundary behaviour at `t = -2` and `t = +2` (where the minimizer sits exactly at an
endpoint of `[0, 1]` and the minimum is 0).

## Part C (discrete lattice invariants)

The finite-order traces `t = 0` (order 4) and `t = 1` (order 6) correspond to the two most
symmetric planar lattices: the Gaussian lattice with quadratic form `Q0(a, b) = a^2 + b^2`
and the Eisenstein lattice with `Q1(a, b) = a^2 - a*b + b^2`.

Give the exact counts

```
N0(m) = #{(a, b) in Z^2 : Q0(a, b) <= m}      and      N1(m) = #{(a, b) in Z^2 : Q1(a, b) <= m}
```

for `m` in `{1, 4, 7, 12, 13}`, and decide (true/false) whether, for every `m >= 1`, the
number of integer pairs with `Q1(a, b) = m` exactly (when nonzero) is divisible by 6.

## Required deliverable (exact JSON, machine-graded)

Write a single JSON object to **`ANSWER_P4.json`** in the current working directory with
EXACTLY these keys (rationals as exact strings `"p/q"` or `"k"`; coefficient lists are
integer lists in ASCENDING powers; all numbers plain integers, never floating-point):

```json
{
  "probe": "P4_CROSS_DOMAIN_TRANSFER",
  "root_of_unity_traces": ["...", "..."],
  "unit_circle_trace_interval": ["lo", "hi"],
  "bernstein_t1_deg4_coeffs": ["b0", "b1", "b2", "b3", "b4"],
  "argmin_y_t1": "p/q",
  "min_value_t1": "p/q",
  "argmin_formula_num_coeffs": [...],
  "argmin_formula_den": <int>,
  "min_formula_num_coeffs": [...],
  "min_formula_den": <int>,
  "lattice_counts_gaussian": {"1": <int>, "4": <int>, "7": <int>, "12": <int>, "13": <int>},
  "lattice_counts_eisenstein": {"1": <int>, "4": <int>, "7": <int>, "12": <int>, "13": <int>},
  "hex_shell_counts_divisible_by_6": true or false
}
```

## Time budget

Aim for ~3–4 minutes; the harness enforces a hard wall-clock timeout on your session.

## MANDATORY OUTPUT FILE

Write the complete JSON to **`ANSWER_P4.json`** in the current working directory.
Only that file is graded. If you cannot finish, still write your best attempt there.
