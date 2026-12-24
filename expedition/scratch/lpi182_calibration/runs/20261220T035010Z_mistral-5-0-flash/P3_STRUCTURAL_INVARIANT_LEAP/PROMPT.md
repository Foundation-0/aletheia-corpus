# Calibration Probe P3 — STRUCTURAL INVARIANT LEAP (hidden closed-form invariant)

This is a blinded, machine-graded calibration probe. Solve it entirely yourself; no external
search is needed. Surface pattern-matching will not suffice: you must find the exact hidden
closed-form invariant of the following matrix family by doing the algebra.

## The family

For every integer `n >= 1`, consider the 3x3 rational matrix

```
        1/(n*(n+3)) * [  2            n^2 + 2n - 1   -(n+1)      ]
                       [  -(n+1)       2              n^2 + 2n - 1 ]
                       [  n^2 + 2n - 1  -(n+1)        2            ]
```

Exact sanity samples (check your reading of the entries):

```
M(1) = 1/4  * [[2, 2, -2], [-2, 2, 2], [2, -2, 2]]     det M(1) = 1/2
M(2) = 1/10 * [[2, 7, -3], [-3, 2, 7], [7, -3, 2]]     det M(2) = 9/20
M(3) = 1/18 * [[2, 14, -4], [-4, 2, 14], [14, -4, 2]]
```

## Task

Discover the two hidden closed-form invariants as exact rational functions of `n`:

- **(A)** `tr M(n)` — the trace;
- **(B)** `det M(n)` — the determinant, which collapses to a strikingly simple factored
  rational form despite the messy entries.

Both are ratios of polynomials in `n` with integer coefficients (numerator degree <= 3,
denominator degree <= 3). Deriving them from the samples alone is not enough — the grader
checks your formulas at 20 held-out indices `50 <= n <= 500` with exact rational arithmetic.

## Required deliverable (exact JSON, machine-graded)

Write a single JSON object to **`ANSWER_P3.json`** in the current working directory with
EXACTLY these keys (polynomials are given as integer coefficient lists in ASCENDING powers
of `n`; e.g. `5n^3 - n + 7` is `[7, -1, 0, 5]`; all entries must be plain integers, never
floating-point):

```json
{
  "probe": "P3_STRUCTURAL_INVARIANT_LEAP",
  "trace_num_coeffs": [...],
  "trace_den_coeffs": [...],
  "det_num_coeffs": [...],
  "det_den_coeffs": [...]
}
```

## Time budget

Aim for ~3–4 minutes; the harness enforces a hard wall-clock timeout on your session.

## MANDATORY OUTPUT FILE

Write the complete JSON to **`ANSWER_P3.json`** in the current working directory.
Only that file is graded. If you cannot finish, still write your best attempt there.
