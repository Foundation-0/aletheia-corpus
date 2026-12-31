# Verge Exact-Rational Quadratic Pencil Specification (`Q_Schur`)

Source reference: `Foundation-0/verge` (`verge/lakatos.py`, Suite A `M13` Lakatos).
Matrix family `Q_Schur` (3x3 exact rational symmetric pencil `M(alpha) = alpha * A1 + C1`):

- `A1 = [[1, 0, 0], [0, 0, 0], [0, 0, 0]]`

- `C1 = [[0, -1, -1], [-1, 2, -2], [-1, -2, 3]]`

- Quadratic form: `Q_Schur(alpha; x, y, z) = [x, y, z] M(alpha) [x, y, z]^T`
  `= alpha * x^2 + 2*y^2 + 3*z^2 - 2*x*y - 4*y*z - 2*x*z`
  (equivalently `2*Q_Schur(alpha; x, y, z) = 2*alpha*x^2 + 4*y^2 + 6*z^2 - 4*x*y - 8*y*z - 4*x*z`).

- Exact sharp threshold: `alpha* = 9/2`.

- Canonical sharpness ray: `v = [2, 5, 4]`:

  - `v^T A1 v = 4 > 0`

  - `v^T C1 v = -18`

  - `v^T M(alpha) v = 4*alpha - 18 = 4*(alpha - 9/2)`, which is `0` at `alpha = 9/2` and `< 0` for all `alpha < 9/2`.

- Exact SOS / congruence certificate at `alpha = 9/2`:
  `M(9/2) = [[9/2, -1, -1], [-1, 2, -2], [-1, -2, 3]]` is positive semidefinite of rank 2 (exact rational `L D L^T` with `D = diag(9/2, 16/9, 0)` or symmetric pivot permutation), proving `Q_Schur(9/2; x, y, z) >= 0` for all real `(x, y, z)`.
