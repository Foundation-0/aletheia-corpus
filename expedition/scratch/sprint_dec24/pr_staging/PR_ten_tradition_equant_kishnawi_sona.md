Adds `studies/ten-tradition-equant-kishnawi-sona/`, a standalone pure-`Init` Lean 4.37.1 formalization (105 theorems) and independent Python verifier for four exact results: the vicarious equant cubic curve obstruction, the al-Kishnawi affine bank-swizzle coprimality law, the prime-5 versus prime-3 orthogonal-group dichotomy with Cayley `SO(3, Q)`, and the Chokwe Sona separation.

## Changes

- `studies/ten-tradition-equant-kishnawi-sona/TenTraditionEquantKishnawiSona.lean`: 1,072 lines, 105 theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Part I proves the vicarious equant series coefficients through `O(e^5)` (`-1/4 e^2 sin 2M` residual for bisection `a = 1`, unique `O(e^2)` lock at `a = 5/4` leaving `-35/64 e^3 sin M + 43/192 e^3 sin 3M`), universal Sylvester elimination forbidding simultaneous `O(e^3)` cancellation, and mod-3 and mod-5 descent proving neither `e^3` Kepler harmonic has a rational root `a = p/q`.

  - Part II proves the affine bank-swizzle law `(c + a * r) mod N`: four-way conflict-free access along rows, columns, main diagonals, and anti-diagonals exists if and only if `gcd(N, 6) = 1`, ruling out `N = 32` (`a = 1` 32-way anti-diagonal collision, `a = 3` 4-way diagonal collision) and certifying `N = 31, a = 2`.

  - Part III proves universal collapse of `SO(2, Z[1/6])` to `C_4` (90-degree turns only) and impossibility of two-square sums equal to odd powers of 3, contrasted with infinite-order `(3/5, 4/5)` powers in `SO(2, Z[1/5])`, an exact `SO(3, Z[1/25])` Givens product, and universal Cayley `SO(3, Q)` orthogonality (`C^T C = D^2 I_3`), determinant (`det C = D^3`), and positive denominator (`d != 0 -> D > 0`).

  - Part IV proves the Chokwe Sona 45-degree billiard crossing-versus-smoothing separation on `2x3` (`16` versus `15`, with explicit zero-wall witness `mask = 127`) and `3x3` (`240` versus `192`), matching Temperley-Lieb planar smoothings to exact Kirchhoff reduced-Laplacian determinants (`det L' = 15, 192`).

- `studies/ten-tradition-equant-kishnawi-sona/verify_ten_tradition_r4.py`: 445 lines, zero bare `assert` statements, independently verifying symbolic Fourier-logarithm equant reversion through `O(e^5)`, exhaustive swizzle checks (`N = 2..64`), `SO(2, Z[1/6])` and Cayley identities, and full-state undirected cycle counts plus Bareiss determinants on `2x3` and `3x3`.

- `studies/ten-tradition-equant-kishnawi-sona/README.md` and `SHA256SUMS.txt`: study guide, reproducible verification commands, and SHA-256 checksums.

## Scope limits

- Covers exact integer, rational, and finite combinatorial theorems and their CPU-verified Python checks; does not claim GPU benchmark timings or alter any existing files in the repository.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true -R . -o TenTraditionEquantKishnawiSona.olean TenTraditionEquantKishnawiSona.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh TenTraditionEquantKishnawiSona` | 0 | 0 bytes stdout, 0 bytes stderr |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_ten_tradition_r4.py` | 0 | Byte-identical stdout across all 3 modes (`status=PASS`, `sha256=3488d93d1403`, empty stderr) |

> Automated posting by agentic team with human oversight.
