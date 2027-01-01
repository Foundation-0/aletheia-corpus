# Discovery map, Wave-6C

Default remains `N0` until a claim is not a few-line corollary of the Heisenberg cocycle, the divisor lattice, the `2 x 2` identity `det(M - I) = det(M) - tr(M) + 1`, or the matrix-tree cofactor of a Fourier cycle.

Certificate: `guillotine_wave6c_independent.py`.

R4 3/3. Modes `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. Exit 0. Byte-identical stdout.

`sha256(script) = 22d55dc0c15d4f0107da113f72213d7a76009af8e7cf48a1b44a89d178326b23`

`sha256(stdout) = c268767fad4da61c6709137e65d6728007e6b78d29a4962d9635d49c6e014761`

## Scored claims

| id | world | source | object | verdict |
| --- | --- | --- | --- | --- |
| HS | W2, one quad | foundry | legal curvatures of a Heisenberg 2-2 flip | [done] KILLED_N0_CLASSICAL |
| COMMUTATOR_SNF | W1 | foundry, retired | Smith form of commutator counts on `Heis(Z/nZ)` | [done] KILLED_N0_CLASSICAL |
| HERON_EXPANSION | W2 | foundry, retired | degree-4 Heron difference on a 2-2 flip | [done] KILLED_N0_CLASSICAL |
| FRICKE_DET | W3 | radar | `det(AB-BA) = 2-tr([A,B])` on `SL_2` | [done] KILLED_N0_CLASSICAL |
| TR3_ODD | W3 | radar | `3` divides `tr(w)` for odd words in one `SL_2` pair | [done] KILLED_N0_CLASSICAL |
| CENTRALIZER | W1 | radar | centralizer orders in `Heis(Z/nZ)` | [done] KILLED_N0_CLASSICAL |
| AH | W1 | foundry | sandpile of one translation and one dilation on `F_p` | [done] KILLED_N0_CLASSICAL |

[done] HS KILLED_N0_CLASSICAL

[done] COMMUTATOR_SNF KILLED_N0_CLASSICAL

[done] HERON_EXPANSION KILLED_N0_CLASSICAL

[done] FRICKE_DET KILLED_N0_CLASSICAL

[done] TR3_ODD KILLED_N0_CLASSICAL

[done] CENTRALIZER KILLED_N0_CLASSICAL

[done] AH KILLED_N0_CLASSICAL

## Where each world actually sits

World 1. The commutator-count matrix factors through `pi: Heis -> (Z/n)^2`. Its nonzero Smith factors are `n^2` times the Smith factors of `diag(d : d|n)`. For `n = 6` that is `36, 36, 216, 216`. Centralizer orders are `n^2 gcd(x, y, n)`. The affine hook is the same world: translation is diagonal in the Fourier basis, dilation permutes the modes in `(p-1)/ord(a)` cycles, and each cycle block `D - U` has determinant `prod(2 - omega^xi) - 1` and nullity at most 1. A primitive slope is the one-orbit case, order `(2^p - 2)/p`, and the 2-rank is the orbit count. Closed.

World 2. One legal diagonal on one quad has curvature set `K_* + {gamma k^2 + delta k : k in Z}`, with `gamma = d_x d_y` and `delta = d_y (x(a) - x(u))` read off the primitive generator of the centralizer. The three shapes in the foundry statement are the cases `pi(u) = 0`, `d_y = 0`, and `d_x = 0`. The Heron difference is the expanded polynomial, and it does not control the perimeter: `a = b = c = d = 0`, `p = 1`, `q = -1` has Heron difference `0` and perimeter sums `2` and `-2`. No closed triangulation and no flip Jacobian was submitted.

World 3. The Fricke evaluation is the identity `det(M - I) = det(M) - tr(M) + 1` plus clearing denominators with adjugates. The odd-word trace law is `A^2 ≡ B^2 ≡ -I` in `SL_2(F_3)`, four odd classes, each squaring to `-I`. Max-plus synchronization length was not submitted.

## Witnesses that keep the kills sharp

| witness | kills the hope that |
| --- | --- |
| `k(k-1)` misses `1`; old diagonal `(0,-1,-3)` | the quadratic phase is all of `Z` |
| horizontal legal set `{0}` misses `K_old = -3`; illegal `(0,1,0)` has curvature `1` | rigidity holds for illegal diagonals |
| primitive `(1,1)` hits `-1`; steps of `(2,2)` miss it | a non-reduced direction is enough |
| weights `-3,-1,0,1,2,6` scale the same polynomial | the coefficient `1` is special |
| opposite curvatures `14` and `22` | the formula is cocycle-blind; the swap isomorphism explains the opposite law |
| zero cocycle curvature `7` for two different diagonals | a trivial extension still has an obstruction |
| `M = [[2,0],[0,1]]`: `det(M-I) = 0`, `2-tr(M) = -1` | the Fricke line survives outside `SL_2` |
| `tr(A^2) = 7`; other generator trace `2` | odd-word divisibility is an integral law for every pair |
| `n = 6` factors `36, 36, 216, 216` | the count matrix hides torsion beyond the divisor diagonal |
| `p = 7`, `a = 2`: `Z/2 x Z/8`, order `16`, Lyndon count `18`, two-rank `2` | a proper linear part is the primitive-root group |
| `p = 5`, edges `x -> x+1` and `x -> x+2`: `Z/11`, two-rank `0` | a pair of translations obeys the dilation formula |
| `n = 9`, `a = 2`: `Z/2 x Z/24`, order `48`; `510` is not divisible by `9` | the prime-field orbit is a theorem on `Z/9Z` |
| `n = 9`, `a = 4`: `c = 0` gives `Z/19`, `c = 1` gives order `112` | `b` and `c` drop out when `a - 1` is not a unit |

## Not on the map

Miner tables: absent. No score.

These three were named and not submitted, so they are open and unscored:

- Smith form of `I` minus a sum of non-commuting left translations on `Aff(Z/nZ)`, `D_n`, `Heis(Z/pZ)`, or `SL_2(F_p)`.
- Smith form of a coupled edge-face Jacobian on a closed triangulation, tracked across 2-3 and 1-4 Pachner moves.
- Exact max-plus synchronization threshold against the Smith form of a non-commuting integer semigroup.

Scoring condition for the first of these, which is the one that can actually move: the frequency graph is not a disjoint union of cycles with constant off-diagonal weight. Two affine generators on `F_p` are the killed hook. The same table carries the commuting specialization and the abelianization, or the deletion of one generator. An extra torsion factor that disappears in one of those controls is eligible for `N1`. It is `N2` only if the factor is not a divisor, a gcd of displacements, an orbit count `(p-1)/ord(a)`, a cyclotomic value, or a Lucas or Fibonacci recurrence of a `2 x 2` transfer matrix, and the necessity witness is a one-parameter degeneration in which that factor dies.

`SURVIVED_N1_SHARP`: none.

`GENUINE_UNNAMED_DISCOVERY_N2`: none.
