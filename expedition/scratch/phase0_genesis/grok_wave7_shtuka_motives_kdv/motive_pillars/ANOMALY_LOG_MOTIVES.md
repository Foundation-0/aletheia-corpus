# Anomaly log: integral Cartier windows and nodal trace lattices

Machine check: `python3 -I -B motive_pillars/mine_motive_anomalies.py`.
The same summary is produced by `python3 -I -O -B` and by `python3 -I -B -W error`.
The script uses `int` and `fractions.Fraction` only. It contains no `assert` statement.
Full dump: `motive_pillars/witnesses_motive.json`.

Two integral cokernels are recorded. Both are zero after tensoring with `Q`. The first is also zero after tensoring with `Z/nZ` on an explicit set of witnesses.

## A. Cartier window of `y^2 = x^5 + t x + 1`

For odd `n ≥ 3` let `m = (n-1)/2` and let `P = (x^5 + t x + 1)^m`.
The integral Cartier window is the `2×2` matrix over `Z`

```
C_n(t) = [ [x^{n-1}]P    [x^{2n-1}]P ]
         [ [x^{n-2}]P    [x^{2n-2}]P ]
```

No reduction modulo `n` is used. The Smith form is the invariant-factor list of this integer matrix. Its cokernel is torsion when `det ≠ 0`, and that torsion is zero in `Q^2`.

The content `γ_n` is the gcd of every integer coefficient of the four entry polynomials in `Z[t]`. It divides the first invariant factor of every nonzero specialization `C_n(t)`.

### A1. Mod-5 wall at `t = 0` (every odd `n ≥ 3`)

`P` at `t = 0` is `(x^5 + 1)^m`, so every exponent that occurs is divisible by 5. The four windows meet that support only for `n mod 5 ∈ {1, 2, 3}`.

| `n mod 5` | `C_n(0)` | Smith form |
| --- | --- | --- |
| `0` or `4` | zero matrix | `[]` (cokernel `Z^2`, torsion subgroup `0`) |
| `1` | `diag( binom(m, 2m/5), binom(m, 4m/5) )` | `[gcd, lcm]` of those two binomials |
| `2` | only the bottom-left entry `binom(m, (2m-1)/5)` | `[that binomial]` |
| `3` | only the top-right entry `binom(m, (4m+1)/5)` | `[that binomial]` |

Checked against the expanded polynomial for every odd `n` from 3 through 121.

Samples:

| `n` | `n mod 5` | Smith form at `t = 0` | `γ_n` |
| --- | --- | --- | --- |
| 5 | 0 | `[]` | 0 (identically zero for every `t`) |
| 7 | 2 | `[3]` | 3 |
| 9 | 4 | `[]` | 4 |
| 11 | 1 | `[5, 10]` | 5 |
| 13 | 3 | `[6]` | 6 |
| 15 | 0 | `[]` | 105 |
| 17 | 2 | `[56]` | 28 |
| 19 | 4 | `[]` | 12 |
| 25 | 0 | `[]` | 110 |
| 29 | 4 | `[]` | 273 |
| 31 | 1 | `[455, 5005]` | 91 |
| 49 | 4 | `[]` | 506 |
| 121 | 1 | `[11759318025, 4290234110378518575]` | 9521715 |

`n = 121 = 11^2` is already a gap at `t = 0`: `gcd(det, 121) = 1`, so the cokernel of the diagonal binomial matrix dies modulo 121 and over `Q`, and the first invariant factor is `11759318025`.

### A2. Monomial levels, closed Smith forms

A level `n` is monomial when each of the four windows contains at most one pair `(α, β)` with `5α + β` equal to the window exponent and `α + β ≤ m`. The only such odd `n` are

`3, 5, 7, 9, 11, 13, 15`.

For `m ≥ 20` the window `x^{2m}` alone has at least three solutions: the number of admissible `α` is `floor(2m/5) - ceil(m/4) + 1 > 3m/20 - 1 ≥ 2`, hence at least 3. Every odd `n ≤ 39` was expanded directly. There is no further monomial level.

| `n` | matrix | Smith form |
| --- | --- | --- |
| 3 | `[[0, 1], [t, 0]]` | `t = 0`: `[1]`. Else `[1, abs(t)]` |
| 5 | zero | `[]` for every `t` |
| 7 | `[[6t, 0], [3, 0]]` | `[3]` for every `t` |
| 9 | `[[4 t^3, 0], [12 t^2, 4 t]]` | `t = 0`: `[]`. Else `[4 abs(t), 4 abs(t)^3]` |
| 11 | `[[10, 5t], [5 t^4, 5]]` | `[5, 5 abs(t^5 - 2)]` for every `t` |
| 13 | `[[90 t^2, 6], [60 t, 0]]` | `t = 0`: `[6]`. Else `[6, 60 abs(t)]` |
| 15 | `[[105 t^4, 0], [210 t^3, 0]]` | `t = 0`: `[]`. Else `[105 abs(t)^3 gcd(t, 2)]` |

The `t = 0` row is the control. For `n ≡ 0 or 4 (mod 5)` the torsion subgroup is `0` at `t = 0` and jumps as soon as `t ≠ 0`. For `n = 7` the torsion `Z/3` does not move with `t`, and `det` stays `0`. For `n = 13` the factor `Z/6` stays and the factor `Z/(60 abs(t))` is the part that vanishes at `t = 0`.

### A3. Gap: nontrivial over `Z`, zero over `Q` and over `Z/nZ`

For a `2×2` integer matrix with `det ≠ 0` and Smith form `[d1, d2]`, the inverse over `Q` has denominator lcm `d2`. Reason: the adjugate entries are the original entries up to sign and order, their gcd is `d1`, and `abs(det) = d1 d2`, so the reduced denominators of `(adjugate)/det` have lcm `d2`.

If also `gcd(det, n) = 1`, then `C_n(t)` lies in `GL(2, Z/nZ)`, so

`coker ⊗ Z/nZ = 0` and `coker ⊗ Q = 0`,

while `coker ≅ Z/d1 × Z/d2` with `d1 > 1`. The torsion is non-cyclic and meets neither `Q` nor `Z/nZ`.

Minimal witnesses (`t = 1`):

| label | `n` | matrix | det | Smith form | coker | `gcd(det, n)` |
| --- | --- | --- | --- | --- | --- | --- |
| W1 | 9 | `[[4, 0], [12, 4]]` | 16 | `[4, 4]` | `(Z/4)^2` | 1 |
| W2 | 11 | `[[10, 5], [5, 5]]` | 25 | `[5, 5]` | `(Z/5)^2` | 1 |
| W3 | 13 | `[[90, 6], [60, 0]]` | -360 | `[6, 60]` | `Z/6 × Z/60` | 1 |
| W4 | 19 | `[[1680, 36], [1296, 72]]` | 74304 | `[12, 6192]` | `Z/12 × Z/6192` | 1 |
| W5 | 27 | `[[70356, 286], [91663, 858]]` | 34149830 | `[143, 238810]` | `Z/143 × Z/238810` | 1 |
| W6 | 33 | `[[1803620, 560], [2119936, 1820]]` | 2095424240 | `[28, 74836580]` | `Z/28 × Z/74836580` | 1 |
| W7 | 43 | `[[439635300, 26334], [425924919, 101745]]` | 33514386781554 | `[57, 587971697922]` | `Z/57 × Z/587971697922` | 1 |

W1 inverse: `[[1/4, 0], [-3/4, 1/4]]`. Denominator lcm `4`, equal to `d2`.
W1 control: `C_9(0) = 0`, torsion subgroup `0`. At `t = 1` the torsion is `(Z/4)^2`.

W3 control: `C_13(0) = [[0, 6], [0, 0]]`, Smith form `[6]`, coker `Z/6 × Z`. The summand `Z/60` is present only for `t ≠ 0`.

Out of sample, same `t`-set `{0, ±1, 2, 3, 5}`, every odd prime from 11 through 113 has at least one gap hit. Further gap moduli in that scan: `9, 27, 33, 51, 81, 93, 99, 121`. In particular `81 = 3^4` at `t = 1` has Smith form `[11951, 344933428118327272524014]` with `11951 = 17·19·37` coprime to 81, and `121 = 11^2` is a gap at both `t = 0` and `t = 1`.

Not gaps on this `t`-set (so the statement is not "every odd `n`"): `3, 5, 7, 15, 21, 25, 35, 39, 45, 49, 55, 57, 63, 65, 69, 75, 77, 85, 87, 91, 95, 105, 111, 115, 117, 119`. Boundary laws, already closed: `n = 3` can be in `GL(2, Z)` (`t = ±1`, Smith form `[1, 1]`) or can have cyclic cokernel `Z/|t|` with first factor `1`. `n = 5` is the zero matrix. `n = 7` has `det = 0` and rigid cokernel torsion `Z/3`.

`γ_n > 1` for every odd `n` from 7 through 121, so on that range every nonzero `C_n(t)` has first invariant factor at least `γ_n`. Values at the witnesses: `γ_9 = 4`, `γ_11 = 5`, `γ_13 = 6`, `γ_19 = 12`, `γ_27 = 143 = 11·13`, `γ_33 = 28`, `γ_43 = 57 = 3·19`, `γ_49 = 506 = 2·11·23`, `γ_81 = 11951`, `γ_121 = 9521715 = 3·5·7·29·53·59`. No closed form for `γ_n` is claimed.

Prime-square contrast, `t = 1`: `n = 25` has `gcd(det, 25) = 25` and Smith form `[110, 69740]`. `n = 49` has `gcd(det, 49) = 7` and Smith form `[506, 1517338260284]`. Here `n` divides a power of `det`, so the cokernel is visible modulo a prime divisor of `n`. The prime-to-`n` part of `d1` is still present (`22` inside `110`, and `506` itself is coprime to 7).

## B. Hasse jet on the same exponents

Let `θ_k` be the `k`-th Hasse derivative, `θ_k(∑ a_i x^i) = ∑ a_i binom(i, k) x^{i-k}`.
The jet `J_n(t)` is the `4×4` matrix with rows `E ∈ {n-2, n-1, 2n-2, 2n-1}` and columns `k = 0, 1, 2, 3`,

`J(E, k) = binom(E+k, k) · [x^{E+k}] P`.

Column `k = 0` is the Cartier window, reordered by exponent. Smith forms below were recomputed from the gcd of minors (determinantal divisors) and agree with the elimination Smith form.

On the wall `t = 0` and `n ≡ 0 or 4 (mod 5)`, column `k = 0` is zero, so the Cartier cokernel is torsion-free, but the jet is not:

| `n` | Cartier Smith form at `t = 0` | jet Smith form at `t = 0` |
| --- | --- | --- |
| 5 | `[]` for every `t`, not only `t = 0` | `[5, 10]` |
| 9 | `[]` | `[30, 540]` |
| 15 | `[]` | `[105, 105]` |
| 19 | `[]` | `[3420, 47880]` |
| 25 | `[]` | `[1650, 3300]` |
| 29 | `[]` | `[13195, 5225220]` |
| 35 | `[]` | `[4760, 4760]` |
| 39 | `[]` | `[503880, 117907920]` |
| 45 | `[]` | `[329175, 658350]` |

Hand reduction of the `n = 9`, `t = 0` jet: the only nonzero entries are `270, 720, 1140`, the gcd of entries is `30`, and the gcd of the `2×2` minors is `16200`, so the Smith form is `[30, 540]`.

At the bad level `n = 5`, `t = 1`, the Cartier matrix is still zero and the jet Smith form is `[5, 10, 120]`. The derivative columns carry torsion the Cartier window does not see.

Off the wall the jet can be full rank while its first factor is smaller than the Cartier first factor. At `n = 9`, `t = 1` the jet Smith form is `[2, 4, 60, 82080]` and the Cartier Smith form is `[4, 4]`.

## C. Nodal and cuspidal trace Gram

For `δ ∈ Z` let `f = x^2 (x - δ) = x^3 - δ x^2`. On the basis `1, x, x^2` the trace Gram of `Z[x]/(f)` is

```
[ 3      δ     δ^2 ]
[ δ     δ^2    δ^3 ]
[ δ^2   δ^3    δ^4 ]
```

Row and column operations clear the last row and column and leave the block `[[3, δ], [δ, δ^2]]`. Its entry gcd is `gcd(3, δ)` and its determinant is `2 δ^2`. Therefore the positive Smith factors are

`[ gcd(3, δ),  2 δ^2 / gcd(3, δ) ]`

with zeros omitted. At `δ = 0` this is `[3]`: the cuspidal residual `Z/3`, plus a free summand of rank 2. For `δ ≠ 0` the torsion order is `2 δ^2`, and the first factor jumps from `1` to `3` exactly when `3 | δ`.

| `δ` | Smith form | torsion |
| --- | --- | --- |
| 0 | `[3]` | `Z/3` |
| 1 | `[1, 2]` | `Z/2` |
| 2 | `[1, 8]` | `Z/8` |
| 3 | `[3, 6]` | `Z/3 × Z/6` |
| 6 | `[3, 24]` | `Z/3 × Z/24` |
| 9 | `[3, 54]` | `Z/3 × Z/54` |

Translating the double root, `f = (x - r)^2 (x - s)`, changes basis by a unitriangular matrix of determinant `1`. Congruence by an element of `GL(3, Z)` preserves the Smith form, so the same list depends only on `δ = s - r`. Checked for the pairs `(-4, -1), (-2, 4), (1, -2), (3, 6), (5, 2), (-3, 0)` and for every `δ` from `-12` through `12`, plus `15, 18, 24, 27`.

The discriminant of `f` is `0` on this whole family, so the rank drop is visible over `Q`. The torsion subgroup is not.

### Same discriminant, two Smith forms

Inside the coefficient box `a, b, c ∈ [-12, 12]`, the smallest absolute discriminant attained by two non-isomorphic trace cokernels is `32`.

| polynomial | `(a, b, c)` | disc | Smith form | torsion |
| --- | --- | --- | --- | --- |
| `x^3 - 4 x^2 + 2 x` | `(-4, 2, 0)` | 32 | `[1, 4, 8]` | `Z/4 × Z/8` |
| `x^3 - 6 x^2 + x` | `(-6, 1, 0)` | 32 | `[1, 2, 16]` | `Z/2 × Z/16` |

Both pairings are nondegenerate over `Q` (discriminant `32 ≠ 0`). The torsion subgroups have the same order and are not isomorphic: one has exponent `16`, the other has exponent `8`. The discriminant integer does not determine the invariant factors.

## What is not claimed

No formula is claimed for `γ_n` beyond the divisibility `γ_n | d1(C_n(t))` and the table through `n = 121`.
No claim is made that every odd composite is a gap. The no-hit list above is exactly the `t`-set `{0, ±1, 2, 3, 5}`.
The Hasse-jet Smith forms are proved for the tabulated `n` by determinantal divisors, not by a general closed form.
The node law is the trace Gram of a monogenic cubic with a double root. It is not a claim about the maximal order of a number field.
