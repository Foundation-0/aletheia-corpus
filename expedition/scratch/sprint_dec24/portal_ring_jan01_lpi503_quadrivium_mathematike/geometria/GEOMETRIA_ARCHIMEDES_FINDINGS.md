# LPI-503 Geōmetria — exact receipts

Probe: `geometria/probe_lpi503.py`. Arithmetic is `int` / `fractions.Fraction` except the circle-chart rate table and the Machin comparison target, which use `decimal.Decimal` precision 80. Last full run printed `ALL ASSERTS PASSED`. The Machin string is a comparison target, not a rational identity.

Neon `#9146` figures `1.90e-4` and `5.38e-13` are peer citations. This run’s circle numbers are the Decimal rows below. `17152` is published-count arithmetic (Chung–Graham / Cutler), not a tiling re-enumeration. No live `G_7` of Swarm AM is computed; the Veronese section is an exact rational analogue.

## 1. Eudoxus

Cross-identity on positive rationals: `(ma−nb)d − b(mc−nd) = m(ad−bc)`. Witness `2:3` vs `3:5`: cross `ad−bc = 1`, first equimultiple `(m,n) = (3,2)`, signs `(0,−1)`.

`√2` is not rational: `v2(p²)` is even and `v2(2q²)` is odd for every positive integer pair.

Dedekind cut on `Q>0`, denominators `q ≤ 200`: `239/169 < √2 < 99/70`, gap `1/11830`. Pell norms `h²−2k²`: first `−1` is `1/1`, first `+1` is `3/2`.

Parabola `y = x²` on `[0,1]`. Inscribed triangle `T = 1/8`, segment area `1/6 = 4T/3`. Dyadic triangle sum through `K = 6` is `1365/8192 = (1/6)(1−4^{−6})`. Error after `K` steps is exactly `(1/6)·4^{−K}`. Successive trapezoid errors on the same graph, `n = 2^k`:

| n | error |
|---|---|
| 1 | 1/6 |
| 2 | 1/24 |
| 4 | 1/96 |
| 8 | 1/384 |
| 16 | 1/1536 |
| 32 | 1/6144 |
| 64 | 1/24576 |
| 128 | 1/98304 |

Each ratio is exactly `4`.

## 2. Method vs Cavalieri vs Tupu

Segment area `1/6`, comparison triangle `1/8`, ratio `4/3`. Moments `1/12` and `1/16`, ratio `4/3`. Both barycenters are `x = 1/2`, so the moment identity reproduces the area ratio.

Vertical slice ratios `ℓ_S/ℓ_T` at `x = k/8` are `7/4, 3/2, 5/4, 1, 5/4, 3/2, 7/4`. Cavalieri’s constant-ratio hypothesis fails on this pair. A control family with constant slice ratio `2` has area ratio `2` and zero remainder.

Right-Riemann sums keep area ratio equal to moment ratio at every tested `N`: `N=4 → 5/4`, `N=16 → 85/64`, `N=64 → 1365/1024`.

Equidistant-`x` trapezoids on `√(1−x²)` over `[0,1]` (quarter circle) have empirical exponent `α → 1.5000` and successive-error ratio `→ 2.828` (endpoint `h^{3/2}`). Tupu `x = 1−u²`, integrand `2u²√(2−u²)`, restores ratio `→ 4` and `α → 2`.

| n | cart error | cart ratio | cart α | tupu error | tupu ratio | tupu α |
|---|---|---|---|---|---|---|
| 128 | 2.029653e-4 | 2.827750 | 1.4997 | 1.017277e-5 | 4.000293 | 2.0001 |
| 2048 | 3.172045e-6 | 2.828385 | 1.5000 | 3.973643e-8 | 4.000001 | 2.0000 |

`n=128` cartesian error `2.029653e-4` sits on the same shelf as the cited neon/`#9146` stall `1.90e-4`. The angular HM–GM width ratio on the circle (section 3) reaches `4.000000` by `n = 12288`. The obstruction is the equidistant-`x` node set. The circle is smooth, and a Markov mean-value bound would allow a faster `L1` rate than `α = 3/2`.

## 3. HM–GM enclosure and Liu Hui

Historical seeds: `265² = 70225 < 3·153² = 70227`, `1351² = 1825201 > 3·780² = 1825200`. Recurrence `P_{2n} = 2 P_n p_n / (P_n + p_n)`, `p_{2n} = √(P_{2n} p_n)`, started from the hexagon, bracketed by rational interval arithmetic plus integer `isqrt` at scale `10^24`.

Certified `n = 96`:

`3.141031950891 < π < 3.142714599645`, width `1.682649e-3`,

and `223/71 < lower < upper < 22/7`.

Width ratios of the decimal enclosure: `n=12 → 4.235981`, then `4.053140, 4.012957, 4.003219, …`, `n=12288 → 4.000000`.

Liu Hui extrapolation `b + (b − b_prev)/3` undershoots `π`. At `n=96` the signed error is `−1.200847e-7`, about `1.40e4` times smaller than the raw width. At `n=6144` the signed error is `−7.158520e-15`. Fraction widths match Decimal widths through `n=6144`.

## 4. Stomachion

Suter construction on the square of side `12` (area `144`). Fourteen polygons, shoelace areas `[3, 3, 6, 6, 6, 6, 9, 12, 12, 12, 12, 12, 21, 24]`, sum `144`.

| piece | area | fraction of the square |
|---|---|---|
| KHT, NCO | 3 | 1/48 |
| BKH, EFQ, GCQ, ZLF | 6 | 1/24 |
| GNC | 9 | 1/16 |
| ABM, ALZ, BML, EQG, FQCZ | 12 | 1/12 |
| LFEHT | 21 | 7/48 |
| DOCZ | 24 | 1/6 |

Pick’s theorem `A = I + B/2 − 1` holds on every piece (boundary count = sum of edge gcds). On the `13×13` lattice, no point lies in two interiors.

Squared-edge congruence: `EFQ ≅ ZLF` with edges² `(8, 20, 36)`; `ALZ ≅ EQG` with edges² `(20, 32, 36)`. The two area-`3` triangles `KHT` and `NCO` are not congruent.

Asserted integer identities on the published counts, without re-counting tilings: `17152 = 64·268 = 32·536 = 8·2144`, and `2144 = 8·268`, `536 = 2·268`. Two congruence pairs are present in the dissection. The published factor is a single `2`, so this script does not derive `536 = 2·268` from those pairs.

## 5. Cattle problem

Seven homogeneous equations in `W,X,Y,Z,w,x,y,z`. Minimal positive solution:

`W=10366482`, `X=7460514`, `Y=7358060`, `Z=4149387`, `w=7206360`, `x=4893246`, `y=3515820`, `z=5439213`, total `50389082`.

`W+X = 17826996 = 2²·4456749` is not a square. `Y+Z = 11507447`, and `8(Y+Z)+1 = 92059577` is not a square. The Pell step is required.

Raw discriminant `8·ker(W+X)·(Y+Z) = 410286423278424 = 9314² · 4729494`. Factorization: `D0 = 4729494 = 2·3·7·11·29·353`. The square and triangular conditions are the Pell equation `s² − 4729494 (9314 t)² = 1`. The brief equation is the square-free kernel of that discriminant.

Continued fraction of `√4729494` (integer arithmetic): `a0 = 2174`, period length `92` (start index `1`), repeating block a palindrome, last partial quotient `4348 = 2·a0`. Head `[2174, 1, 2, 1, 5, 2, 25, 3]`, tail `[1, 2, 1, 4348]`. Fundamental solution at convergent index `91`:

`t = 109931986732829734979866232821433543901088049` (45 digits),

`u = 50549485234315033074477819735540408986340` (41 digits),

`t² − D0 u² = 1`. Chakravāla reaches the same unit in `59` steps. `t.bit_length = 147`, so `log2(t + u√D0) = log2(2t) − ε` and the unit is `< 2t` (148-bit upper). Arnold sail: length `92`, max partial `4348`, sum of partial quotients `4788`.

Sanity compression, same solvers: `D=2` period `1`, convergent index `1`, chakravāla `1` step, solution `(3,2)`. `D=13` period `5` (odd), convergent index `9`, chakravāla `3` steps, solution `(649,180)` (`18/5` at the end of the first period has norm `−1`). `D=61` period `11`, convergent index `21`, chakravāla `7` steps, solution `(1766319049, 226153980)`.

Amthor reduction, derived: `f = 9314 = 2·4657`, `gcd(f,u) = 2`, `D_big = f²·D0` has 15 digits. `Legendre(D0/4657) = 4656 ≡ −1 (mod 4657)`. Smallest `e` with the `y`-coefficient of the unit to the power `e` congruent to `0` mod `4657` is `e = 2329`. The full power has `A` of `103273` digits and `B` of `103270` digits, `A² − D0 B² = 1`, and both `4657` and `9314` divide `B`. Then `T = A`, `U = B/9314` solve `T² − (9314²·4729494) U² = 1`. Minimal herd multiplier `k = ker(W+X)·U² = 4456749·U²`. The herd `k·50389082` has `206545` digits, head `776027140648`, tail `55081800`. Certificates without expanding the two herd squares as the only check: `wx_sqrt = sqWX·kerWX·U` satisfies `wx_sqrt² = k·(W+X)`, and `8·k·(Y+Z)+1 = T²`.

## 6. Pappus over R, H, O

Affine chart: lines from `y=0` to `y=1`, left-inverse right scalars. Neon’s points.

- Over `R`: defect `(0,0,0,0)`.
- Over `H`, points `a = [0, 1, 2+i]`, `b = [j, 2j+k, 1+3k]`: defect `(12/65, −4/65, 6/65, −18/65)`.
- `[i,j] = 2k`.
- Same points inside the Cayley–Dickson octonions reproduce that `H` defect in the first quaternion slot and `0` in the second.
- Quaternion associator `(ij)k − i(jk) = 0`.
- Octonion associator `(e1 e2)e4 − e1(e2 e4) = ((0,0,0,0),(0,0,0,2))`.
- Adding `e4` to `a3` produces a nonzero octonion defect `((24/49, −48/343, 40/343, −8/49), (−268/1029, 41/343, 337/1029, 187/1029))`.

`H` associative implies the Desargues algebra holds; the octonion associator is nonzero, so the identifying identity fails. Homogeneous `det(X,Y,Z) = 0` over `Q` for homothetic triangles and for unequal scales. The `y=0`/`y=1` chart is not a general Desargues configuration engine over `O`. Pappus over `R` is field-blind. The noncommutativity witness is the exact `H` defect and `[i,j] = 2k`.

## 7. Apollonius polarity, Sylvester, Veronese, cross-ratio

A symmetric `3×3` with nonzero determinant is empty if and only if every leading principal minor of `M` or of `−M` is positive; otherwise it is nonempty.

| matrix | type | det | leading minors |
|---|---|---|---|
| Klein `diag(1,1,−1)` | nonempty | −1 | 1, 1, −1 |
| empty `diag(1,1,1)` | empty | +1 | 1, 1, 1 |
| projective parabola | nonempty | 1/4 | −1, 0, 1/4 |

A zero intermediate leading minor does not mean degenerate when the full determinant is nonzero. Ellipse, parabola, and hyperbola are one projective type over `R`; affine type is the intersection with the line at infinity. `det(−I) = −1 = det(Klein)`, so the sign of the determinant is not a scale-invariant separator of the Klein disk from the empty conic. Sylvester definiteness is the separator. Pole–polar reciprocity on the Klein form is exact for `p = (1,1,3)`, `q = (3,0,1)`.

Rank-1 `xxᵀ` has determinant `0` and every `2×2` minor `0`. `diag(1,−1,0)` has determinant `0` and a nonzero `2×2` minor. Determinant zero is necessary for a rank-1 Veronese point and not sufficient; the `2×2`-minor ideal cuts rank 1 out of that hypersurface.

Six Pythagorean points `(3,4,5), (5,12,13), (8,15,17), (7,24,25), (20,21,29), (9,40,41)` on `x²+y²=z²`: Veronese rows `(x²,y²,z²,xy,xz,yz)`, determinant `0`. Six off-conic points `(0,0,1), (1,0,1), (0,1,1), (1,1,1), (2,1,1), (1,2,1)`: determinant `4`.

Pencil `det(Klein + λ·parabola) = (1/4)λ³ − (1/4)λ² + λ − 1`, discriminant `−25/16` (exactly one real degenerate member).

Cross-ratio of `(0, 1, 3, 7)` is `9/7`. Under the Möbius map `(2t+1)/(t+3)` the images are `1/3, 3/4, 7/6, 3/2` and the cross-ratio stays `9/7`. The exact Cayley–Klein invariant handed to a Poincaré/Beltrami–Klein embedding is this rational cross-ratio. `(1/2)|log|` is its metric image.
