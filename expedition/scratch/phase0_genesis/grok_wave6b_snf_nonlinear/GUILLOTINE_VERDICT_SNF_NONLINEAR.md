# Guillotine verdict — SNF / kink / Euler

Independent certificate: `guillotine_snf_nonlinear.py`. Exact integers, stdlib only, zero bare `assert`s, zero floats. Three isolated runs (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) exit 0 with byte-identical stdout, SHA-256 `3c929bdff77adc82ddd807b5465b020fbe37e92e6cead5e45c620dd2c84ceb96`. Smith forms below are certified by unimodular `P, Q` with `P A Q` equal to the diagonal, and by rank modulo `2, 3, 5, 7`.

`SURVIVED_N2` count: **0**.

| Candidate | Verdict | Minimal certificate |
| --- | --- | --- |
| K1 primitive-root torsion `(L_p-1)/p` and layer product | `KILLED_N0` | Symbol resultant of `S-S^{-1}` on a 1-generator multiplicative cycle |
| K1 power-of-two Mersenne product | `FALSIFIED` | `n=32`, `a=2`, torsion `987`, prediction `315` |
| K1 doubling `τ(2m)=L_m τ(m)` | `KILLED_N0` | Holds through `m=35`; multiplier is the same symbol product |
| K1 constant kernel of `L` and `M` | `KILLED_N0` | Row-sum zero |
| K1 `M_{a,b}` closed law | none stated | No zero-parameter formula was claimed |
| K2 terminal charge, parity descent, Jacobsthal spine | `KILLED_N0` | Branch determinants `-2` and `+2`; box `0..80` matches iteration |
| K2 escape for `k>=3` | `KILLED_N0` | Linear Lyapunov `N=ka+b`; only periodic point is `(0,0)` |
| K2 stress 2-cycle | `KILLED_N0` | Explicit vectors; same vectors fail at `n=4` |
| K3 integral Jacobi ideal `(n)` | `KILLED_N0` | Polynomial Jacobiator is `0`; witness `J=-n` |
| K3 mode ideal `gcd(m1,m2,n)` with corner `n-1` | `TIGHTENED` | `n=2`, mode `(0,0)`, ideal `(0)`, prediction `2` |
| K3 center order `∏ gcd(i1,i2,n)` | `KILLED_N0` | Elementary annihilator count |
| K3 printed abelianization `(n-1)|Z|` as a mod-`n` order | `FALSIFIED` | `n=5`: printed `20`, bracket quotient order `5` |

## K1

`L_α` kills the constant vector for every tested `(n,α)`. The same is true of `M_{a,b}`. That is the row-sum relation. Pure `S-S^{-1}` and pure `I-D_α` are torsion-free on `n ∈ {9,12,15,16,25,27,32}`: every invariant factor is `1`. Torsion appears only in the sum, and the closed forms that were actually checked are cyclotomic resultants of the circulant symbol.

In `Z[x]/(x^n-1)` the element `∏_{k=1}^{n-1} (1 + x^k - x^{-k})` minus `L_n` (n odd) or `L_n-2` (n even) is divisible by the cyclotomic polynomial `Φ_n`. Checked exactly for `n ∈ {5,7,8,9,15,16,25,32}`. So

`∏_{k=1}^{n-1} (1 + ζ^k - ζ^{-k}) = L_n` for odd `n`, and `L_n-2` for even `n`.

When `α` is a primitive root modulo the odd prime `p`, multiplication by `α` is one cycle on `F_p^*`. The Fourier matrix of `L_α` on that cycle is diagonal-plus-cycle for this symbol, and the certified torsion is the integer `(L_p-1)/p`, with a single nontrivial invariant factor. That is the banned 1-generator determinant. It does match, including roots outside `{2,3,4}`:

- `p=7`, `α=3`: factors `[4]`, and `(L_7-1)/7=4`.
- `p=11`, `α=6` and `α=7`: factors `[18]`, and `(L_11-1)/11=18`.
- `p=17`, `α=3`: factors `[210]`.

Dropping primitivity changes the answer. Smallest product counterexample inside the miner parameter set: `n=5`, `α=4` (order `2`, not `4`). Certified torsion `1`. `(L_5-1)/5=2`. Next structural counterexample: `n=17`, `α=2` (order `8`, not `16`). Certified nontrivial factors `10 | 20`, torsion `200`. `(L_17-1)/17=210`.

The product can agree while cyclicity fails. Smallest case: `n=7`, `α=2`. Torsion `4=(L_7-1)/7`, nontrivial factors `2 | 2`.

The layer product `∏_{d|n, d>1} (Q(d)-1) / n`, with `Q` the Möbius primitive part of Lucas, is the same resultant split by divisors. It matches the torsion product when `α` is a primitive root at every divisor (still one multiplicative generator):

- `n=25=5^2`, `α=2`: product `6100`, nontrivial factors `2 | 3050`.
- `n=27=3^3`, `α=2`: product `11556`, nontrivial factors `6 | 1926`.

Cyclicity does not survive `p^2`. The product law is the resultant, so it stays `KILLED_N0`.

Doubling for odd `m`, `τ(L_2, 2m) = L_m · τ(L_2, m)`, is the same identity in another shape. Certified:

- `m=7`: `4 * 29 = 116`
- `m=15`: `80 * 1364 = 109120`
- `m=25`: `6100 * 167761 = 1023342100`
- `m=35`: `517664 * 20633239 = 10681085033696`

`KILLED_N0`.

The power-of-two Mersenne product (empty product `1` at `n=4`, then multiply by `2^j-1` for `j=2..k-1`) matches `n=4,8,16` and dies at the next power.

Minimal counterexample: `n=32`, `α=2`. Certified Smith torsion `987`, one nontrivial factor `987 = 3·7·47 = L_2 L_4 L_8`. Mersenne prediction `3·7·15 = 315`.

At `n=64` the certified torsion is `2178309 = L_2 L_4 L_8 L_16`, while the Mersenne prediction is `9765`. The repaired product `∏_{j=1}^{k-2} L_{2^j}` is again Lucas. `FALSIFIED` for the stated product; the repair is `KILLED_N0`.

No zero-parameter law was stated for `M_{a,b}`. Constants lie in the kernel. Sample torsion is real and parameter-dependent (for instance `M_{4,6}` at `n=25` has torsion `139`), and that sample is not a theorem.

One computed value sits outside every stated Lucas formula and is therefore not killed by those formulas, and it is also not a claimed law: `n=25`, `α=4`, cyclic torsion `3001`, while the layer number for a primitive root at this modulus is `6100`.

## K2

Both branch matrices of `(a,b) ↦ (b, |2a-b|)` have determinants `-2` and `+2`:

`[[0,1],[2,-1]]` and `[[0,1],[-2,1]]`.

Any orbit that reaches a diagonal point `(m,m)` therefore satisfies `m / gcd(a_0,b_0) = 2^r`. On the box `0 ≤ a,b ≤ 80` (`6561` pairs) the parity recursion, the odd part of `gcd`, and direct iteration agree, and the only periodic orbits are those diagonal points. The Jacobsthal spine is the same recursion on an explicit family. `KILLED_N0`. The foundry verifier `verify_snf_foundry.py` checks this descent and nothing in K1 or K3.

For every integer `k≥3` and every integer seed, the second iterate lies in the nonnegative quadrant, and on that quadrant `N=ka+b` is eventually strictly increasing: if `b≤ka` the gap is `(k-2)b`, and if `b>ka` the gap is `k(b-2a)>0`. The only periodic point is `(0,0)`. Checked on `k∈{3,4,5,6,9}`, the box `0..40`, and seeds up to `10^18`. `KILLED_N0`. There is no second bounded cone.

The stress pair with values `(2,1,-1,-1,-2,…)` and `(2,0,0,-1,-2,…)` is a genuine 2-cycle for every tested `n≥5` in `{5,6,7,8,9,12,15,16,18,20,21,24,25,27,30,32,35,36}`. The same vectors at `n=4` are `a=(2,1,-1,-1)`, `b=(2,0,0,-1)`, `S(a)=b`, `S(b)=(2,1,0,-1)`. The `n≥5` cutoff is sharp, and the witness is an explicit plug-in. The `n=7` ramp `(7,6,4,3,3,2,1)` is a 2-cycle whose sum moves `26 → 25`, so the total sum is not a charge. `KILLED_N0`.

## K3

The classical Jacobiator in six indeterminates expands to the zero polynomial. Passing to representatives in `{0,…,n-1}` changes each sum by a carry in `{0,1}`, so every integral Jacobiator is a multiple of `n`. The single evaluation `J((1,0),(0,1),(n-1,1)) = -n` for every `n` from `3` through `40`, and equals `0` at `n=2`. The defect ideal is `(n)` for `n≥3`, and `(0)` at `n=2`. `KILLED_N0`.

The mode formula `d(m)=gcd(m1,m2,n)`, with the corner `(n-1,n-1)` replaced by `n-1`, is false at one point.

Minimal counterexample: `n=2`, mode `(0,0)`. Every structure constant `i1 j2 - i2 j1` with `i+j≡0` is `0`, so the generated ideal is `(0)`. The formula returns `gcd(0,0,2)=2`. `snf_k3_euler_bracket.py` exits `1` on `FAIL ideal n=2 m=(0, 0) got 0 pred 2`.

For every mode at each `n` in `{3,4,5,8,9,12,15,16,18,20,21,24,25,27,30,32,35,36}` the formula matches the brute gcd. The corner identity is the expansion `c=(n-1)(i1-i2)`. The repaired statement is elementary gcd arithmetic, so it does not clear `N2`. Verdict of the stated check: `TIGHTENED`.

The mod-`n` center has order `∏_{i} gcd(i1,i2,n)`, because the coefficient of `e_i` is annihilated exactly by that gcd. This product equals `n` for prime `n` and is strictly larger for every tested composite, including `4,9,25,27,35`. `KILLED_N0`.

`abelian_order` is defined as `(n-1)` times that product, and the script then checks the definition against itself. Read as the order of the mod-`n` bracket quotient, the claim is false. Minimal counterexample: `n=5`, center order `5`, printed abelianization `20`. Every quotient of a module of exponent `5` has order a power of `5`. The bracket-coefficient ideal of each mode is `(gcd(m1,m2,5))`, so the quotient order is `5`. `FALSIFIED`.

## Open residue

A K1 statement can still be `N2` only if it predicts the full invariant-factor list for a dilation that is not a single multiplicative generator, and the predicted integer is not a resultant of `1+ζ-ζ^{-1}`. The value `3001` at `n=25`, `α=4` is a concrete test case for any such formula. No such formula is on file.
