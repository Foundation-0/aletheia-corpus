# Layer-2 notes — Ngô δ, Hà valuation jumps, Vũ least singular value

**Layer-2 Modern Vietnamese Mathematical School (20th–21st c.).**
Phase-1 discovery only. Probe: `t0_raw/ngo_ha_vu_probe.py` (stdlib, `python3 -I -B`). Full log from the run that these numbers come from was checked against the script.

RAG rows actually opened:

- `lpi:LPI-476` — Stepanov jet bound, capacity form `N * M ≤ B`, Skolem decidability on the same architecture.
- `lean:.../StepanovShtukaSkolemMotivesBridge.lean` — 86 declarations, the jet-filtration form of that bound.
- `lpi:LPI-449` — KdV / Drinfeld shtuka / integral spectral curve.
- `portal:P547` — Alpöge Stepanov-GRH scout (the “it's also via stepanov” line). No separate node titled `definition#75` is in `epistemic_rag.sqlite`; the live row is LPI-476.
- Wave-7 `kdv_shtuka/ANOMALY_LOG_KDV.md` — sign-glide Somos-4, H-SNF table. Recomputed here, same invariant factors.

## Operator 1 — Ngô: δ bounds support codimension

Bare operator used in the probe. For a proper abelian fibration, a simple summand of `R f_* Q_ℓ` whose support is a proper closed set `Z` satisfies `codim Z ≤ δ(a)` at a generic point of `Z`, where `δ(a)` is the dimension of the affine part of the Picard fiber (toric rank plus unipotent rank). On a genus-1 spectral curve:

| fiber | Serre δ | toric rank | group of nonsingular points over `F_p` |
| --- | --- | --- | --- |
| smooth | 0 | 0 | order inside the Hasse interval |
| split node | 1 | 1 | order `p-1` (`G_m`) |
| nonsplit node | 1 | 1 | order `p+1` (norm-1 torus) |
| cusp | 1 | 0 | order `p` (`G_a`) |

### Somos-4 divisibility tracks Δ = 37

Sequence: `s_0 = s_1 = s_2 = s_3 = 1`, `s_n s_{n-4} = s_{n-1} s_{n-3} + s_{n-2}^2`. Window `n ≤ 160`.

Two Weierstrass models were counted directly:

- `E37`: `y^2 + y = x^3 - x`. Discriminant `37`.
- `E53`: `y^2 + xy + y = x^3 - x^2`. Discriminant `-53`. `(b2,b4,b6,b8) = (-3,1,1,-1)`.

For every prime `p ≤ 73` that divides at least two terms in the window, the hit indices form one arithmetic progression. The gap divides `#E(F_p)` on `E37` for **11/11** such primes. The gap divides `#E(F_p)` on `E53` for **2/11** (`p = 3`, both orders 7; `p = 61`, both orders 70).

| p | first hit | gap | `#E37` | sing 37 | `#E53` | sing 53 | gap divides `#E37` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | 5 | 7 | 7 | 0 | 7 | 0 | yes |
| 7 | 6 | 9 | 9 | 0 | 12 | 0 | yes |
| 11 | 10 | 17 | 17 | 0 | 12 | 0 | yes |
| 23 | 7 | 11 | 22 | 0 | 17 | 0 | yes |
| 41 | 27 | 51 | 51 | 0 | 36 | 0 | yes |
| 47 | 30 | 57 | 57 | 0 | 50 | 0 | yes |
| 53 | 28 | 53 | 53 | 0 | 54 | 1 | yes |
| 59 | 8 | 13 | 52 | 0 | 62 | 0 | yes |
| 61 | 19 | 35 | 70 | 0 | 70 | 0 | yes |
| 71 | 33 | 63 | 63 | 0 | 71 | 0 | yes |
| 73 | 39 | 75 | 75 | 0 | 78 | 0 | yes |

Eight gaps equal the group order on `E37`: 7, 9, 17, 51, 57, 53, 63, 75.

`E37` mod 37: one singular point `(5, 18)`, `#E_ns = 38 = p + 1`, nonsplit node, δ = 1, toric rank 1. **No term through `n = 160` is divisible by 37.**

`v_53(s_28) = 1`, and the later hits are `n ≡ 28 (mod 53)`. On `E37` this prime is smooth, `#E(F_53) = 53`, δ = 0, and the gap equals that abelian order.

`E53` mod 53, recorded because the arithmetic is real and belongs to a different isogeny class: singular point `(41, 32)`, tangent cone `v^2 + uv + 37 u^2`, discriminant `12`, Legendre symbol `-1`, nonsplit, `#E_ns = 54`, δ = 1, toric rank 1. `E53` mod 37 is smooth, `#E = 33`. The Somos gaps do not follow this model.

Primes with **zero** hits through 160 include both the δ = 1 prime 37 and smooth primes (5, 13, 17, 19, 29, 31, 43, 67). Emptiness of the hit set is not a detector of δ.

Reading: a divisibility spike of this sequence is the specialization of a generic point onto a smooth fiber, and the gap divides the specialized abelian order. That is the δ = 0 clause (the class is supported on the whole base, and it transfers). The δ = 1 fiber of the curve that actually carries the sequence contributes no prime factor in this window.

### Finite Hitchin base (char-poly coefficients)

Base `A = (A, B) ∈ F_p^2`, spectral curve `y^2 = x^3 + A x + B`. Node at the double root `r`, third root `s = -2r`. Split test: `(r - s)` is a square. Exhaustive check: 0 mismatches against the group order, on all 10 nodal fibers at `p = 11` and all 52 nodal fibers at `p = 53`.

`p = 53`, 2809 base points:

| fiber | count | orders |
| --- | --- | --- |
| smooth, δ = 0 | 2756 | every integer in the Hasse interval `[40, 68]` |
| split node, δ = 1, toric rank 1 | 26 | exactly 52 |
| nonsplit node, δ = 1, toric rank 1 | 26 | exactly 54 |
| cusp, δ = 1, toric rank 0 | 1 | exactly 53 |

Order `p - 1 = 52` occurs on 156/2756 smooth fibers and on 26/26 split nodes. δ = 1 pins the order to `{p - 1, p, p + 1}`. A smooth fiber hits those three orders only as ordinary Hasse values.

`p = 11`: 110 smooth (orders 6 through 18), 5 split (order 10), 5 nonsplit (order 12), 1 cusp (order 11).

### Wave-7 H-SNF is a corank, and the corank sits on a line

Sign-glide, same recurrence with coefficient `β + γ (-1)^n`. `c_+ = β + γ`, `c_- = β - γ`, `s = |c_+|` or `|c_-|` as in the anomaly log. Recomputed for `β ∈ [-6, 6]` on the three rays `γ ∈ {0, β, -β}`. Invariant factors match the Wave-7 table on the overlapping witnesses, including `(1,0) → H_5` ending in 10, `(1,1) →` ending in 186, `(1,-1) → H_4 = (1,2,2)` and `H_5 = (1,2,2,2,2)`.

On `c_+ = 0`, `β ≠ 0` (12 points in the square): `det H_4 = 0`, SNF of `H_4` is `(1, s, s)` (corank 1), and SNF of `H_5` is `(1, s, s, s, s)`. No prime outside `s`.

Off that line, on the rays that stay integral: `H_4` has four invariant factors (corank 0) and `H_5` grows an extra factor. Classical ray `(1,0)`: extra factor 10 = 2·5. Ray `(1,1)`: last factor 186. Those primes are disjoint from the Kodaira prime 37.

`(β, γ) = (-1, 0)` dies at `n = 8` because `c_+ = -1` and `τ_4 = 0`. Origin: SNF `(1)`.

Reading: the rank drop is the δ = 1 phenomenon, and it is supported on a codimension-1 line, which is what a δ-bound of 1 allows. The extra prime factors of `H_5` appear where the Hankel corank is 0. They move with the base point. They are not a singular-fiber spike.

## Operator 2 — Hà: Newton slope versus Strassmann versus Stepanov multiplicity

Bare operator. Over `C_p` the Newton polygon of a polynomial reads the valuation of every geometric root off the slope. Strassmann’s `N` (largest index of minimal valuation) only bounds the number of roots in `Z_p`.

`1 + 5x + 25x^2 + 5x^3 + 625x^4` at `p = 5`. Hull `(0,0), (3,1), (4,4)`. Segments: length 3, slope `1/3` (three roots of valuation `-1/3`); length 1, slope `3` (one root of valuation `-3`). Strassmann `N = 0` on the closed unit disk. The two counts agree.

`x^2 + 5` at `p = 5`. Hull `(0,1), (2,0)`, slope `-1/2`. Strassmann `N = 2`. A non-integral slope has no root in `Q_5`, so the number of `Z_5`-roots is 0. Mod 5 the polynomial is `x^2`, a double root at 0: Stepanov multiplicity `M = 2`. The lifted zero count is 0.

That is a sharpening of a Skolem/Strassmann ceiling (2 down to 0) on this polynomial. Against LPI-476’s budget `N * M ≤ B`: the multiplicity one may charge for a `Z_p`-zero, after the auxiliary polynomial is lifted, is the number of integral non-positive slopes. Here that charge is 0, while the mod-5 charge is 2. The mod-p Stepanov multiplicity itself is unchanged.

Cartan determinants, integer Bareiss:

- `D_4` star `[[2,-1,-1,-1],[-1,2,0,0],[-1,0,2,0],[-1,0,0,2]]`, det = 4.
- `E_8`: 7-chain plus one branch. det = 1 when the branch sits at node 2 or at node 4 (the two orientations of the same diagram). Neighbouring attachments give 4 or 9 or 0.

Newton polygon of `X^2 - det` at `p = 2`:

- `D_4`: hull `(0, 2), (2, 0)`, slope `-1`. Two roots of valuation 1 (`±2`).
- `E_8`: hull `(0, 0), (2, 0)`, slope `0`. Two roots of valuation 0 (units `±1`).

Both polynomials are double roots mod 2, so a mod-2 multiplicity count sees the same picture. The slopes separate ramified contact (`v_2 = 1`) from unit roots (`v_2 = 0`). This is the Hensel datum behind `v_2(det C_{D_4}) = 2` and `v_2(det C_{E_8}) = 0` in the `ZornOctonionSilicon` comparison. It sharpens contact order. The zero count in `Z_2` stays 2 on both sides.

## Operator 3 — Vũ: least singular value and GAP rank

Bare operator. An unexpectedly small `σ_min`, or an unexpectedly concentrated signed sum, forces the vectors near a low-rank generalized arithmetic progression.

### Icosahedral frame

Integer frame, one vector from each opposite pair:

`(0,1,φ), (0,1,-φ), (1,φ,0), (1,-φ,0), (φ,0,1), (-φ,0,1)`, `φ^2 = φ + 1`.

Pairwise products, as `a + b φ`: `{-φ, φ, 2+φ}`. The Z-module they generate has rank 2.

All 20 triples have nonzero Gram determinant over `Z[φ]`. The minimal Gram eigenvalue is `2 - φ`, attained on triple `(0,1,2)`. The characteristic polynomial of that Gram was evaluated in `Z[φ]` at `2 - φ` and returned `(0,0)`. Trace `(6,3)`, middle coefficient `(12,12)`, determinant `(4,4) = 4(1+φ)`.

Each vector has norm squared `2 + φ`. The least eigenvalue of the sum of the three unit projectors (equal to the least eigenvalue of the unit Gram, since the matrix is square) is `(2 - φ)/(2 + φ)`.

`trineDesign` has hermitian products in `Z[ω]`, `ω^2 + ω + 1 = 0`, also a rank-2 Z-module. GAP rank 2 on both the real frame and the complex trine. The rank does not see the real/complex wall. The wall remains the real rank obstruction already measured on trine’s signed Gram (`0/1024` rank-≤3 lifts, real-Veronese `det G_7 > 0`).

### K_4 Lee–Yang

Edge weight `u = e^{-2J}`. Partition polynomial in the up-spin fugacity, all 16 configurations, exact `Fraction`.

Fully ferromagnetic, every edge `u = 1/2`:

`P = [1, 1/2, 3/8, 1/2, 1]`. Möbius form `Q(w) = 27/8 + (45/4) w^2 + (11/8) w^4`, odd coefficients 0, discriminant **108**, all four roots on the unit circle. Same discriminant as the existing K_4 certificate.

One variable bond `t` on edge `(0,1)`, the other five bonds held at `1/2`. Even Möbius coefficients, linear in `t`:

- `A = 21/8 + (3/2) t`
- `B = 47/4 - t`
- `C = 13/8 - (1/2) t`

Discriminant `4 t^2 - 28 t + 121`. Its own discriminant is `784 - 1936 = -1152 < 0` and the leading coefficient is positive, so this discriminant stays positive for every real `t`. `A > 0` for `t > 0`. Both `w^2`-roots are negative precisely while `C > 0`, i.e. `t < 13/4`.

Checked points: `t = 2` and `t = 3` still on the circle (discriminants 81 and 73). `t = 4 > 13/4` leaves the circle (`C = -3/8`). The circle is stable under a small antiferromagnetic defect and breaks at the rational threshold `13/4`.

`Pal_1 = (1,1,1)`: first and second differences are 0. Rank-0 progression, log-concave equality. `Pal_2 = (3,6,9,8,7)`: second differences `(0, -4, 0)`.

## Verdicts to hand the weaver

| map | verdict | where |
| --- | --- | --- |
| Somos gap divides `#E(F_p)` on Δ = 37; the δ = 1 prime 37 is empty through n = 160 | measured, 11/11 | Swarm AA / definition. A singular-fiber spike claim is not supported |
| Hankel corank 1 supported on the line `c_+ = 0`, and `H_5` adds no new prime there | measured, 12/12 in the square | Swarm AA, escalate as a δ dictionary to check |
| Newton slope `-1/2` cuts Strassmann `N = 2` to `0` `Z_5`-roots; `D_4`/`E_8` slopes `-1`/`0` separate 2-adic contact | measured | LPI-476 charge, LPI-492 Hensel. Mod-p multiplicity unchanged |
| GAP rank of inner products separates `GtzWeighted 6 3` over `R` and over `C` | rank is 2 on both frames | no Swarm AM inject |
| K_4 Lee–Yang circle fails exactly at one-bond weight `13/4` | measured | Swarm AE, a threshold on the existing certificate, smaller than a live inject |

Layer boundary: nothing here is 15th–19th c. Toán pháp. A braid from a ready-reckoner or from Hán-Nôm onto δ or onto Newton slopes needs its own typed map.
