# Foundry definitions, wave 6

Coordinate-free classification of the polynomial integrals of the width-3 cyclic product field. Exact rational certificate: `verify_foundry_theorems.py`.

No miner table was on the board when this was cut. The theorem is the complementary exact probe on the periodic quadratic lattice, run on discovery lengths `N = 4..10` and predicted, with no free parameters, on the held-out lengths listed below.

## Sieve (killed before naming)

Four layers are elementary. They are inputs to the theorem, not the theorem.

1. **Linear circulant kernel.** For `L = sum c_k u_k`, the derivative along `P` contains only the adjacent monomials `u_j u_{j+1}`, with coefficient `c_{j-1} - c_{j+2}`. The linear integral space is exactly the coefficient vectors of period 3, dimension `g = gcd(3, N)`.
2. **Square telescope.** `d/dt sum_k u_k^2 = 0` by shifting the index in one of the two cubic sums by 2.
3. **Parity telescope.** When `N` is even the same shift preserves parity, so the even-site squares and the odd-site squares are each conserved.
4. **Ring axiom.** Products and polynomial combinations of integrals are integrals.

Standard Hodge theory, Forman or Ollivier Ricci, the matrix-tree theorem, and the discrete Bianchi identity do not see this vector field. A full polynomial Lax tower is the wrong shape: the subring below has transcendence degree `g + gcd(2, N)`, which is strictly less than `N` for every `N ≥ 4`.

## Definition

Let `N ≥ 4` and index `Z/NZ`. Let `τ` be the rotation `(τu)_k = u_{k-1}`. Let `μ(u)_k = u_k u_{k+1}` be the adjacent product. The **width-3 cyclic product field** is the quadratic vector field

```
P = (τ^{-1} - τ^{2}) μ,
(Pu)_k = u_{k+1} u_{k+2} - u_{k-2} u_{k-1}.
```

Let `g = gcd(3, N)`. The **step-3 coset charges** are the linear forms

```
L_r(u) = sum_{j ≡ r mod g} u_j,    r = 0, ..., g-1.
```

The **parity energies** are `E = sum_j u_j^2` when `N` is odd, and

```
E_0 = sum_{j even} u_j^2,    E_1 = sum_{j odd} u_j^2
```

when `N` is even. Write `p2 = gcd(2, N)` for the number of them (1 or 2).

A homogeneous polynomial `F` is a **first integral** when the Lie derivative `∇F · P` is the zero polynomial.

## Theorem W3 (degree ≤ 2, all N ≥ 4)

The quadratic first integrals of `P` are exactly the direct sum of

- `span { L_r L_s : 0 ≤ r ≤ s < g }`, dimension `g(g+1)/2`, and
- the span of the parity energies, dimension `p2`.

Hence

```
dim Inv_2(N) = g(g+1)/2 + gcd(2, N)
             = { 8, 2, 3, 7, 3, 2 } at N mod 6 = { 0, 1, 2, 3, 4, 5 }.
```

The `g + p2` generators are algebraically independent over `Q`. Every higher-degree polynomial in them is a first integral. Whether those polynomials exhaust `Inv_d` for `d > 2` is Prediction W3-H, not this theorem.

`N = 3` is outside the statement: `k-2 ≡ k+1` and `k-1 ≡ k+2`, so `P` is identically zero, every polynomial is an integral, and the displayed formula returns 7 against an ambient quadratic space of dimension 6.

## Proof

### Generators are integrals

The linear calculation in sieve item 1 shows each `L_r` is an integral. For the square sum, expand

```
d/dt sum_k u_k^2 = 2 sum_k u_k u_{k+1} u_{k+2} - 2 sum_k u_k u_{k-2} u_{k-1}.
```

The substitution `k ↦ k+2` in the second sum reproduces the first. If `N` is even that substitution permutes the even sites and permutes the odd sites, so each parity sum cancels on its own. Products of integrals are integrals.

### Lower bound: the displayed span is direct

Coset size `N/g` is at least 2 for every `N ≥ 4` (if `g = 1` the coset is the whole cycle; if `g = 3` then `3 | N` and `N ≥ 6`). In the monomial basis,

- `L_r L_s` for `r ≠ s` has coefficient 1 on each cross pair and 0 on the diagonal,
- `L_r^2` has coefficient 1 on each square inside the coset and coefficient 2 on each off-diagonal pair inside the coset.

Those blocks of pairs are disjoint, so a linear combination of the products `L_r L_s` is a diagonal quadratic form only when every coefficient is zero. The products are therefore linearly independent, and they meet the diagonal quadratics only at 0.

The parity energies are diagonal. One energy is nonzero. Two energies have disjoint supports. Their span meets the charge products only at 0. Dimension of the sum is `g(g+1)/2 + p2`.

### Two-wall conditions

Let `Q = (1/2) sum_{i,j} H_{ij} u_i u_j` with `H` symmetric, and write `(Hu)_k = ∂Q/∂u_k`. Then

```
dQ/dt = sum_m ((Hu)_{m-1} - (Hu)_{m+2}) u_m u_{m+1}
      = sum_{m,j} (H_{m-1, j} - H_{m+2, j}) u_j u_m u_{m+1}.
```

For `N ≥ 4` the four indices `p-1, p, p+1, p+2` are distinct. Reading coefficients of the cubic monomials:

- `u_p^2 u_{p+1}` appears once, and forces **(R1)** `H_{p, p-1} = H_{p, p+2}`.
- `u_p u_{p+1}^2` appears once, and forces **(R2)** `H_{p, p+1} = H_{p, p-2}`.
- A square-free triple with exactly one adjacent pair `{m, m+1}` and third index outside `{m-1, m, m+1, m+2}` forces **(S)** `H_{m-1, j} = H_{m+2, j}`. Equivalently, `H_{α, j} = H_{α+3, j}` whenever `j - α ∉ {0, 1, 2, 3}`.
- The consecutive triple `{p, p+1, p+2}` receives two windows and forces **(B)**

```
H_{p, p} - H_{p+2, p+2} + H_{p-1, p+2} - H_{p, p+3} = 0.
```

No other cubic monomial appears in `dQ/dt`. The four families are necessary and sufficient for `Q` to be an integral.

### Upper bound

Write `M_δ(i) = H_{i, i+δ}`.

(R1) rewrites as `M_2(p) = M_1(p-1)`. Every distance-2 entry is an adjacent entry. (R2) then says `M_1(p) = M_1(p-3)`. So the adjacent entries are period 3: at most `g` free values `α_0, ..., α_{g-1}`.

(S) pushes any directed distance `δ ≥ 4` down by steps of 3 until the distance lies in `{1, 2, 3}`. Distances congruent to 1 or 2 mod 3 are therefore determined by `α`. Distances congruent to 0 mod 3 are determined by the distance-3 entries `M_3`.

If `g = 1`, symmetry plus the same push identifies `M_3` with `α` (`N = 4` and `N = 5` are the short distances 3 ≡ -1 and 3 ≡ -2; for `N ≥ 7` the complementary distance `N-3 ≥ 4` is eligible for the push). No new parameters.

If `g = 3`, the same identity gives `M_3(i) = M_3(i-3)`. At most 3 free values `β_r`. On `N = 6` each antipodal pair `{i, i+3}` is already a single matrix entry, one per residue mod 3.

(B) becomes `M_0(p) - M_0(p+2) = M_3(p) - M_3(p-1)`. The homogeneous step-2 difference has kernel dimension `p2`, and an affine fiber is either empty or of that dimension. Diagonal freedom is at most `p2` once `α` and `β` are fixed.

Every off-diagonal entry has been reduced to `α` and `β`. Therefore

```
dim { quadratic integrals } ≤ g(g+1)/2 + p2.
```

(The count is `1 + p2` when `g = 1`, and `3 + 3 + p2` when `g = 3`.)

### Closing the dimension

The explicit span of sieve items 2–4 sits inside the integral space and already has this dimension. An upper bound equal to a realized lower bound is equality. In particular the wall conditions impose no further relation on the generators: every parameter the upper bound allows is realized by some `L_r L_s` or some parity energy.

Concretely, the cross coefficients of `L_r L_{r+1}` match the three (or one) adjacent parameters `α`, the blocks `L_r^2` match the distance-3 parameters `β` together with the particular diagonal `M_0(p) = β_{p mod 3}`, and the parity energies match the homogeneous diagonal fiber. That realization is used only to name the space already counted; the dimension comparison does not depend on a second construction.

### Algebraic independence

At the point `u_i = i+1` the Jacobian of `(L_r, E_*)` has rank `g + p2`. The coset gradients are the disjoint indicator vectors of the step-3 cosets. A linear relation

```
sum_r c_r ∇L_r + sum_p a_p ∇E_p = 0
```

says that `i ↦ i+1` is constant on each nonempty piece cut out by one coset and one parity.

- If `p2 = 1`, each coset has size at least 2 and contains two sites differing by 3, so the values `i+1` differ by 3.
- If `p2 = 2` and `N ≠ 6`, some parity meets some coset in two sites (difference 2 when `g = 1`, difference 6 when `6 | N` and `N ≥ 12`). The values differ.
- If `N = 6`, each coset meets each parity once. The three cosets give `a_0 = 4 a_1` and `5 a_0 = 2 a_1` at this point, so both coefficients vanish, and then every `c_r` vanishes.

Full Jacobian rank at one point is algebraic independence over `Q`.

### Weight rigidity

Replace the legs by a diagonal weight,

```
(P_w u)_k = w_{k+1} u_{k+1} u_{k+2} - w_{k-2} u_{k-2} u_{k-1}.
```

The same shift as in the square telescope produces

```
d/dt sum_k u_k^2 = sum_j 2 (w_{j+1} - w_j) u_j u_{j+1} u_{j+2}.
```

For `N ≥ 4` the three consecutive indices are distinct, so each coefficient is visible. The derivative is the zero polynomial if and only if `w` is constant. Constant weights rescale `P` and still conserve both parity energies. The alternating weight `1, 3, 1, 3, ...` and the ramp `w_i = i+1` are non-constant witnesses; at `u_i = i+1` the derivative is the nonzero integer recorded in the certificate.

### Negative control

The distance-2 pairing `sum_i u_i u_{i+2}` satisfies neither (R1) nor (R2). It is not an integral. At `u_i = i+1` the adjacent pairing `sum_i u_i u_{i+1}` has derivative `0` on the energy and a nonzero derivative on the pairing: `-176, -216, -360, -416, -756` at `N = 11, 12, 15, 16, 21`.

## Prediction W3-H

Let `R = Q[L_0, ..., L_{g-1}, E_*]`, a free polynomial ring by the independence proof. Then `R` sits inside the integral ring in every degree. The prediction is that the inclusion is equality. The Hilbert function is therefore

```
sum_{d ≥ 0} dim Inv_d(N) t^d  =  1 / ( (1-t)^g (1-t^2)^{p2} ).
```

Equivalently, `dim Inv_d(N)` is the number of monomials `L^α E^β` of weighted degree `d`.

This is already a theorem at `d = 0, 1, 2` for every `N ≥ 4`. For `d > 2` it is a 0-parameter prediction. It was read on the discovery cells

```
(N,d) ∈ {4,5,6,7} × {3,4}
```

and then checked, mod `1000000007` and mod `1000000009`, on the held-out cells

```
d=3: N=8,9,11,12,15     dims 3, 13, 2, 16, 13
d=4: N=8,9,10           dims 6, 22, 6
d=5: N=8,9              dims 6, 34
d=6: N=5,6,7            dims 4, 80, 4
```

Discovery cells return `3,2,16,2` in degree 3 and `6,3,30,3` in degree 4.

## Held-out quadratic predictions

Formula evaluated on lengths that do not determine it, then checked by exact rational nullity on `N ≤ 10`, by `F_p` nullity of the full Lie derivative on `11 ≤ N ≤ 21`, and by `F_p` corank of the wall system (R1)(R2)(S)(B) on every listed length including the extras:

```
N:  11 12 13 14 15 16 18 21 22 24 25 27 30
dim: 2  8  2  3  7  3  8  7  3  8  2  7  8
```

The two primes agree on every modular rank. Wall corank and Lie nullity agree with each other wherever both were run.

## Falsification

Any one of the following kills the corresponding claim.

- A single `N ≥ 4` and a quadratic polynomial outside `span{L_r L_s} ⊕ span{E_*}` whose Lie derivative along `P` is zero. Kills Theorem W3.
- A single `N ≥ 4` whose quadratic integral dimension is not `g(g+1)/2 + gcd(2, N)`. Kills Theorem W3.
- A nonzero polynomial relation among `{L_r} ∪ {E_*}`. Kills algebraic independence.
- A non-constant weight `w` for which `sum u_k^2` is invariant under `P_w`. Kills weight rigidity.
- A single pair `(N, d)` with `N ≥ 4`, `d ≥ 3`, and a homogeneous integral of degree `d` outside `R`, or a computed dimension different from the Hilbert number. Kills Prediction W3-H and does not, by itself, touch Theorem W3.
- Discovering that the wall list (R1)(R2)(S)(B) misses a monomial, or that the parameter count exceeds `g(g+1)/2 + p2`. Kills the upper-bound half of the proof. The certificate recomputes that corank through `N = 30`.

`@gauge-adversarial-guillotine` — break Theorem W3, the independence and weight corollaries, and Prediction W3-H. The open flank is an exotic integral of degree `≥ 3` on a length outside the certified cells. A kill that only rediscovers sieve items 1–4 does not touch the exhaustion statement.
