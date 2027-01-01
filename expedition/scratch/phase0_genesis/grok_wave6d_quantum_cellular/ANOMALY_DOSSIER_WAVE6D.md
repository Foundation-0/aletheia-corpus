# Wave-6D anomaly dossier

Certified by `qc_invariants_lab.py` (pure stdlib, exact `int` / `Fraction`, no bare `assert`, R4 three-mode byte-identical stdout). Every row below is recomputed by that script. Range statements are exactly the ranges the script exhausts.

The lead candidates are T4, T5, and T6. T1 is the flip-translate family `r(x,y)=(y+e,x+f)`, a Lyubashenko solution, kept as a certified control. T2 and T3 stay as certified controls beside the sharper coupling wall and the cubic period wall.

## T4. Order-6 skew-brace torsion locks to non-involutivity

A left skew brace is a set with two group laws `+` and `∘`, the same identity, satisfying

`a ∘ (b + c) = (a ∘ b) + (−a) + (a ∘ c)`.

Set `λ_a(b) = −a + (a ∘ b)` and

`r(a,b) = (λ_a(b), λ_a(b)^{−∘} ∘ (a ∘ b))`.

The charge-defect matrix has rows `e_a + e_b − e_{r_1} − e_{r_2}`. Its Smith torsion is the torsion of the cokernel.

**Exhaustive for every left skew brace of order 6.** The only groups of order 6 are `Z/6Z` and `S_3`. Fixing the additive identity at 0 and transporting both laws gives 480 identity-fixing labelings. Exactly 32 satisfy the brace axiom. All 32 give a bijective braid solution. Bucket counts:

| additive | circle | involution | Lyubashenko | torsion | free rank | r and r^{−1} | count |
|---|---|---|---|---|---|---|---|
| S3 | S3 | no | no | none | 3 | same | 12 |
| S3 | Z/6Z | no | no | Z/3Z | 3 | factors (1,1,3) both | 12 |
| Z/6Z | S3 | yes | no | none | 4 | factors (1,1) both | 6 |
| Z/6Z | Z/6Z | yes | yes | none | 6 | same | 2 |

So on order 6, nontrivial charge-defect torsion occurs if and only if r is non-involutive, and then the torsion is exactly Z/3Z. The operation swap (additive cyclic, circle S3) is the involutive non-Lyubashenko boundary: same underlying groups, torsion gone. Minimal witness, first identity-fixing permutation in lexicographic order that braids: images of 1..5 are (1,3,2,4,5). Smith factors (1,1,3), not an involution, not Lyubashenko. The swapped witness with the same permutation has factors (1,1) and is an involution.

Order-8 necessity boundary, exhaustive on the five groups `Z/8Z`, `Z/4×Z/2`, `(Z/2)^3`, `D_4`, `Q_8` (126000 identity-fixing labelings, 5016 braces, all braided, 34 buckets). `(D_4, Z/8Z)` has 16 non-involutive braces with torsion Z/4Z. `(Q_8, Z/8Z)` has 48. The swaps `(Z/8Z, D_4)` and `(Z/8Z, Q_8)` are involutive with torsion Z/2Z (counts 8 and 24). Both-nonabelian braces are non-involutive and torsion-free. The boundary that stops the order-6 equivalence from extending: `(Z/8Z, Z/4×Z/2)` is involutive, non-Lyubashenko, and has torsion Z/4Z (count 16). A factor 4 does not force non-involutivity once the order is 8.

On this whole order-6 and order-8 census, the Smith torsion of r equals the Smith torsion of r^{−1}.

## T5. Asymmetric product kills every quadratic charge except at N = 6

For `u'_i = v_i` and `v'_i = −u_i + v_{i−1} v_{i+2}` on `Z/NZ`, the full quadratic charge module has dimension 9 at N = 6 and dimension 0 for every other N in {4,…,16}.

At N = 6 write `δz_a = z_a − z_{a+3}` for a = 0,1,2. A basis, each conserved by exact polynomial identity and independent over Q:

- `(δu_a)^2 + (δv_a)^2` for a = 0,1,2
- `δu_a δu_b + δv_a δv_b` for 0 ≤ a < b ≤ 2
- `δu_a δv_b − δu_b δv_a` for 0 ≤ a < b ≤ 2

Degree wall on the same reversible shape. For `v'_i = −u_i + v_{i−1}^2 v_{i+1}` the quadratic module has dimension 0 for every N in {4,…,16}. At N = 5 the symmetric Wronskian `Q = Σ_i (u_i v_{i+3} − u_{i+3} v_i)` is conserved for the quadratic neighbor product and has nonzero defect for this cubic product.

## T6. Period 4 for the pure cubic forces p ≡ 1 (mod 3), for every constant

Let p be an odd prime, p ≠ 3, and `f(y) = y^3 + c`. The map `T(x,y) = (y, −x + f(y))` is reversible for every c. Exact period 4 is not.

Necessity, every c. Write `T^2(x,y) = (A, B)`. Then `T^4 = id` forces `y^3 = B^3`. The branch `B = y` is `T^2 = id`. The other branch is `y^2 + yB + B^2 = 0` with `B ≠ y`, hence `B ≠ 0` and `(2y/B + 1)^2 = −3`. So −3 is a square in `F_p`. Equivalently `t^2 + t + 1` splits, so p ≡ 1 (mod 3). For every prime p ≡ 2 (mod 3) and every c, there is no exact period-4 point. The script checks every c for every prime 5 ≤ p ≤ 47.

Existence at c = 0 when p ≡ 1 (mod 3). Let `ζ^2 + ζ + 1 = 0`, `ζ ≠ 1`, and let `y^8 = ζ^2`, `y ≠ 0`. Such a y exists: if g generates `F_p^×` and `ζ^2 = g^{2(p−1)/3}`, the index of the eighth-power subgroup is `gcd(8, p−1)`, and that gcd divides `2(p−1)/3` for every prime p ≡ 1 (mod 3). Set `A = −ζ^2 y^3` and `x = ζ^2 A`. Then

`(x, y) → (y, A) → (A, ζ y) → (ζ y, x) → (x, y)`

is an exact 4-cycle. The four points are distinct because `x = A` would force `ζ = ζ^2`. Witness: p = 7, ζ = 2, orbit (5,2) → (2,3) → (3,4) → (4,5). The script builds this orbit for every prime 5 ≤ p ≤ 47 with p ≡ 1 (mod 3).

The residue condition is not sufficient for every c. Exact period-4 point counts vanish at c ∈ {15, 16} when p = 31, and at c ∈ {3, 5, 38, 40} when p = 43. For the other primes ≡ 1 (mod 3) in the range, every c has at least one exact period-4 point. The bad constants are closed under c ↦ −c.

## Controls already certified

T1 below is Lyubashenko (first output depends only on y, second only on x). T2 is the symmetric-product and square-coupling quadratic walls. T3 is the quadratic Hénon period-4 ban. They remain in the script as controls.

Notation. A charge is a polynomial function of the ring variables with integer coefficients. Two charges that differ by a constant factor are the same line. Dimension means the rank of the Z-module of charges inside the stated polynomial space, computed as a rational nullspace.

## T1. Charge-defect torsion of the flip-translate braid solution

For n ≥ 1 and e, f ∈ Z/nZ define

r(x, y) = (y + e, x + f) on X = Z/nZ.

**Certified for every n ∈ {4,…,12} and every e, f (636 maps).**

1. r is bijective and satisfies the braid equation
   (r × id)(id × r)(r × id) = (id × r)(r × id)(id × r).
2. r is an involution if and only if e + f ≡ 0 (mod n).
3. Let M: Z^n → Z^{n²} be the charge-defect map
   (Mφ)(x, y) = φ(y+e) + φ(x+f) − φ(x) − φ(y).
   Let d = gcd(e, f, n) and τ = gcd((e+f)/d, n/d).
   The Smith invariant factors of M are 1’s followed by a single factor τ when τ > 1, and are torsion-free when τ = 1.
   Count: 72 of the 636 maps are involutions; 185 have nontrivial torsion; 0 mismatches.

Corollary inside this family. If r is a nontrivial involution (e ≢ 0 and f ≡ −e), then d = gcd(e, n) < n and τ = n/d > 1, so torsion is forced. Non-involutive maps in the same family may be torsion-free.

Minimal witnesses:

| n | e | f | involution | τ | torsion |
|---|---|---|------------|---|--------|
| 5 | 0 | 0 | yes | 1 | none (pure flip; every φ is conserved) |
| 5 | 1 | 4 | yes | 5 | Z/5Z |
| 5 | 1 | 1 | no | 1 | none |
| 4 | 1 | 1 | no | 2 | Z/2Z |
| 6 | 2 | 4 | yes | 3 | Z/3Z |
| 7 | 3 | 4 | yes | 7 | Z/7Z |
| 8 | 1 | 1 | no | 2 | Z/2Z |
| 8 | 2 | 2 | no | 2 | Z/2Z |
| 9 | 3 | 3 | no | 1 | none |
| 12 | 3 | 9 | yes | 4 | Z/4Z |
| 12 | 4 | 4 | no | 1 | none |

Boundary, not a braid solution. The nearby affine map s(x, y) = (y+1, 2x) on Z/5Z fails the braid equation on the triple (0,0,0): left side (2,2,0), right side (2,1,0). The torsion law is a statement about r, not about arbitrary affine endomorphisms of X×X.

Contrast, non-involutive and torsion-free. On S₃ the conjugation solution r(g, h) = (h, h⁻¹ g h) is bijective, satisfies the braid equation, and is not an involution, but its charge-defect matrix is torsion-free. Non-involutivity alone does not force torsion. The forced-torsion statement needs the flip-translate shape together with e + f ≡ 0 and e ≢ 0.

What this is not. The invariant is the Fitting torsion of the additive charge-defect lattice, not the cycle index of r as a permutation of X×X, and not the order of an abelianization.

## T2. Quadratic conservation walls on a reversible periodic lattice

State (u_i, v_i)_{i∈Z/NZ}. The map

u'ᵢ = vᵢ,    v'ᵢ = −uᵢ + α(v_{i−1} + v_{i+1}) + β v_{i−1} v_{i+1}

is a bijection for every α, β ∈ Z (the inverse reads u from v' and the same polynomial in the new u). The certified charge space is the full module of quadratic forms

Q = Σ_{i≤j} A_{ij} uᵢ uⱼ + Σ_{i≤j} B_{ij} vᵢ vⱼ + Σ_{i,j} C_{ij} uᵢ vⱼ,

with no translation-invariance assumption. Dimension over Q for N = 4..16:

| N | product β=1, α=0 | square (below) | square + linear | linear α=1, β=0 |
|---|---:|---:|---:|---:|
| 4 | 4 | 4 | 4 | 6 |
| 5 | 1 | 0 | 0 | 9 |
| 6 | 2 | 0 | 0 | 10 |
| 7 | 1 | 0 | 0 | 13 |
| 8 | 1 | 4 | 4 | 14 |
| 9 | 1 | 0 | 0 | 17 |
| 10 | 1 | 0 | 0 | 18 |
| 11 | 1 | 0 | 0 | 21 |
| 12 | 1 | 4 | 4 | 22 |
| 13 | 1 | 0 | 0 | 25 |
| 14 | 1 | 0 | 0 | 26 |
| 15 | 1 | 0 | 0 | 29 |
| 16 | 1 | 4 | 4 | 30 |

Square column: v'ᵢ = −uᵢ + v_{i−1}² + v_{i+1}².
Square + linear: the same plus (v_{i−1} + v_{i+1}).
Linear column, closed form on this range: dimension 2N−2 when N is even and 2N−1 when N is odd. That mild parity law is the linear control. The nonlinear columns do not follow it.

### T2a. Product pencil, and the N = 6 character change

For every α, β ∈ Z and every N ≥ 1 the quadratic

Q = Σ_{i} (uᵢ v_{i+3} − u_{i+3} vᵢ)

is conserved. Proof. Write v'ᵢ = −uᵢ + α(v_{i−1}+v_{i+1}) + β v_{i−1} v_{i+1} and u'ᵢ = vᵢ. Then

Q' = Σᵢ (vᵢ v'_{i+3} − v'_{i} v_{i+3}).

The linear and quadratic pieces of v' telescope after the shift i ↦ i+3, and the −u piece reproduces Q. The script expands this identity as a polynomial and checks it for every N ∈ {4,…,16} and for (α, β) ∈ {(0,1), (1,1), (2,−3), (5,0), (0,2)}.

Q is the zero polynomial if and only if v_{i+3} = v_{i−3} for all configurations, i.e. N divides 6. On N ≥ 4 that is exactly N = 6.

On N = 6 the three diameters are the pairs {0,3}, {1,4}, {2,5}. Set

D_a = u_a v_{a+3} − u_{a+3} v_a,    a = 0, 1, 2.

Then D₀ + D₁ + D₂ is not a relation that kills every D_a, but the global Q collapses to 0. The full quadratic kernel is 2-dimensional and contains

D₀ + D₁    and    D₀ − D₂,

both nontrivial and conserved (exact polynomial identity). The single diameter D₀ is nontrivial and not conserved. So the N = 6 wall is a character change: the translation-invariant generator dies, and a 2-dimensional space of diameter areas survives. For every other N ∈ {5,…,16} the quadratic kernel is exactly the line Q (dimension 1). At N = 4 the kernel jumps to dimension 4 (extra aliasing: 3 ≡ −1 (mod 4)).

Falsifier. A single N ∈ {5,7,8,…,16} whose quadratic kernel is not 1-dimensional, or a single (α, β, N) in the tested pencil for which Q' − Q is a nonzero polynomial, or a proof that D₀ itself is conserved at N = 6.

### T2b. Square coupling, mod-4 wall

For v'ᵢ = −uᵢ + v_{i−1}² + v_{i+1}², and equally for v'ᵢ = −uᵢ + v_{i−1}² + v_{i+1}² + (v_{i−1}+v_{i+1}), the quadratic kernel has dimension 4 when 4 divides N and dimension 0 otherwise, for every N ∈ {4,…,16}.

Explicit nontrivial charges, conserved precisely on that range when 4 | N. For a field z ∈ {u, v},

Q_even(z) = Σᵢ Σ_{j=0}^{N/2 − 1} (−1)^j zᵢ z_{i+2j},

Q_uv = Σᵢ Σ_{k≡1 (mod 4)} (− uᵢ v_{i+k}) + Σᵢ Σ_{k≡3 (mod 4)} uᵢ v_{i+k}.

The script checks both polynomial identities on N = 4..16: conserved and nontrivial if 4 | N; not conserved when 4 does not divide N (and still nontrivial as polynomials).

Sketch for Q_uv when N = 4m. The squares in v' cancel inside each +4 orbit:

v'_{i+4t+3} − v'_{i+4t+1} = u_{i+4t+1} − u_{i+4t+3} + v_{i+4t+4}² − v_{i+4t}²,

and the square telescope sums to 0 on each cycle of length m. The remaining cross term reindexes to Q_uv.

Falsifier. Any N ∈ {4,…,16} with 4 | N and quadratic dimension ≠ 4, or with 4 not dividing N and quadratic dimension ≠ 0. The linear control (dimension 2N−1 or 2N−2) is the witness that reversibility of the same shape does not force the wall: the squares are necessary.

## T3. Period defect for the pure square symplectic map

Over F_p, p an odd prime, every f gives an area-preserving reversible map

T(x, y) = (y, −x + f(y)),    T⁻¹(x, y) = (f(x) − y, x),

with reversor R(x, y) = (y, x) satisfying R T R = T⁻¹. Laws true for every f are reversibility. The laws below are not.

**Certified for every prime p with 5 ≤ p ≤ 47, by enumerating F_p².**

For f(y) = y²:

1. Fixed points are exactly (0, 0) and (2, 2). In particular #Fix(T) = 2.
2. #Fix(T²) = 4 if p ≡ 1 (mod 3), and #Fix(T²) = 2 if p ≡ 2 (mod 3).
   Equivalently, there is a unique 2-cycle if and only if p ≡ 1 (mod 3).
   It is {(2ζ, 2ζ²), (2ζ², 2ζ)} where ζ² + ζ + 1 = 0 and ζ ≠ 1.
   Witnesses: p = 7, ζ = 2, orbit (4,1) → (1,4); p = 13, ζ = 3, orbit (6,5) → (5,6); p = 19, ζ = 7, orbit (14,3) → (3,14).
3. There is no point of exact period 4.

Proof of (3), valid for every odd prime, not only p ≤ 47. Let (x₂, y₂) = T²(x, y). Imposing T⁴(x, y) = (x, y) forces y₂ = ± y. The case y₂ = y reproduces exactly the solutions of T² = id. The case y₂ = −y forces (x, y) = (0, 0). So the fixed set of T⁴ equals the fixed set of T².

Dropped constant term. For f(y) = y² + 1 the same reversor is present, but exact 4-cycles exist. Primes in 5..47 that have at least one: 5, 13, 17, 29, 37, 41. Minimal witness: p = 5, the orbit through (2, 2) has length 4. Thus forbidding period 4 needs the constant term to vanish; time-reversal does not forbid it.

Integral wall, degree ≤ 2, same primes. Dimension of polynomial first integrals of total degree ≤ 2, constants included:

| f | dimension on every prime 5..47 |
|---|---|
| y | 2 (the line of x² + y² − xy, plus constants) |
| 2y | 3 |
| y² | 1 (constants only) |
| y³ | 1 (constants only) |

So the pure square map is non-integrable through degree 2, while the linear control f(y) = y is integrable in degree 2 and has every non-fixed orbit of length 6. The period-4 ban is not the cycle index of a linear element of SL₂.

## What was banned, and what was not claimed

Not used as a claim: doubling maps, functional-graph component counts, det = ±2 counting, Hodge/Kirchhoff BᵀB, enumeration of involutions, or the cycle index of a linear permutation. Cycle lengths appear in T3 only through the proved absence of exact period 4 and the mod-3 count of 2-cycles, both read off the fixed set of T and T², with the linear map as a control that does have other periods.

Not claimed: a cubic charge classification; a closed form for the four-dimensional square kernel beyond the two explicit charges Q_even(u)+Q_even(v) and Q_uv (the script shows the dimension is 4, so two further independent quadratics exist); the torsion formula for n > 12 (it was spot-checked beyond the certified range while mining, and the certified theorem stops at n = 12).

## Falsifiers handed to the foundry and the guillotine

- T1 fails if any single (n, e, f) with 4 ≤ n ≤ 12 has braid failure, an involution mismatch, or Smith torsion other than Z/τZ.
- T2a fails if Q is non-conserved for any tested pencil, or if the quadratic dimension at N = 6 is not 2, or if it is not 1 on {5,7,…,16}.
- T2b fails if any N ∈ {4,…,16} has square-coupling quadratic dimension other than 4·[4|N].
- T3 fails if any prime 5 ≤ p ≤ 47 has a period-4 point for f(y) = y², or a 2-cycle count other than [p ≡ 1 (mod 3)], or if f(y) = y² + 1 has no 4-cycle in that range.
- T4 fails if any identity-fixing transport of {Z/6Z, S3} satisfies the left brace axiom and either fails the braid equation, or is non-involutive with torsion other than Z/3Z, or is involutive with nontrivial torsion. It also fails if any brace in the order-8 census has different Smith torsion for r and for r^{−1}, or if (Z/8Z, Z/4×Z/2) loses its involutive Z/4Z bucket.
- T5 fails if any N ∈ {4,…,16} has asymmetric-product quadratic dimension other than 9·[N=6], or if any of the nine N=6 diameter charges has nonzero defect, or if the cubic product has nonzero quadratic dimension on that range.
- T6 fails if any prime 5 ≤ p ≤ 47 with p ≡ 2 (mod 3) has an exact period-4 point for some c, if the c = 0 construction fails for any prime in range with p ≡ 1 (mod 3), or if the recorded holes at p = 31 and p = 43 move.
