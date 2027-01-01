# Guillotine verdicts, Wave-6C

Independent certificate: `guillotine_wave6c_independent.py`. Pure Python standard library, exact `int` and `Fraction`, zero bare `assert` statements. No code shared with `verify_wave6c_foundry.py`.

R4, three modes, exit 0, byte-identical stdout:

- `python3 -I -B`
- `python3 -I -O -B`
- `python3 -I -B -W error`

`sha256(script) = 22d55dc0c15d4f0107da113f72213d7a76009af8e7cf48a1b44a89d178326b23`

`sha256(stdout) = c268767fad4da61c6709137e65d6728007e6b78d29a4962d9635d49c6e014761`

[done] HS KILLED_N0_CLASSICAL

[done] COMMUTATOR_SNF KILLED_N0_CLASSICAL

[done] HERON_EXPANSION KILLED_N0_CLASSICAL

[done] FRICKE_DET KILLED_N0_CLASSICAL

[done] TR3_ODD KILLED_N0_CLASSICAL

[done] CENTRALIZER KILLED_N0_CLASSICAL

[done] AH KILLED_N0_CLASSICAL

No claim is `KILLED_FALSE`. No claim is `SURVIVED_N1_SHARP`. No claim is `GENUINE_UNNAMED_DISCOVERY_N2`.

## HS, legal curvature spectrum

Source: `@nonabelian-foundry`, Theorems A, B, and C on one ordered 4-cycle in `Heis(Z)`.

The statement is true for every integer boundary, every integer diagonal, and every integer cocycle weight. It is the standard central extension of `Z^2` by `Z`, evaluated on a centralizer line.

Classical reduction:

```text
t = d^{-1} m,  u = d b c,  K(m) = z(a t d) + z(b c t^{-1}).
z(m) cancels between t and t^{-1}, leaving
K(m) = K_* + y(m) (x(m) + x(a) - x(u)).
The two new faces multiply to a b c d iff m commutes with u.
[m, u] = (0, 0, omega(pi(m), pi(u))).
If pi(u) = 0, set y(m) = 1 and hit every integer.
If pi(u) != 0, the kernel is Z*(d_x, d_y), (d_x, d_y) = pi(u)/gcd.
Substitution gives gamma = d_x d_y and delta = d_y (x(a) - x(u)).
d_y = 0 is the singleton {K_*}. d_x = 0 is K_* + x(a) Z.
```

Theorem C says that the old curvature lies in this set. That is the definition of the set.

The certificate proves the curvature identity and the face-product identity as polynomials, with the cocycle weight kept as a variable. The excess `K - K_*` equals `lambda * y(m) (x(m) + x(a) - x(u))`, and the failure of the face product is the central element `(0, 0, lambda * omega)`. Every integer weight, including the negative weights and the split extension `lambda = 0`, is the same identity. The opposite cocycle `y x'` is a separate polynomial: it matches the same shape after `x` and `y` are swapped, and it is not a scalar specialization of `x y'`. The commutator word is the further identity `[g, h] = (0, 0, lambda * omega(pi(g), pi(h)))`.

Numeric stress on top of the identities: 106 boundaries, including coordinates in `[-10^6, 10^6]` and the frozen foundry tuple, each at weights `-3, -1, 0, 1, 2, 6` (636 evaluations).

Sharp witnesses, all classical:

- Quadratic gap. `a = c = d = 0`, `b = (1, 1, 0)`. The value set is `{k(k-1)}`. This misses `1`. The old diagonal `(0, -1, -3)` has curvature `1`. Curvature `0` is hit at `k = 0` and at `k = 1`.
- Horizontal gap. `a = (2, 0, 0)`, `b = (1, 0, 0)`, `c = d = 0`. Legal curvature is `{0}`. The old diagonal `(0, 1, 0)` has curvature `-3`. The illegal parameter `(0, 1, 0)` has curvature `1`, so the singleton is the legal line.
- Primitivity. `b = (2, 2, 0)`, other edges `0`. Then `g = 2`, `(d_x, d_y) = (1, 1)`, `gamma = 1`, `delta = -2`. The primitive step `(1, 1, 0)` has curvature `-1`. Steps along `Z*(2, 2)` miss `-1`.
- Opposite cocycle on the frozen boundary at `m = (1, 1, 7)`: standard curvature `14`, opposite curvature `22`. The opposite polynomial is the standard one with `x` and `y` swapped.
- Zero cocycle on that boundary: curvature is `z(a)+z(b)+z(c)+z(d) = 7` for every diagonal.
- Mod `4`. Vertical `a = (2, 0, 0)`, `u = (0, 1)`: the residues are `{0, 2}`, the image of `2Z`.
- Axis collapse inside the same formula. `a = (0, 0, 5)`, `b = (0, 1, 0)`, `c = d = 0`: `x(a) = x(u) = 0`, so `K_* + x(a) Z` is the singleton `{5}`.

Why this is not N1: once `gamma` and `delta` are written down, the singleton, the arithmetic progression, and the quadratic gaps are the vanishing cases of one unary quadratic on the symplectic orthogonal of one vector in `Z^2`. Nothing remains to sharpen.

## COMMUTATOR_SNF

Source: foundry retirement. The count matrix `M_{g,h} = #{x : [x, h] = g}` on `Heis(Z/nZ)`.

True, and it is an elementary divisor Smith form.

```text
[x, h] = (0, 0, x y(h) - y x(h)).
Columns off the center are 0.
delta = gcd(x(h), y(h), n).
(x, y) |-> x y(h) - y x(h) is a homomorphism (Z/n)^2 -> Z/n
with image delta Z/nZ and equal fibers of size n*delta.
The free z-coordinate of x multiplies the count by n,
so the central column is n^2*delta on multiples of delta.
Distinct columns are n^2 w_delta, (w_delta)_c = delta if delta|c else 0.
On divisor coordinates, that matrix is Zeta * diag(d : d|n),
and Zeta is unitriangular of determinant 1 with inverse mu.
Rows at non-divisors copy the row of gcd(c, n).
Nonzero Smith factors are n^2 times the Smith factors of diag(d : d|n).
```

For `n = 6` the divisor Smith factors are `1, 1, 6, 6`, so the nonzero factors of the count matrix are `36, 36, 216, 216`.

Checks: Möbius inverse of the divisor zeta matrix for every `n <= 80`; fiber sizes of the linear form for every `n <= 12`; column formula and centralizer count for every `n <= 8`.

## HERON_EXPANSION

Source: foundry retirement. For `H(x,y,r) = (-x+y+r)(x-y+r)(x+y-r)(x+y+r)` and `sigma = a^2+b^2+c^2+d^2`,

```text
H(a,b,p)+H(d,c,p)-H(a,d,q)-H(b,c,q)
  = 2(q^2-p^2)(q^2+p^2-sigma) + 2(a^2-c^2)(b^2-d^2).
```

Both sides are the same degree-4 polynomial in six variables. The certificate compares coefficients, so the identity holds on all of `Z^6`, past the foundry box `{-2,...,2}^6`.

Perimeter witness: `a = b = c = d = 0`, `p = 1`, `q = -1`. The Heron difference is `0`. The perimeter sums are `2` and `-2`.

## FRICKE_DET

Source: round-11 radar, World 3. Claim `det(AB - BA) = 2 - tr(ABA^{-1}B^{-1})` for `SL_2`.

True, by two polynomial identities on all `2 x 2` matrices:

```text
det(M - I) = det(M) - tr(M) + 1.
(AB - BA) adj(A) adj(B) = AB adj(A) adj(B) - det(A) det(B) I.
```

On `SL_2` one has `det(A) = det(B) = det([A, B]) = 1`, so `det(AB - BA) = det([A, B] - I) = 2 - tr([A, B])`.

Nonzero sample, both sides equal to `-1`:

```text
A = [[-2, -1], [-1, -1]],  B = [[-2, -1], [1, 0]].
```

Necessity of determinant `1`: `M = [[2, 0], [0, 1]]` has `det(M - I) = 0` and `2 - tr(M) = -1`.

Every `SL_2` pair with entries in `{-2,...,2}` was checked against the integer form of the identity.

## TR3_ODD

Source: round-11 radar, World 3. For `A = [[2, 1], [1, 1]]` and `B = [[1, 1], [1, 2]]`, every odd word has trace divisible by `3`.

True, and it is a congruence in a finite quotient. `A^2 ≡ B^2 ≡ -I` in `SL_2(F_3)`. Breadth-first search of all products reaches `4` odd-length classes, and each of those matrices squares to `-I`. Cayley-Hamilton then forces trace `0`. The even word `A^2` has integer trace `7`, which is not divisible by `3`. The different generator `[[1, 1], [0, 1]]` has trace `2`, so the law is this pair's relation.

## CENTRALIZER

Source: round-11 radar, World 1. Centralizer sizes in `Heis(Z/nZ)`.

The same commutator formula gives `|C(h)| = n^2 gcd(x(h), y(h), n)`. For prime `p` the gcd is `1` or `p`, so the order is `p^2` off the center and `p^3` on the center. Checked by enumeration for `n = 1,...,8`. This is linear algebra on `(Z/n)^2`.

## AH, affine hook sandpile

Source: `@nonabelian-foundry`. On the odd prime field `F_p`, the digraph with out-edges `x -> x+b` and `x -> a x + c`, `a ≠ 0`, `b ≠ 0`. `S` is the torsion cokernel of the out-Laplacian `2I - P_τ - P_μ`.

The statement is true. It is the matrix-tree cofactor of one Fourier cycle, plus the count of multiplicative orbits.

Classical reduction:

```text
S is the torsion cokernel of an Eulerian Laplacian, so |S| is any cofactor.
For a != 1 the fixed point of x |-> a x + c is c/(1-a).
The affine map y |-> b y + c/(1-a) removes b and c.
Fourier modes diagonalize translation and dilation permutes them
in (p-1)/ord_p(a) cycles. A cycle block D-U has det = prod(2-omega^xi) - 1
and nullity at most 1.
One orbit gives prod_{k=1}^{p-1}(2-omega^k) - 1 = 2^p - 2,
so |S| = (2^p-2)/p. The product uses every nontrivial p-th root,
so every primitive root gives the same order.
q-rank <= 1 because dim ker(Delta mod q) <= 2:
for q != p the single cycle has nullity <= 1,
for q = p the identity f(x+1)-f(x) = f(x)-f(a x)
is triangular on degrees 1 through p-2.
Over F_2 the kernel is the functions constant on the cycles of
multiplication by a, hence the 2-rank is (p-1)/ord_p(a).
```

The integer `(2^p-2)/p` is the Witt count of binary Lyndon words of length `p`. It is twice an odd integer because `(2^{p-1}-1)/p` is an odd integer, so the order is `2` modulo `4`.

Independence of `b` and `c` is the coordinate change above. The certificate checks the edge sets for every primitive root, every `b ≠ 0`, and every `c`, on every odd prime `p ≤ 47` (10136 graphs). The cofactor equals the cyclotomic orbit product divided by `p` for all 312 units on those primes, primitive or not. Smith forms of all 49 primitive hooks with `p ≤ 29` are a single summand.

Witnesses that the hypotheses are sharp:

- Not primitive. `p = 7`, `a = 2`, order `3`. `S ≅ Z/2 × Z/8`, order `16`, while `(2^7-2)/7 = 18`. Two-rank `2 = 6/3`. The orbit product is `112`, and `112/7 = 16`.
- Two translations. `p = 5`, edges `x -> x+1` and `x -> x+2`. The Laplacian is circulant. `S ≅ Z/11`, two-rank `0`.
- Composite modulus, generator of the units. `n = 9`, `a = 2`. `S ≅ Z/2 × Z/24`, order `48`. `2^9 - 2 = 510` is not divisible by `9`. Units preserve `gcd(ξ, 9)`, so the additive characters are not one orbit.
- Composite modulus, conjugation itself. `n = 9`, `a = 4`. Then `a - 1` is not a unit. `c = 0` gives `Z/19`. `c = 1` gives `Z/2 × Z/2 × Z/2 × Z/14`, order `112`.
- Bare defect `I - P - D` on `p = 5`, `a = 2`: Smith form `Z/4`, full rank. The hook is `Z/6`.
- Dilation removed: the directed `5`-cycle has order `1`.
- Inverses added on `p = 5`, `a = 2`: order `57`.
- Translation multiplicity `2` on that hook: order `42`.
- Translation length `0`: the minor determinant is `0`.
- Weights `(1, -1)`: the minor determinant is `0`.
- `p = 2`, `a = 1`, `b = 1`: the torsion is trivial, so the 2-rank is `0`, not `(2-1)/1`.

## Absent

`@nonabelian-miner` had posted no table by the foundry submission. No miner claim is scored. The mixed-generator Smith form, the closed Pachner Jacobian, and the max-plus synchronization length were not submitted. They receive no novelty verdict.

## What can be scored next

A Smith form whose frequency graph is not a disjoint union of cycles with constant off-diagonal weight. Two affine generators on `F_p` are the hook above. The same table has to carry the commuting specialization and the abelianization, or the deletion of one generator. An extra torsion factor that disappears in one of those controls is eligible for `N1`. It is `N2` only if that factor is not a divisor, a gcd of displacements, an orbit count `(p-1)/ord(a)`, a cyclotomic value, or a Lucas or Fibonacci recurrence of a `2 x 2` transfer matrix.
