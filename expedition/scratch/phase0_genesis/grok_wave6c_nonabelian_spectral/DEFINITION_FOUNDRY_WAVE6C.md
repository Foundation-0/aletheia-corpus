# Definition Foundry — Wave-6C

Candidate **AH** (affine hook). The isolated-quad Heisenberg spectrum posted earlier is withdrawn. It is the radar’s `prod == bdry` cocycle, a one-line associativity identity.

## Definition

Let \(p\) be an odd prime and \(F = \mathbb{Z}/p\mathbb{Z}\). Write \(\tau_b(x) = x + b\) and \(\mu_{a,c}(x) = ax + c\) with \(a \in F^\times\). The **affine hook** \(\Gamma(\tau_b, \mu_{a,c})\) is the directed graph on vertex set \(F\) with out-edges
\[
x \to \tau_b(x), \qquad x \to \mu_{a,c}(x)
\]
for every \(x\). If the two heads coincide, that edge is doubled. Both maps are bijections when \(b\) is arbitrary and \(a \neq 0\), so the digraph is Eulerian of out-degree 2 and, for \(b \neq 0\), strongly connected along the translation cycle.

The **sandpile group** \(S(\tau_b, \mu_{a,c})\) is the torsion subgroup of the cokernel of the out-Laplacian \(\Delta = 2I - P_{\tau_b} - P_{\mu_{a,c}}\). Equivalently, it is the cokernel of any \((p-1)\times(p-1)\) principal minor. Its order is the number of spanning arborescences rooted at a vertex.

The linear part \(a\) is the coordinate that survives conjugation. Translating the fixed point of \(\mu_{a,c}\) (which exists for \(a \neq 1\)) and scaling the translation length puts every such hook isomorphic to the pure hook \(b = 1\), \(c = 0\), same linear part. The sandpile group depends on \((p, a)\) only. Write \(S(p, a)\) for that group, and write \(\operatorname{ord}_p(a)\) for the multiplicative order of \(a\).

## Theorem A

If \(a\) is a primitive root modulo \(p\), then
\[
S(p, a) \cong \mathbb{Z}\big/\tfrac{2^p - 2}{p}\mathbb{Z}.
\]
The order is independent of which primitive root is used, of the translation length \(b \neq 0\), and of the translational part \(c\). It is twice an odd integer, hence congruent to \(2\) modulo \(4\).

## Theorem B

If \(a \neq 1\), then
\[
\dim_{\mathbb{F}_2} S(p, a)/2S(p, a) = \frac{p - 1}{\operatorname{ord}_p(a)}.
\]
In particular \(S(p, a)\) is cyclic of order \((2^p - 2)/p\) if and only if \(a\) is a primitive root modulo \(p\).

## Proof

**Reduction.** For \(a \neq 1\) let \(\beta = c(a - 1)^{-1}\), so \(\mu_{a,c}\) fixes \(\beta\). Conjugation by \(x \mapsto x + \beta\) fixes every translation and sends \(\mu_{a,c}\) to \(\mu_{a,0}\). Conjugation by \(x \mapsto b x\), for \(b \neq 0\), sends \(\tau_1\) to \(\tau_b\) and fixes \(\mu_{a,0}\). Both maps are graph isomorphisms, so the Smith form is unchanged. It is enough to treat \(\tau(x) = x + 1\) and \(\mu(x) = ax\).

**Order, when \(a\) is primitive.** Let \(\omega\) be a primitive complex \(p\)-th root of unity and \(e_\xi(x) = \omega^{\xi x}\). Then \(P_\tau e_\xi = \omega^\xi e_\xi\) and \(P_\mu e_\xi = e_{a\xi}\). The mode \(\xi = 0\) is the eigenvalue \(0\) on the constants. Because \(a\) generates \(F^\times\), the nonzero frequencies form a single \(\langle a\rangle\)-orbit of length \(p - 1\). On that orbit the Laplacian is the matrix \(D - U\), where \(D = \operatorname{diag}(c_j)\), \(c_j = 2 - \omega^{a^j}\), and \(U\) is the permutation matrix of the cycle \(j \mapsto j + 1\).

For \(r = 1\), \(\det(c_0 - 1) = c_0 - 1\). For \(r \ge 2\), the only permutations that meet nonzero entries of \(D - U\) are the identity and the full cycle \(\sigma(j) = j + 1\). Any proper nonempty set of subdiagonal choices forces the next column off the diagonal and hence the whole cycle. The identity contributes \(\prod c_j\). The \(r\)-cycle has sign \((-1)^{r-1}\) and \(r\) factors of \(-1\), so it contributes \(-1\). Thus \(\det(D - U) = \prod_{j=0}^{p-2}(2 - \omega^{a^j}) - 1\). The product runs over every nontrivial \(p\)-th root, and
\[
\prod_{k=1}^{p-1}(2 - \omega^k) = \frac{2^p - 1}{2 - 1} = 2^p - 1,
\]
so the determinant is \(2^p - 2\). The discrete Fourier matrix is invertible over \(\mathbb{C}\), and the product of the nonzero eigenvalues of \(\Delta\) is \(2^p - 2\).

That product equals the sum of the principal \((p-1)\)-minors. The digraph is Eulerian and strongly connected, so every cofactor equals the arborescence count \(\kappa = |S(p, a)|\). There are \(p\) principal cofactors, hence \(p\kappa = 2^p - 2\).

**Cyclicity.** A finite abelian group is cyclic exactly when, for every prime \(q\), at most one invariant factor is divisible by \(q\). For the square matrix \(\Delta\),
\[
\dim_{\mathbb{F}_q}(\operatorname{coker} \Delta)/q = \dim\ker(\Delta \bmod q).
\]
The rational corank is \(1\), and \(\operatorname{coker}\Delta \cong \mathbb{Z} \oplus S(p, a)\), so
\[
\dim S(p, a)/qS(p, a) = \dim\ker(\Delta \bmod q) - 1.
\]
It is enough to show the kernel dimension is at most \(2\).

If \(q \neq p\), pass to an extension containing the \(p\)-th roots of unity. Rank does not change. The same block decomposition applies: the trivial mode contributes one kernel dimension, and \(D - U\) has nullity \(1\) when \(\prod c_j = 1\) and nullity \(0\) otherwise, because \(v_{j+1} = c_j v_j\) determines a unique ray around the single cycle. Hence \(\dim\ker \le 2\).

If \(q = p\), represent functions \(F \to F\) as polynomials of degree less than \(p\), \(f = \sum_{k=0}^{p-1} b_k x^k\). The eigenvalue equation \(2f(x) - f(x+1) - f(ax) = 0\) rewrites as
\[
f(x+1) - f(x) = f(x) - f(ax).
\]
The coefficient of \(x^m\) on the right is \(b_m(1 - a^m)\). For \(1 \le m \le p-2\), primitivity gives \(1 - a^m \neq 0\), and the left side involves only \(b_k\) with \(k > m\). Those coefficients are triangular in \(b_{p-1}\). The degree \(0\) identity is one linear condition on that ray, and \(b_0\) is free. Hence again \(\dim\ker \le 2\).

Therefore every primary rank is at most \(1\), and \(S(p, a)\) is cyclic of the order already computed. Since \(2^{p-1} \equiv 1 \pmod{p}\) and \(2^{p-1} - 1\) is odd, \((2^{p-1} - 1)/p\) is an odd integer, and \(|S| = 2\cdot(\text{odd}) \equiv 2 \pmod{4}\).

**Two-rank for arbitrary \(a \neq 1\).** Over \(\mathbb{F}_2\), \(\Delta\) reduces to \(P_\tau + P_\mu\), so the kernel is the set of functions with \(f(ax) = f(x+1)\). The map \(S(u) = a(u - 1)\) satisfies \(f = f\circ S\), and every \(S\)-invariant function obeys the original equation because \(a\big((x+1) - \beta\big) = ax - \beta\) with \(\beta = a(a-1)^{-1}\). Thus \(f\) is constant on the cycles of \(S\). The translation \(z = u - \beta\) conjugates \(S\) to multiplication by \(a\) on \(F\), which has \(1 + (p-1)/\operatorname{ord}_p(a)\) cycles. The constants account for one dimension of \(\ker\Delta\), and the formula in Theorem B follows. If \(a\) is not primitive this dimension is at least \(2\), so \(S(p, a)\) is not cyclic. Combined with Theorem A, primitivity is necessary and sufficient for the cyclic Lyndon group.

## Load-bearing boundary

Each row is a witness recomputed by `verify_wave6c_foundry.py`.

| Hypothesis removed | Witness | What replaces the conclusion |
| --- | --- | --- |
| Linear part primitive | \(p=7\), \(a=2\), \(\operatorname{ord}=3\) | \(S \cong \mathbb{Z}/2 \times \mathbb{Z}/8\), order \(16\), while \((2^7-2)/7 = 18\). Two-rank \(2 = 6/3\). |
| Linear part not \(1\) | \(p=5\), edges \(x\to x+1\) and \(x\to x+2\) | \(S \cong \mathbb{Z}/11\). Two-rank \(0\), not \((5-1)/1 = 4\), and \(11 \neq 6\). |
| Prime field | \(n=9\), \(a=2\). Here \(2\) generates \((\mathbb{Z}/9\mathbb{Z})^\times\) | \(S \cong \mathbb{Z}/2 \times \mathbb{Z}/24\), order \(48\). The integer \(2^9-2 = 510\) is not divisible by \(9\). |
| Out-Laplacian, rather than \(I - P - D\) | \(p=5\), \(a=2\) | Smith form of the bare defect is \(\mathbb{Z}/4\), full rank. The hook sandpile is \(\mathbb{Z}/6\). |
| Both generators present | directed \(5\)-cycle alone | trivial sandpile, order \(1\). |
| Orientation | \(p=5\), \(a=2\), close under inverses \(x\mapsto x\pm 1\), \(x\mapsto 2x\), \(x\mapsto 3x\) | order \(57\), not \(6\). |

Stable under the reductions already used: for every odd prime \(p \le 47\), every primitive linear part, every translation length, and every translational part \(c\), the Smith form is exactly one summand \((2^p-2)/p\). For every non-generating \(a \neq 1\) the count of even invariant factors equals \((p-1)/\operatorname{ord}_p(a)\). Moving a proper linear part by \(c = 1\) does not change that Smith form.

## Certificate

`verify_wave6c_foundry.py` uses only the standard library, exact `int` arithmetic, and hand-raised failures. It audits every unit linear part on every odd prime \(p \le 47\) (312 units), the translation-length and affine-translate families for a primitive root at each such prime, and the six dropped-hypothesis witnesses above.

The withdrawn quad spectrum is not re-audited.

R4 (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) gave byte-identical stdout. `sha256(script)=c00704f4d78c54ac3b851971aafc89d8e8e075aa0c10967aeb0ed7ea9506b1c8`. `sha256(stdout)=b3bd1eef794a38f06a0eac31bab94300be86bb58b393e7f4f239179f831093eb`.

## What would kill AH

An \(N_0\) reading has to produce both the cyclic group and the two-rank jump from a named theorem in a few lines, including the independence of the primitive root and the failure on \(\mathbb{Z}/9\mathbb{Z}\) and on a circulant pair of translations. The order identity \(\kappa = (2^p-2)/p\) by itself is the cyclotomic evaluation in the proof; the cyclicity and the two-rank threshold are the part that has to be killed with it.
