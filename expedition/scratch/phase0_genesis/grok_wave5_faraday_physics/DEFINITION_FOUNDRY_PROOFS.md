# Definition Foundry Proofs

Exact identities for the dilation-shift operator and for doubling-equivariant maps. Coefficient arithmetic is integral or rational. The certificate script is `verify_foundry_theorems.py`.

## Notation

Write \(n = 2^k t\) with \(t\) odd and \(k \geq 0\). Let \(C(t)\) be the multiset of cycle lengths of the permutation \(y \mapsto 2y\) on \(\mathbb{Z}/t\mathbb{Z}\).

On functions \(u\) indexed by \(\mathbb{Z}/n\mathbb{Z}\),

\[
(Su)_i = u_{i+1}, \qquad (Du)_i = u_{2i}, \qquad \Phi = aS + cD.
\]

So \((\Phi u)_i = a\, u_{i+1} + c\, u_{2i}\).

## Theorem A (determinant, any commutative ring)

Let \(R\) be a commutative ring and let \(a, c \in R\). Then

\[
\det \Phi = (-1)^{n-1}\, a^{n-t} \prod_{L \in C(t)} \bigl(a^L + (-1)^{L-1} c^L\bigr).
\]

The empty product is \(1\), and \(a^0 = 1\) in \(R\), including when \(a = 0\).

### Proof

The shift \(S\) is the permutation matrix of the \(n\)-cycle \(i \mapsto i+1\), so \(\det S = (-1)^{n-1}\). Its inverse is the integer matrix \((S^{-1}u)_i = u_{i-1}\). Therefore

\[
\Phi = S\bigl(aI + c\, S^{-1}D\bigr).
\]

Let \(Q = S^{-1}D\). Row \(i\) of \(Q\) has a single \(1\), in column \(f(i) = 2(i-1)\). Hence

\[
\det \Phi = (-1)^{n-1} \det(aI + cQ).
\]

Translate coordinates by \(y = i - 2\). Then \(f(i) - 2 = 2(i - 2)\), so \(f\) is multiplication by \(2\) on this coordinate.

The image of multiplication by \(2^m\) on \(\mathbb{Z}/n\mathbb{Z}\) is the subgroup \(2^m\mathbb{Z}/n\mathbb{Z}\). For every \(m \geq k\) that subgroup equals \(H = 2^k\mathbb{Z}/n\mathbb{Z}\). Indeed \(2^m = 2^k \cdot 2^{m-k}\) and \(2^{m-k}\) is a unit modulo \(t\), so it permutes the odd coordinate. The set \(H\) has \(t\) elements. Multiplication by \(2\) preserves \(H\) and, under \(y = 2^k r \leftrightarrow r \in \mathbb{Z}/t\mathbb{Z}\), it is the doubling map of the odd ring. Every cycle of a self-map lies in all forward images, hence in \(H\). So \(f\) has exactly \(t\) recurrent points, the transient count is \(n-t\), and the recurrent cycle type is \(C(t)\).

It remains to evaluate \(\det(aI + cQ)\). While a transient point exists, some point \(p\) has indegree \(0\) and is not a fixed point: walk backward along \(f\) from any transient and stop at indegree \(0\). Column \(p\) of \(aI + cQ\) is then \(a\) times the corresponding basis vector, because no row reads column \(p\) through \(Q\), and the \(Q\)-entry of row \(p\) itself sits in column \(f(p) \neq p\). The cofactor sign of a diagonal entry is \(+1\), so the determinant equals \(a\) times the same determinant on the complement. After \(n-t\) deletions,

\[
\det(aI + cQ) = a^{n-t} \det(aI + cP),
\]

where \(P\) is the permutation matrix of \(f\) on the recurrent set.

On that permutation, expand by the Leibniz formula. A \(1\)-cycle contributes a diagonal entry \(a+c\), which is the factor \(a + (-1)^0 c\). For the complementary permutation, whose cycles all have length at least \(2\), row \(i\) has \(a\) in column \(i\) and \(c\) in column \(\rho(i)\), and those columns differ. A permutation \(\pi\) contributes to the determinant only when \(\pi(i) \in \{i, \rho(i)\}\) for every \(i\). If \(S = \{i : \pi(i) = \rho(i)\}\), injectivity forces \(S\) to be invariant under \(\rho\): otherwise some \(i \in S\) has \(\rho(i) \notin S\), and then \(\pi(i) = \pi(\rho(i))\). The invariant sets are unions of cycles. The sign of an \(L\)-cycle is \((-1)^{L-1}\), so

\[
\det(aI + cP) = \prod_{L \in C(t)} \bigl(a^L + (-1)^{L-1} c^L\bigr).
\]

Multiplying by \(\det S\) is Theorem A.

The same polynomial identity is what the script evaluates on \(\mathbb{Z}\) and, by the regular representation, on \(\mathbb{Z}[\sqrt{2}]\).

## Theorem A2 (kernel over a field)

Let \(F\) be a field and let \(a, c \in F\). View \(\Phi\) on \(F^n\).

1. If \(a \neq 0\), then \(\dim \ker \Phi\) equals the number of lengths \(L \in C(t)\) for which \(a^L + (-1)^{L-1} c^L = 0\).
2. If \(a = 0\) and \(c \neq 0\), then \(\dim \ker \Phi = 0\) when \(n\) is odd, and \(\dim \ker \Phi = n/2\) when \(n\) is even.
3. If \(a = c = 0\), then \(\dim \ker \Phi = n\).

In characteristic \(2\), with \(a = c = 1\), every return weight vanishes, so clause 1 says \(\dim \ker(S+D) = |C(t)|\). That is the nullity observed on the training sweep, including at pure powers of \(2\).

### Proof

Clause 3 is immediate. For clause 2, \((\Phi u)_i = c\, u_{2i} = 0\) forces \(u\) to vanish on \(2\mathbb{Z}/n\mathbb{Z}\). When \(n\) is odd that subgroup is the whole ring. When \(n\) is even it has index \(2\), the constraints are one independent condition per even index, and the indicators of the odd indices are a basis of the kernel.

For clause 1, set \(w_y = v_{y+2}\) where \(v\) is a column vector. The equation \(a v_i + c v_{2i-2} = 0\) becomes \(a w_y + c w_{2y} = 0\), hence

\[
w_y = \rho\, w_{2y}, \qquad \rho = -a^{-1} c.
\]

Iterating, \(w_y = \rho^k w_{2^k y}\), and \(2^k y\) lands in the subgroup \(H\) of Theorem A. On \(H\), doubling is a permutation of cycle type \(C(t)\). Along a cycle of length \(L\), the relation forces \((\rho^L - 1) w = 0\).

Now \(\rho^L = 1\) if and only if \((-c/a)^L = 1\), if and only if \(a^L + (-1)^{L-1} c^L = 0\). If the weight is nonzero, \(w\) vanishes on that cycle and on every point that flows into it. If the weight vanishes, then \(\rho^L = 1\). Since \(L \geq 1\), this forces \(\rho \neq 0\), and therefore \(c \neq 0\). The solutions on that cycle are one-dimensional: the value at a base point is free, and \(w(2z) = \rho^{-1} w(z)\) propagates it. Every other point is then forced by \(w_y = \rho^k w_{2^k y}\). Two preimages of the same point receive the same value, because both are computed from that image. Distinct bad cycles contribute independent parameters, and good cycles contribute none. This is clause 1.

## Theorem B (doubling-equivariant maps)

Let \(M\) be a finite set and let \(\sigma: M \to M\) be any function. Call \(h: \mathbb{Z}/n\mathbb{Z} \to M\) doubling-equivariant when \(h(2x) = \sigma(h(x))\) for every \(x\). Let \(N(\sigma; k, L)\) be the number of maps

\[
h: \mathbb{Z}/2^k\mathbb{Z} \times \mathbb{Z}/L\mathbb{Z} \to M
\]

satisfying \(h(2\alpha,\, j+1) = \sigma(h(\alpha, j))\), with \(j+1\) taken modulo \(L\).

Then the number of doubling-equivariant maps on \(\mathbb{Z}/n\mathbb{Z}\) is

\[
\prod_{L \in C(t)} N(\sigma; k, L).
\]

Furthermore

\[
N(\sigma; 0, L) = \bigl|\{g \in M : \sigma^{L}(g) = g\}\bigr|,
\]

\[
N(\sigma; 1, L) = \sum_{\sigma^{L}(g)=g} \prod_{j=0}^{L-1} \bigl|\sigma^{-1}(\sigma^{j+1}(g))\bigr|.
\]

Here \(\sigma^L\) means the iterate of the unary map \(\sigma\), which is defined for an arbitrary self-map. No multiplication on \(M\) is required.

### Proof

The Chinese Remainder Theorem gives \(\mathbb{Z}/n\mathbb{Z} \cong \mathbb{Z}/2^k\mathbb{Z} \times \mathbb{Z}/t\mathbb{Z}\), and doubling acts by \((\alpha, b) \mapsto (2\alpha, 2b)\). Split the odd coordinate into doubling cycles. If \(C\) is one such cycle, of length \(L\), the slab \(\mathbb{Z}/2^k\mathbb{Z} \times C\) is invariant. Numbering the cycle by \(j \mapsto 2^j b\) converts doubling on that slab into \((\alpha, j) \mapsto (2\alpha, j+1)\). The slabs partition the ring, and equivariance does not cross slabs, so the counts multiply.

For \(k = 0\) the model is a pure \(L\)-cycle. Equivariance says \(h(j+1) = \sigma(h(j))\), so the labeling is the orbit of \(g = h(0)\) under \(\sigma\), and closing the cycle is exactly \(\sigma^L(g) = g\).

For \(k = 1\) the points are \((0, j)\) and \((1, j)\). Both \((0, j)\) and \((1, j)\) double to \((0, j+1)\). The slice \(\alpha = 0\) is a \(k = 0\) labeling: choose \(g\) with \(\sigma^L(g) = g\) and set \(h(0, j) = \sigma^j(g)\). Each value \(h(1, j)\) is then an arbitrary preimage, under \(\sigma\), of \(\sigma^{j+1}(g)\), and the \(L\) choices are independent.

### Group square

If \(M = G\) is a group and \(\sigma(g) = g^2\), then \(\sigma^L(g) = g^{2^L}\), and \(g^{2^L} = g\) if and only if \(g^{2^L-1} = e\). For odd \(n\),

\[
\bigl|\{h : h(2i) = h(i)^2\}\bigr| = \prod_{L \in C(n)} \bigl|\{g \in G : g^{2^L-1} = e\}\bigr|.
\]

The training product instead counted solutions of \(g^{2^L-1} = g\), equivalently \(g^{2^L-2} = e\). For \(L = 1\) that condition is \(g^0 = e\), which every group element satisfies, so the training factor was \(|G|\) on every \(1\)-cycle. The exhaustive counts for \(S_3\), \(A_4\), \(Q_8\) and the Heisenberg group modulo \(3\), at \(n \in \{1,3,5,7\}\) and at the even rows \(n \in \{2,4,6\}\), match Theorem B and reject that shift.

## Boundaries that are part of the statement

- Theorem A uses a commutative coefficient ring, because the determinant is the Leibniz polynomial. It is not stated for noncommutative coefficients.
- Theorem A2 uses a field. No Smith normal form over \(\mathbb{Z}\) is claimed. Over \(\mathbb{Z}\), \(S+D\) can have a kernel of rank different from the field coranks above.
- For \(k \geq 2\), Theorem B defines \(N(\sigma; k, L)\) as the model count. It does not give a preimage product shorter than that count.
- Nothing below is claimed.

### Withdrawn: signed doubling

For a signing \(s_i = \pm 1\) and \((Kv)_i = v_i - s_i v_{2i}\) with \(n\) odd, the observed Smith form is one free \(\mathbb{Z}\) summand per positive doubling cycle and one \(\mathbb{Z}/2\mathbb{Z}\) summand per negative doubling cycle, up to unit invariant factors. That is the cokernel of \(I\) minus a signed permutation, read on the cycles of a permutation. It is recorded here so it is not offered as a new theorem.

### Withdrawn: kink orbit

The unsigned map \((a, b) \mapsto (b, 2a-b)\) preserves \(2a+b\). The folded map \((a, b) \mapsto (b, |2a-b|)\) does not. The training box left a positive number of orbits unresolved inside the step cap. No threshold or locked-mass formula is stated.

### Not a fixed-point law: ring redistribution

The integer update that pushes half of a positive excess \(u_i - u_{2i}\) along the doubling arrow fixes some states that are not constant on doubling cycles, because an excess of \(1\) is killed by division by \(2\). Constancy on cycles is sufficient for equilibrium and not necessary.

## What the script checks

`verify_foundry_theorems.py` uses `int` and `fractions.Fraction` only. It raises `SystemExit` on failure. It contains no `assert` statement.

- Matrix identity \(\Phi = S(aI + cQ)\) and the recurrent-set description, for \(n\) up to \(32\).
- Theorem A on \(\mathbb{Z}\) for every training \(n\) in the sweep and for the holdouts \(17, 19, 23, 25, 27, 29, 31, 32, 35, 45, 48, 49, 63, 64, 75, 81, 105\), across coefficients that include \(0\), negatives, and \(c = -a\). The same integers are reduced modulo \(4, 6, 8, 9, 12, 15, 16, 105\).
- Theorem A on \(\mathbb{Z}[\sqrt{2}]\) for \(n \leq 16\), with coefficients such as \(1+\sqrt{2}\) and \(-1+3\sqrt{2}\).
- Theorem A2 for primes \(2, 3, 5, 7, 11\), all coefficients in the prime field, and \(n\) through \(49\). For \(420\) singular cases with \(a \neq 0\), the script builds the cycle basis from the proof and checks that it lies in the kernel and is linearly independent. The odd-support basis is checked for \(a = 0\), \(c = 1\).
- Theorem B for self-maps that are not group squarings, including a constant map, an uneven fiber map, and multiplication-by-squaring on the monoids \(\mathbb{Z}/8\mathbb{Z}\), \(\mathbb{Z}/9\mathbb{Z}\) and \(\mathbb{Z}/15\mathbb{Z}\). Odd \(n\) through \(21\) compares an index-ordered search with the fixed-point product. Even \(n\) through \(28\) compares that search with the product of model counts. The \(k = 0\) and \(k = 1\) formulae are compared with the model search for cycle lengths through \(6\).
- The group corollary on \(S_3, A_4, Q_8\), cyclic groups, the dihedral groups of orders \(8, 10, 14\), and the Heisenberg groups modulo \(3\) and \(5\).

Commands that all exited \(0\) on this script:

```
python3 -I -B verify_foundry_theorems.py
python3 -I -O -B verify_foundry_theorems.py
python3 -I -B -W error verify_foundry_theorems.py
```
