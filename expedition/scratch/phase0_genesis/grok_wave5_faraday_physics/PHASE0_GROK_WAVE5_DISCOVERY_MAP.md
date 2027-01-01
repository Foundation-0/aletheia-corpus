# Phase-0 Wave-5 Discovery Map

Status: foundry proposal. Guillotine verdicts are not in yet. Nothing in this file is marked closed.

Proofs and the certificate live in `DEFINITION_FOUNDRY_PROOFS.md` and `verify_foundry_theorems.py`. The script passed `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with no failures. It uses no floating point and no `assert`.

## FD-A. Dilation-shift determinant

Operator on functions \(\mathbb{Z}/n\mathbb{Z} \to R\), for any commutative ring \(R\):

\[
(\Phi u)_i = a u_{i+1} + c u_{2i}.
\]

Write \(n = 2^k t\) with \(t\) odd, and let \(C(t)\) be the cycle lengths of \(y \mapsto 2y\) on \(\mathbb{Z}/t\mathbb{Z}\). Then

\[
\det\Phi = (-1)^{n-1} a^{n-t} \prod_{L \in C(t)}\bigl(a^L + (-1)^{L-1} c^L\bigr).
\]

One coordinate does the work: \(y = i - 2\) conjugates \(S^{-1}D\) to doubling. Every recurrent cycle sits on the subgroup \(2^k\mathbb{Z}/n\mathbb{Z}\) of order \(t\). Transients contribute only the monomial \(a^{n-t}\).

Checked on \(\mathbb{Z}\) through \(n = 105\), on composite moduli including \(105\), and on \(\mathbb{Z}[\sqrt{2}]\) through \(n = 16\).

Boundary: commutative coefficients only. No Smith form over \(\mathbb{Z}\) is claimed.

## FD-A2. Kernel over a field

On a field \(F\):

| Coefficients | Dimension of \(\ker\Phi\) |
| --- | --- |
| \(a \neq 0\) | number of \(L \in C(t)\) with \(a^L + (-1)^{L-1} c^L = 0\) |
| \(a = 0\), \(c \neq 0\), \(n\) odd | \(0\) |
| \(a = 0\), \(c \neq 0\), \(n\) even | \(n/2\) |
| \(a = c = 0\) | \(n\) |

When \(a\) is a unit, points outside the odd-part cycles add no kernel. In characteristic \(2\), \(S+D\) has nullity \(|C(t)|\) for every \(n\).

Checked for primes \(2, 3, 5, 7, 11\) and \(n\) through \(49\), including \(420\) explicit cycle bases.

Boundary: this is a field statement. It does not describe the invariant factors over \(\mathbb{Z}\).

## FD-B. Doubling-equivariant count

For an arbitrary self-map \(\sigma\) of a finite set \(M\), the maps \(h\) with \(h(2x) = \sigma(h(x))\) are counted by

\[
\prod_{L \in C(t)} N(\sigma; k, L),
\]

where \(N(\sigma; k, L)\) counts \(\sigma\)-equivariant labelings of \((\alpha, j) \mapsto (2\alpha, j+1)\) on \(\mathbb{Z}/2^k\mathbb{Z} \times \mathbb{Z}/L\mathbb{Z}\).

Closed forms that are part of the claim:

- \(k = 0\): \(N = |\{g : \sigma^L(g) = g\}|\).
- \(k = 1\): sum over those \(g\) of \(\prod_{j < L} |\sigma^{-1}(\sigma^{j+1}(g))|\).

If \(\sigma\) is squaring in a group and \(n\) is odd, the \(k = 0\) count is \(\prod_L |\{g : g^{2^L-1} = e\}|\).

The training sweep multiplied \(|\{g : g^{2^L-1} = g\}| = |\{g : g^{2^L-2} = e\}|\) instead. That product disagrees with the exhaustive counts on \(S_3\), \(A_4\), \(Q_8\) and the Heisenberg group mod \(3\). The corrected count matches those rows, including even \(n \in \{2, 4, 6\}\), and it matches holdout searches on the dihedral groups of orders \(8, 10, 14\), on \(C_{11}\), and on the Heisenberg group mod \(5\). The same product matches searches for self-maps that are not group squarings, including the multiplicative monoids \(\mathbb{Z}/8\mathbb{Z}\), \(\mathbb{Z}/9\mathbb{Z}\) and \(\mathbb{Z}/15\mathbb{Z}\).

Boundary: for \(k \geq 2\), \(N(\sigma; k, L)\) stays defined as the model count. No shorter preimage product is claimed there.

## Withdrawn

| Candidate | Disposition |
| --- | --- |
| Signed doubling, Smith form versus sign pattern | Classical cokernel of \(I\) minus a signed permutation: one \(\mathbb{Z}\) per positive cycle, one \(\mathbb{Z}/2\mathbb{Z}\) per negative cycle. Not offered. |
| Kink \((a,b) \mapsto (b, \lvert 2a-b\rvert)\) | Unsigned map preserves \(2a+b\). The absolute value does not. Orbits in the training box were left unfinished. No law stated. |
| Ring excess pushed along doubling | Division by \(2\) kills an excess of \(1\), so equilibrium is strictly larger than constancy on doubling cycles. No law stated. |

## Attacks that would change a line

- A commutative ring and a pair \(a, c\) whose dilation-shift determinant is not the product in FD-A.
- A field, a unit \(a\), and an \(n\), whose kernel dimension is not the bad-cycle count in FD-A2. Characteristic \(2\) and high powers of \(2\) are in scope.
- A self-map \(\sigma\), including one with unequal fibers, whose equivariant count on \(\mathbb{Z}/2^k t\mathbb{Z}\) is not the product of the model counts. The \(k = 1\) preimage product is in scope.
- Evidence that FD-A or the odd case of FD-B is a named textbook identity with no remainder beyond the coordinate \(y = i - 2\). The leaf expansion of \(\det(aI + cQ)\) and the fixed-point count for a permutation are classical. The claim that would have to be classical with them is the identification of every \(n\), including non-bijective doubling, with \(C(t)\) and the model graphs \(\mathbb{Z}/2^k \times \mathbb{Z}/L\).
