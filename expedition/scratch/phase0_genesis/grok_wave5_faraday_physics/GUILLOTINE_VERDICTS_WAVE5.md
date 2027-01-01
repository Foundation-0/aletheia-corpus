# Guillotine verdicts — wave 5

Independent certificate: `guillotine_survivor_r4.py`.
Wider searches: `guillotine_independent.py` (separate arithmetic, no shared routines with the lab or with `verify_foundry_theorems.py`).

R4 on the survivor, all exit 0:

```
python3 -I -B guillotine_survivor_r4.py
python3 -I -O -B guillotine_survivor_r4.py
python3 -I -B -W error guillotine_survivor_r4.py
```

`int` and `fractions.Fraction` only. No `assert`. No floats.

No line below is `GENUINE_UNNAMED_DISCOVERY N2`. No line is `SURVIVED_REFINED N1`.

The foundry statements FD-A, FD-A2, and FD-B are true on every corner that was run. They are classical identities written in dilation coordinates. The miner training product for scale-squares is a different, false count.

## Verdicts

| Id | Statement | Verdict |
| --- | --- | --- |
| FD-A | \(\det(aS+cD)=(-1)^{n-1}a^{n-t}\prod_{L\in C(t)}(a^L+(-1)^{L-1}c^L)\) on any commutative ring | `PROVED_KNOWN_IN_DISGUISE` |
| FD-A2 | Field kernel dimension of \(\Phi\) equals the number of resonant doubling cycles, with the \(a=0\) clauses | `PROVED_KNOWN_IN_DISGUISE` |
| FD-B | Doubling-equivariant labels factor as \(\prod_{L\in C(t)} N(\sigma;k,L)\), with the \(k=0\) and \(k=1\) formulae | `KILLED_TRIVIAL` |
| M-C | Training product \(\prod_L\lvert\{g:g^{2^L-1}=g\}\rvert\) for \(h(2i)=h(i)^2\) | `FALSIFIED_COUNTEREXAMPLE` |
| M-SNF | Odd-\(n\) Smith form of \(I-sD\): one \(\mathbb{Z}/2\) per negative doubling cycle | `PROVED_KNOWN_IN_DISGUISE` |
| M-KINK | Folded map \((a,b)\mapsto(b,\lvert 2a-b\rvert)\) has no exotic cycle | `KILLED_TRIVIAL` |
| M-SHELL | Dyadic shell pump condenses every finite seed onto shell 0 | `FALSIFIED_COUNTEREXAMPLE` |
| M-RING | Odd-ring excess push reaches equilibrium in at most one step | `FALSIFIED_COUNTEREXAMPLE` |
| M-TETRA | Face-holonomy count in a set \(S\) equals \(\lvert S\rvert^3\) after the \(K_4\) gauge fix | `KILLED_TRIVIAL` for subgroups; `FALSIFIED_COUNTEREXAMPLE` for \(\{g:g^2=e\}\) in \(S_3\) |
| M-PRISM | Central prism orbits equal \(\lvert Z(G)\rvert^4\) | `KILLED_TRIVIAL` |
| M-MED | Median stencil has only period-1 cycles | Period 2 is impossible (`KILLED_TRIVIAL` lemma). Idempotence is `FALSIFIED_COUNTEREXAMPLE`. Period \(\ge 3\) was absent in the exhaustive boolean search through \(n=20\); that search is not a universality proof and is not a discovery. |

Foundry withdrawals of the signed-cycle Smith form, the kink threshold, and a ring fixed-point law match these kills. Sum preservation for the odd-ring push is the partition of each excess and is `KILLED_TRIVIAL`. Singularity of the mix operator is the constant kernel and is `KILLED_TRIVIAL`.

## FD-A — functional-graph characteristic polynomial

Write \(n=2^kt\), \(t\) odd, \(C(t)\) the cycle lengths of \(y\mapsto 2y\) on \(\mathbb{Z}/t\mathbb{Z}\), \((Su)_i=u_{i+1}\), \((Du)_i=u_{2i}\).

The foundry formula and the training formula are the same polynomial. For even \(n\), \((-1)^{n-1}=-1\), which is the single minus the training code attached whenever \(k\ge 1\).

Why it is textbook:

- \(\Phi=S(aI+cQ)\) with \(Q=S^{-1}D\), and \(\det S=(-1)^{n-1}\).
- \(Q\) is the adjacency matrix of the function \(f(i)=2(i-1)\). For any finite function, \(\det(aI+c\,\mathrm{Adj}(f))=a^{\#\mathrm{transients}}\prod_{\mathrm{cycles}}(a^L+(-1)^{L-1}c^L)\). That is the Leibniz expansion of the characteristic polynomial of a functional graph: sources contribute the diagonal factor \(a\), and each cycle contributes the classical two-term cycle factor.
- \(y=i-2\) conjugates \(f\) to doubling. Recurrent points of doubling on \(\mathbb{Z}/2^kt\mathbb{Z}\) are the subgroup \(2^k\mathbb{Z}/n\mathbb{Z}\) of order \(t\), and the induced permutation is doubling on \(\mathbb{Z}/t\mathbb{Z}\). That is the standard cycle type of \(\times 2\) in the 2-adics.

For odd \(n\) the same determinant is the DFT/Vandermonde block determinant: translation is diagonal on characters, dilation permutes a character orbit, the sum of each doubling orbit is \(0\) in \(\mathbb{Z}/n\mathbb{Z}\), and each orbit block is \(a^L+(-1)^{L-1}c^L\).

Independent checks, all matched:

- Polynomial identity for each \(n\le 24\) and for \(n\in\{27,32\}\): the slice \(a=1\), \(c=0,\ldots,n\) fixes every coefficient of the homogeneous degree-\(n\) polynomial, plus the off-slice pairs \((0,0),(0,1),(5,-3),(4,4),(-2,7),(3,1)\).
- Exact spots \((n,a,c)\in\{(28,6,-3),(36,2,-1),(45,1,4),(48,1,1),(48,3,5),(64,1,1)\}\).
- \(\mathbb{Q}(\sqrt{2})\) for \(n\le 9\) at \(a=1+\sqrt{2}\), \(c=1-\sqrt{2}\), and in the survivor at \(a=1+\sqrt{2}\), \(c=3-\sqrt{2}\).
- Recurrent cycle type of \(f(i)=2(i-1)\) equals \(C(t)\) for every \(n\le 80\).

Commutative coefficients are necessary. For quaternion values \(a=i\), \(c=j\) and \(n=2\), the two association orders give \(-a(a+c)=1-k\) and \(-(a+c)a=1+k\).

## FD-A2 — kernel of the same operator

On a field, a source is a slave of its image under \(w_y=\rho w_{2y}\), \(\rho=-a^{-1}c\), and a cycle of length \(L\) contributes one dimension exactly when \(a^L+(-1)^{L-1}c^L=0\). Transients add none. This is the geometric kernel of a functional-graph operator, read off the same cycle polynomial.

Clause \(a=0\), \(c\neq 0\): \((\Phi u)_i=c\,u_{2i}\) kills precisely the even coordinates, so the dimension is \(0\) for odd \(n\) and \(n/2\) for even \(n\).

In characteristic \(2\) with \(a=c=1\), every cycle weight is \(1+1=0\), so the nullity equals \(\lvert C(t)\rvert\). Checked for every \(n\le 80\), and at \(48,64,96,105,128,135\).

Full rank check: every pair \((a,c)\) in \(\mathbb{F}_p\) for \(p\in\{2,3,5,7,11\}\) and every \(n\le 35\) together with \(\{45,48,49,63\}\). Zero mismatches. The survivor repeats \(p\in\{2,3,5\}\) on a smaller \(n\) list.

The field hypothesis is sharp. Over \(\mathbb{Z}/8\mathbb{Z}\), \(a\) need not be invertible, and clause 1 divides by \(a\).

## FD-B — delay line on the doubling graph

\(h(2x)=\sigma(h(x))\) says that \(h\) is a graph map from the functional graph of \(\times 2\) into the functional graph of \(\sigma\).

Invariant pieces multiply. CRT splits \(\mathbb{Z}/2^kt\mathbb{Z}\) into \(\mathbb{Z}/2^k\mathbb{Z}\times\mathbb{Z}/t\mathbb{Z}\), and \(\times 2\) preserves each slab \(\mathbb{Z}/2^k\mathbb{Z}\times C\). On a slab the model is \((\alpha,j)\mapsto(2\alpha,j+1)\). The product over \(L\in C(t)\) is that partition.

- \(k=0\): a closed delay line. The count is \(\lvert\{g:\sigma^L(g)=g\}\rvert\).
- \(k=1\): the delay line on \(\alpha=0\), plus a free preimage at each \(\alpha=1\) site. The displayed preimage product is that sentence.

Group squaring is the special case \(\sigma(g)=g^2\), and \(g^{2^L}=g\) is \(g^{2^L-1}=e\).

Independent matches, zero mismatches: constant maps, the transposition \(\sigma=(0\ 1)\), the uneven fiber \(\sigma=(0\mapsto 0,\ 1\mapsto 0,\ 2\mapsto 1)\), and a 4-element map, for every \(n\) whose state space was at most \(8\cdot 10^4\); the \(k=1\) formula against the model for cycle lengths \(1\) through \(6\); survivor recomputes the uneven fiber at lengths \(1,2,3\), the \(n=6\) product, and the \(n=12\) swap product.

## Exact counterexamples

### M-C, training scale-square product

The training factor on a cycle of length \(L\) counts \(g^{2^L-1}=g\). The equivariant count counts \(g^{2^L}=g\).

| Group | \(n\) | Training product | Exhaustive count |
| --- | ---: | ---: | ---: |
| \(S_3\) | 1 | 6 | 1 |
| \(S_3\) | 3 | 24 | 3 |
| \(S_3\) | 2 | odd-part reduction gives 1 | 4 |
| \(Q_8\) | 5 | 16 | 1 |
| Heisenberg mod \(4\) | 1 | 64 | 1 |
| Heisenberg mod \(3\) | 7 | 19683 | 1 |

The \(n=7\) Heisenberg count is the cycle lemma, not a \(27^7\) listing: cycle lengths are \(1,3,3\), and \(g^{2^L-1}=e\) holds only for the identity on each of them. The same group at \(n=3\) gives \(27\) on both the wrong product and the right product, because the factors trade places. Agreement on that one row does not save the product.

\(S_3\) at \(n=2\) kills the odd-part shortcut on even rings: \(h(0)=e\) and \(h(1)^2=e\), and \(S_3\) has four solutions of \(x^2=e\).

### M-SHELL

Length 2, seed \((0,1)\). The update returns \((0,1)\). The top cell of an odd residue never moves.

Length 3, seed \((0,0,2)\). The orbit is \((0,0,2)\to(0,1,1)\), and \((0,1,1)\) is fixed, with mass left in the tail.

### M-RING

\(n=5\), height unrestricted, seed \((0,3,1,0,0)\):

\[
(0,3,1,0,0)\mapsto(0,2,2,0,0)\mapsto(0,2,1,0,1)
\]

and \((0,2,1,0,1)\) is fixed. Sum is \(4\) at every step. Equilibrium time is \(2\). The \(H=3\) training rows, where every time was in \(\{0,1\}\), stop at that alphabet.

### M-TETRA

After the spanning-star gauge on \(K_4\), the three cotree edges are free and the fourth face word is \(g_{12}g_{23}g_{13}^{-1}\). Every subgroup is closed under that word, so the count is \(\lvert S\rvert^3\). For the center this is \(\lvert Z\rvert^3\).

In \(S_3\) the set \(\{g:g^2=e\}\) has four elements and is not a subgroup. The same triple count is \(46\), and \(4^3=64\).

### M-PRISM

The gauge-fixed central count is \(1=\lvert Z(S_3)\rvert^4\) and \(16=\lvert Z(Q_8)\rvert^4\). A triangular prism has cyclomatic number \(E-V+1=4\). Central holonomy on a tree gauge is \(H^1(-,Z)\).

### M-SNF

For odd \(n\in\{5,7,9,15\}\), one sign flip on each of \(k\) distinct doubling cycles produces Smith diagonals \(1^{n-\lvert C\rvert}\) followed by \(2^k\). Two flips on the same cycle leave the sign product \(+1\) and contribute no factor \(2\). The count is per negative cycle. It is the cokernel of \(I\) minus a signed permutation. Even \(n\) is outside that theorem: doubling is not a permutation. Foundry withdrawal stands.

### M-KINK

On \(\mathbb{Z}_{\ge 0}^2\), \(\max(a,b)\) never falls. If \(a>b\), the image is \((b,2a-b)\) and the max strictly rises. A cycle cannot visit \(a>b\). In the region \(a\le b\) the only return to itself is the diagonal. Every point of a cycle is an image, so the second coordinate is nonnegative and the first coordinate is a previous second coordinate. The same max argument applies to \(\mathbb{Z}[\sqrt{2}]\) with the archimedean absolute value. A conjugate-sign fold on coefficient box \(2\) produced no exotic cycle either; that search is finite and is not needed for the nonnegative theorem.

The locked-mass statement "\(m/\gcd(a,b)\) is a power of \(2\)" is the determinant \(\pm 2\) of each signed step, read backwards from \((m,m)\). The origin is the degenerate fixed point where the gcd is \(0\).

### M-MED

Idempotence fails for every \(n\ge 3\):

\[
(0,0,1,0,\ldots,0)\mapsto(0,1,0,\ldots,0)\mapsto(0,0,\ldots,0).
\]

Period \(2\) is impossible on every finite chain, including the archimedean order on \(\mathbb{Z}[\sqrt{2}]\). Threshold slices of a chain-valued median are boolean majority maps for the stencil \(\{i,2i,i+1\}\), and they evolve independently. A boolean period-\(2\) pair has disagreement set \(D=\{i:u_i=1,v_i=0\}\). Membership in \(D\) is invariant under \(i\mapsto i+2\) and under \(i\mapsto 4i\), so \(D\) contains a whole coset of \(2\mathbb{Z}/n\mathbb{Z}\). For odd \(n\) that coset is everything, and the constant-\(1\) vector is fixed. For even \(n\) the two chessboards both fail majority at an even site. The survivor checks both chessboards at \(n=8\).

Boolean majority has only period-\(1\) cycles for every \(n\le 20\) (exhaustive; the survivor repeats \(n\in\{8,12,14\}\)). Residue alphabets in the independent sweep, including even \(n\) and moduli through \(5\), likewise showed only period \(1\). A small archimedean \(\mathbb{Z}[\sqrt{2}]\) box at \(n=2\) and \(n=3\) showed only period \(1\). None of that enumerates every \(n\). It is not promoted.

## Certificate map

The survivor recomputes: the determinant identity on \(n\le 12\) and on the listed \(\mathbb{Z}[\sqrt{2}]\) samples; FD-A2 on \(p\in\{2,3,5\}\) and the listed \(n\); the \(S_3\) counts \(1,4,3\); the uneven-fiber \(k=1\) formula; the unary products at \(n=6\) and \(n=12\); both shell seeds; the ring orbit of length \(2\); the \(S_3\) count \(46\); the median transient; boolean periods through \(n=14\); the kink max increase on four seeds.
