# Exact Hodge–Tate–Motives investigation

## 1. Executive verdict

I completed the exact computation for **all 42 composite degrees \(4\le d\le60\)** and dimensions \(2m=2,4,6\). The Python verifier at the end passed in **14,473,526,106 nanoseconds** on cloud Python 3.12.14, using integer and rational arithmetic throughout.

Three particularly useful conclusions emerged.

* **Every Fermat Hodge character has exactly its Tate slope at every good prime.** Consequently, slopes alone cannot distinguish inductive and non-inductive Hodge classes.
* **There is a genuine second-Witt-level distinction at \(d=35,\ p=2\).** A normalized Frobenius-fixed class modulo \(2\) fails to lift to a fixed class modulo \(4\). The obstruction occurs on precisely 24 of the 28 locally non-inductive eight-entry multisets in that degree.
* **Two ordinary simple abelian fourfolds over \(\mathbb F_5\) can have identical Galois permutation and polarization-pairing graphs, yet different exotic Tate ranks.** This disproves a criterion based solely on that graph. A valuation-labelled replacement works.

### Novelty convention

- **N0** — classical mathematics or a direct standard consequence.
- **N1** — an explicit derivation, computational certificate, or sharpened formulation established here. No claim of publication priority.
- **N2** — a genuinely new research theorem with novelty established against the literature. I make **no N2 claims**.

| Question | Exact verdict | Status |
|---|---|---|
| Fermat Hodge census | \(47,471,536,947\) ordered primitive Hodge characters across the requested census | N1 computation |
| Shioda induction | 858 locally non-inductive six-entry multisets and 1,870 locally non-inductive eight-entry multisets | N1 computation |
| Recursive induction | 25,410 eight-entry multisets outside the recursive closure | N1 computation |
| Fermat slopes | Every balanced character has slope \(m\) for every \(p\nmid d\) | N0 |
| Odd prime-power degrees | Explicit classification of local obstructions by a rooted-tree calculation | N1 derivation |
| Second Witt level | \(d=35,p=2\), normalized return \(=-1\), indistinguishable from \(+1\) modulo \(2\), distinguishable modulo \(4\) | N1 witness |
| Abelian exotic classes | Minimal dimension \(g=4\), minimal codimension \(2\), explicit ordinary simple examples | N0/N1 |
| Galois graph criterion | Unlabelled version false, valuation-labelled matching criterion exact | N1 counterexample |
| K3 rank jumps | Explicit Kummer surfaces with geometric Picard ranks \(18,20,22\) | N0/N1 |
| Filtration obstruction | Sharp bound \(2(N(r)-H(r))\ge e_r\) at Hodge breaks | N1 derivation |
| Artin–Mazur height | Identical relative positions can occur at heights \(2\) and \(\infty\) | N1 witness |
| Geometric \(W_2\)-lifting | Identical pure Tate filtration data can occur for liftable and nonliftable threefolds | N0/N1 |

There are important limits to the conclusions. Failure of a particular Shioda induction does not establish non-algebraicity. Exotic Tate classes need not be non-algebraic. A Frobenius eigenvector lifting obstruction is different from an obstruction to lifting a variety.

The proofs below establish the stated combinatorial, linear-algebraic and computational claims. For their geometric interpretation I explicitly use classical foundational results such as the Fermat character decomposition, crystalline comparison, Mazur's theorem, Honda–Tate, and the Tate theorem for divisors. Reproving those foundational theorems from scratch is outside the scope of the verifier.

---

# 2. Fermat hypersurfaces

## 2.1 Character notation and the exact Hodge test

Put

\[
n=2m,\qquad k=m+1,\qquad N=2k=2m+2.
\]

For \(a\in\{1,\dots,d-1\}\), define \([a]_d\) to be its least positive residue modulo \(d\), and write

\[
U_d=(\mathbb Z/d\mathbb Z)^\times.
\]

For a tuple \(A=(a_1,\dots,a_N)\), define its age

\[
w_t(A)=\frac1d\sum_{\nu=1}^{N}[ta_\nu]_d.
\]

The primitive Fermat character set is

\[
\mathfrak A_m^d
=
\left\{A:\sum_\nu a_\nu\equiv0\pmod d\right\}.
\]

With the pullback character convention, the associated complex character line has Hodge type

\[
\left(2m+1-w_1(A),\,w_1(A)-1\right).
\]

The Galois conjugates are indexed by \(tA\), for \(t\in U_d\). Hence the exact rational Hodge condition is

\[
\boxed{
A\in\mathfrak B_m^d
\iff
\sum_\nu[ta_\nu]_d=kd
\quad\text{for every }t\in U_d.
}
\]

This follows from the classical Fermat residue description of primitive cohomology, together with Galois descent. The balance condition forces every conjugate to have type \((m,m)\).

The calculation uses no period approximation.

### Integer reformulation

Define a centered signature

\[
v_d(a)=\bigl(2[ta]_d-d\bigr)_{t\in U_d/\{\pm1\}}.
\]

Then

\[
v_d(d-a)=-v_d(a)
\]

and

\[
\boxed{A\in\mathfrak B_m^d\iff\sum_{a\in A}v_d(a)=0.}
\]

This reformulation makes the enumeration practical.

---

## 2.2 What counts as Shioda induction?

There are several different notions of decomposability. Conflating them changes the census substantially.

I use the following two Shioda operations, with arbitrary coordinate permutations understood.

### P1 — disjoint balanced decomposition

A balanced tuple \(A\) admits P1 if

\[
A=B\sqcup C
\]

for two nonempty balanced even-length tuples.

### P2 — gluing

A balanced tuple \(A\) admits P2 if there is a partition

\[
A=S\sqcup T
\]

into odd-length blocks, each of length at least three, and a nonzero residue \(z\) such that

\[
S\sqcup\{-z\},\qquad
T\sqcup\{z\}
\]

are balanced.

The residue is forced:

\[
z\equiv\sum_{x\in S}x\pmod d.
\]

A tuple is **linear** if all its entries can be partitioned into opposite pairs.

A tuple is **recursively inductive** if it can be reduced to opposite pairs and balanced four-entry surface classes using P1 and P2.

The four-entry seeds are justified geometrically by the Lefschetz \((1,1)\) theorem.

### Why these operations have geometric meaning

For coordinate blocks of lengths \(l,r\), the Shioda–Katsura construction uses the rational map

\[
((x,u),(y,v))\longmapsto (vx,\eta uy),
\qquad \eta^d=-1,
\]

from the product of the corresponding smaller Fermat hypersurfaces to the original one.

Blowing up the base locus \(u=v=0\) resolves the map. The map is generically finite.

The blow-up cohomology decomposes into the cohomology of the product and a Tate-twisted contribution from the center. On the diagonal character components:

- nonzero closing characters give the product contribution P2;
- vanishing block sums give the exceptional contribution P1.

The generically finite pullback is injective over characteristic-zero coefficient fields, by the push-pull identity. Thus classes obtained from algebraic seeds by these operations are algebraic.

The converse does not follow.

---

# 3. Exact Fermat census

The census distinguishes seven categories.

| Symbol | Meaning |
|---|---|
| \(L\) | All entries pair with their opposites |
| \(S\) | Nonlinear four-entry surface seed |
| \(D\) | Admits P1 and belongs to the recursive closure |
| \(J\) | No P1, admits successful recursive P2 |
| \(D_*\) | Admits P1 but lies outside the recursive closure |
| \(J_*\) | No P1, admits P2 but lies outside the recursive closure |
| \(R\) | Neither P1 nor P2 |

The \(R\) category is the strongest local obstruction tested here.

## 3.1 All composite degrees through 60

### Unordered multisets

| \(m\) | \(L\) | \(S\) | \(D\) | \(J\) | \(D_*\) | \(J_*\) | \(R\) | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 7,362 | 1,934 | 0 | 0 | 0 | 0 | 0 | 9,296 |
| 2 | 60,440 | 0 | 41,914 | 17,776 | 0 | 0 | 858 | 120,988 |
| 3 | 407,981 | 0 | 1,065,022 | 110,274 | 17,842 | 5,698 | 1,870 | 1,608,687 |

### Ordered characters

These counts restore coordinate permutations and therefore count the character lines in primitive cohomology.

| \(m\) | Linear | Surface seeds | Recursive \(D+J\) | Outside recursive closure | Total |
|---:|---:|---:|---:|---:|---:|
| 1 | 158,939 | 45,456 | 0 | 0 | 204,395 |
| 2 | 34,260,729 | 0 | 37,436,340 | 617,760 | 72,314,829 |
| 3 | 10,807,676,699 | 0 | 35,693,078,624 | 898,262,400 | 47,399,017,723 |

The coordinate-permutation multiplicity of a sorted tuple is exactly

\[
\frac{N!}{\prod_{a=1}^{d-1}n_a!},
\]

where \(n_a\) is its multiplicity of residue \(a\).

These are character counts, rather than counts of Galois orbits or distinct algebraic cycles.

## 3.2 Degrees admitting local obstructions

The exact degree sets for the \(R\) category are

\[
\begin{aligned}
m=2:\quad&
25,32,33,35,36,39,40,42,44,45,48,50,52,54,55,56,60,\\
m=3:\quad&
33,35,40,44,45,48,49,50,52,54,56,60.
\end{aligned}
\]

The smallest examples are

\[
\boxed{d=25,\quad A=(1,6,11,16,20,21)}
\]

and

\[
\boxed{d=33,\quad A=(2,5,8,11,23,26,27,30).}
\]

### Selected individual censuses

Each row is in the order \((L,S,D,J,D_*,J_*,R)\).

| \(d\) | \(m=2\) | \(m=3\) |
|---:|---|---|
| 25 | \((364,0,0,0,0,0,4)\) | \((1365,0,0,0,48,0,0)\) |
| 32 | \((816,0,416,108,0,0,4)\) | \((3876,0,5446,124,48,8,0)\) |
| 33 | \((816,0,160,10,0,0,4)\) | \((3876,0,1560,10,64,20,20)\) |
| 35 | \((969,0,0,0,0,0,6)\) | \((4845,0,0,0,102,0,28)\) |
| 49 | \((2600,0,0,0,0,0,0)\) | \((17550,0,0,0,0,0,6)\) |
| 60 | \((4960,0,12480,7712,0,0,98)\) | \((40920,0,485390,75436,1182,100,8)\) |

The complete per-degree census, including ordered multiplicities, is emitted by the verification script.

---

## 3.3 Proof that the enumeration is exhaustive

For the requested range, each coordinate of a centered signature has absolute value at most \(58\). A difference between two sums of at most four signatures has absolute value at most \(464\).

Therefore the integer encoding

\[
V(a)=\sum_{j=0}^{\varphi(d)/2-1}
  \left(2[t_ja]_d-d\right)1024^j
\]

is collision-free for the comparisons used here.

Indeed, suppose

\[
\sum_j c_j1024^j=0,\qquad |c_j|\le464.
\]

Reduction modulo \(1024\) forces \(c_0=0\). Dividing by \(1024\) and iterating proves every \(c_j=0\).

Now split a sorted balanced tuple into two sorted halves,

\[
A=L\sqcup R.
\]

Define

\[
Z=\operatorname{sort}(d-R).
\]

Balance is equivalent to

\[
\sum_{x\in L}V(x)=\sum_{x\in Z}V(x).
\]

Sortedness is equivalent to

\[
\max L+\max Z\le d.
\]

Consequently, the algorithm needs only a dictionary of half-tuples indexed by their integer signature sums.

At least one of \(\max L,\max Z\) is at most \(d/2\). Hence retaining only the earlier half-tuples whose maximum is at most \(d/2\) loses no solutions.

Each admissible pair of distinct halves generates two reflected sorted tuples. Equal halves generate one. This proves exhaustiveness without duplication.

For the induction test, the only nontrivial splits for lengths at most eight are

\[
\begin{array}{c|c|c}
N&\text{P1}&\text{P2}\\\hline
4&2+2&-\\
6&2+4&3+3\\
8&2+6,\ 4+4&3+5.
\end{array}
\]

The verifier enumerates every such possibility, storing the six-entry failures to decide recursive generation in length eight.

An independent consistency identity is

\[
\#L_{d,k}=\binom{\lfloor d/2\rfloor+k-1}{k}.
\]

There are \(\lfloor d/2\rfloor\) opposite-pair types, and a linear multiset amounts to choosing \(k\) types with repetition. This identity is asserted for every computed row.

---

# 4. An all-degree structural obstruction for odd prime powers

The special values \(25\) and \(49\) admit a common explanation.

## Theorem 1 — odd prime-power local obstruction

Let \(d=\ell^s\), where \(\ell\ge5\) is an odd prime.

For the P1/P2 system above:

1. Every pair-free balanced multiset has length at least \(\ell+1\).
2. Every locally non-inductive balanced multiset has length exactly \(\ell+1\).
3. Its entries consist of the \(\ell\) children of a single residue-tree node, together with the opposite of that node.
4. There are exactly
   \[
   \boxed{\ell^{s-1}-1}
   \]
   such signed multisets.
5. The recursively inductive classes are precisely the linear classes.

In particular, the first local obstruction for degree \(\ell^2\) occurs in dimension

\[
2m=\ell-1.
\]

### Proof

Write

\[
f_a(t)=\frac{[ta]_d}{d}-\frac12,\qquad t\in U_d.
\]

Opposite residues correspond to opposite functions.

For a unit \(b\) modulo \(\ell^h\), the basic distribution identity is

\[
\sum_{\substack{c\bmod \ell^{h+1}\\c\equiv b\bmod\ell^h}}
\left(\frac{[tc]_{\ell^{h+1}}}{\ell^{h+1}}-\frac12\right)
=
\frac{[tb]_{\ell^h}}{\ell^h}-\frac12.
\]

It follows by observing that the \(\ell\) lifted residues have fractional parts

\[
\frac{u+j\ell^h}{\ell^{h+1}},
\qquad 0\le j<\ell,
\]

in some order.

Thus every nonzero residue corresponds to a node in a forest whose levels are the unit residues modulo

\[
\ell,\ell^2,\ldots,\ell^s,
\]

with opposite residues identified through a sign choice. Each internal node has \(\ell\) children. Its function is the sum of their functions.

The unit functions at the last level, one from each opposite pair, are linearly independent. Here is the standard Fourier argument for this fact.

The multiplicative Fourier transform diagonalizes the translates of the centered residue function. For an odd character \(\chi\), the corresponding coefficient is proportional to

\[
\sum_{u\in U_d}u\chi(u).
\]

Passing to the primitive conductor preserves its nonvanishing by the distribution identity. For a primitive odd character the coefficient is nonzero by the classical nonvanishing of its generalized Bernoulli number \(B_{1,\chi}\), equivalently the Dirichlet \(L(1,\bar\chi)\) nonvanishing formula. This is the only number-theoretic nonvanishing input in this proof.

Consequently a multiset is balanced precisely when the sum of signed multiplicities on every root-to-leaf path is zero.

Remove all opposite pairs. Choose an occupied node of greatest depth.

Its siblings must all have exactly the same signed multiplicity, because the root-to-leaf equations for these siblings have identical contributions from their ancestors and no occupied descendants.

Replace one occurrence of every sibling by their parent.

This preserves balance and reduces length by \(\ell-1\).

A nonempty pair-free balanced multiset cannot have length less than \(\ell+1\). The sibling group already contributes \(\ell\) entries, and at least one further entry must cancel its parent contribution.

At length exactly \(\ell+1\), the replacement leaves a balanced pair. The remaining entry must therefore be the opposite parent.

At any greater even length, the replacement gives a smaller balanced tuple of length at least four. The original tuple is obtained by gluing that tuple to the elementary sibling block closed by the opposite parent. This is P2.

There are \(\ell^{s-1}-1\) possible nonzero parent residues divisible by \(\ell\) in \(\mathbb Z/\ell^s\mathbb Z\), giving the asserted count.

Finally, when \(\ell\ge5\), a balanced four-entry tuple must be linear. Both induction operations preserve linearity when their inputs are linear. Hence the recursive closure consists exactly of the linear tuples. \(\square\)

### Explicit examples

For \(d=\ell^2\), a particularly simple obstruction is

\[
\boxed{
A_\ell=(1,1+\ell,1+2\ell,\ldots,1+(\ell-1)\ell,\ell^2-\ell).
}
\]

For \(\ell=5\),

\[
A_5=(1,6,11,16,21,20).
\]

For \(\ell=7\),

\[
A_7=(1,8,15,22,29,36,43,42).
\]

An elementary direct check of balance is available. Write \(t=u+\ell v\), with \(1\le u<\ell\). Multiplication permutes the first \(\ell\) entries into

\[
u,u+\ell,\ldots,u+(\ell-1)\ell.
\]

The last entry becomes \(\ell^2-\ell u\). Their sum is

\[
\ell u+\ell^2\frac{\ell-1}{2}+\ell^2-\ell u
=
\frac{\ell+1}{2}\ell^2.
\]

The computed counts \(4\) at \(d=25\) and \(6\) at \(d=49\) agree exactly.

---

# 5. Exact Frobenius slopes at every good prime

## Theorem 2 — complete slope formula

Let \(p\nmid d\), with

\[
f=\operatorname{ord}_d(p),\qquad q=p^f.
\]

Then, in the pullback character convention, the slope associated with \(A\in\mathfrak A_m^d\) is

\[
\boxed{
\lambda_p(A)
=
2m+1-\frac1f\sum_{j=0}^{f-1}w_{p^j}(A).
}
\]

Equivalently, with

\[
b(A)=2m+1-w_1(A),
\]

one has

\[
\lambda_p(A)=\frac1f\sum_{j=0}^{f-1}b(p^jA).
\]

Consequently,

\[
\boxed{
A\in\mathfrak B_m^d
\Longrightarrow
\lambda_p(A)=m
\quad\text{for every }p\nmid d.
}
\]

### Proof

Choose a character \(\chi\) of order \(d\) over \(\mathbb F_q^\times\), with values in the Teichmüller roots of unity. The Fermat return eigenvalue is

\[
J_q(A)=q^{-1}\prod_{\nu=1}^{2m+2}G(\chi^{a_\nu}),
\]

where

\[
G(\chi^a)
=
\sum_{x\in\mathbb F_q^\times}
\chi^a(x)\zeta_p^{\operatorname{Tr}(x)}.
\]

The factor \(q^{-1}\) comes from imposing the zero-sum equation by additive-character orthogonality.

Set

\[
r_\nu=(q-1)\frac{d-a_\nu}{d}.
\]

Stickelberger's Gauss-sum valuation formula gives

\[
v_p(G(\chi^{a_\nu}))
=
\frac{s_p(r_\nu)}{p-1},
\]

where \(s_p\) denotes the base-\(p\) digit sum.

The cyclic digit identity is

\[
\frac{s_p(r_\nu)}{p-1}
=
\sum_{j=0}^{f-1}
\left(1-\frac{[p^ja_\nu]_d}{d}\right).
\]

It follows by rotating the base-\(p\) digits of \(r_\nu\) under multiplication by \(p\) modulo \(p^f-1\), then summing all rotations.

Summing over \(\nu\) and subtracting \(v_p(q)=f\) yields

\[
v_p(J_q(A))
=
f(2m+1)-\sum_{j=0}^{f-1}w_{p^j}(A).
\]

Dividing by \(f\) gives the claim.

If \(A\) is balanced, every age in this expression equals \(m+1\). Therefore the slope is \(m\). \(\square\)

### The sharp consequence

There is **no inert-versus-split slope dichotomy inside the Hodge locus**.

For example,

\[
A=(1,6,11,16,20,21),\quad d=25
\]

has slope \(2\) at all twenty unit residue classes modulo \(25\).

At a split prime, the entire hypersurface may have many different slopes, including ordinary slopes, while this character remains of slope \(2\).

At a prime for which \(-1\in\langle p\rangle\subset U_d\), every character acquires middle slope, since

\[
w_t(A)+w_{-t}(A)=2m+2.
\]

This explains the classical supersingularity phenomenon without using it to distinguish algebraic cycle constructions.

### A stronger observation

For balanced \(A\),

\[
u_q(A)=\frac{J_q(A)}{q^m}
\]

is a root of unity.

Indeed, every conjugate has absolute value one by the complex Gauss-sum formula. Every prime above \(p\) has valuation zero by balance, and the only possible denominators came from powers of \(p\). Thus \(u_q(A)\) is an algebraic integer whose conjugates all have absolute value one. Kronecker's theorem applies.

Hence every Fermat Hodge character is a Tate character after a sufficiently large finite extension.

This still does not prove that its Hodge class is algebraic.

---

# 6. The exact normalized Frobenius signature modulo \(p^2\)

Slopes discard the unit part. Recovering that unit gives a substantially stronger invariant.

## 6.1 Odd primes

Write

\[
r_\nu=\sum_{j=0}^{f-1}r_{\nu,j}p^j,
\qquad 0\le r_{\nu,j}<p.
\]

For balanced \(A\), define

\[
c_p(A)=
(-1)^{f(m+1)}
\left(\prod_{\nu,j}r_{\nu,j}!\right)^{-1}
\pmod p.
\]

Then

\[
\boxed{
u_q(A)\equiv c_p(A)^p\pmod{p^2},
\qquad p>2.
}
\]

### Proof

The refined Stickelberger congruence for the inverse Teichmüller character gives the leading Gauss-sum coefficient

\[
G(\omega^{-r})
\equiv
-\frac{\pi^{s_p(r)}}{\prod_jr_j!}
\pmod{\pi^{s_p(r)+1}},
\]

where \(\pi=\zeta_p-1\) and

\[
\frac{\pi^{p-1}}p\equiv-1\pmod\pi.
\]

The product has an even number of Gauss factors. Balance gives total digit weight

\[
\sum_\nu s_p(r_\nu)=f(m+1)(p-1).
\]

Dividing by \(q^{m+1}\) therefore gives

\[
u_q(A)\equiv c_p(A)\pmod p.
\]

The Jacobi sum is invariant under the cyclotomic automorphism \(\zeta_d\mapsto\zeta_d^p\), since multiplying all the exponents by \(p\) amounts to the finite-field Frobenius substitution.

Thus its normalized root of unity lies in \(\mathbb Q_p\). For odd \(p\), all roots of unity in \(\mathbb Q_p\) have order dividing \(p-1\).

It is therefore the Teichmüller lift of its residue, and that lift modulo \(p^2\) is \(c_p(A)^p\). \(\square\)

### Exact split-prime witness

Take the non-inductive fourfold character

\[
A=(1,6,11,16,20,21),\qquad d=25.
\]

The exact calculation gives

| Prime | \(p\bmod25\) | Slope | \(J_p(A)/p^2\bmod p^2\) |
|---:|---:|---:|---:|
| 101 | 1 | 2 | 4,943 |
| 251 | 1 | 2 | 1 |

Every linear character in this odd degree has normalized return \(1\) at these split primes.

Indeed, an opposite pair satisfies

\[
G(\chi^a)G(\chi^{-a})=\chi^a(-1)p=p
\]

because \(\chi\) has odd order.

The script verifies the two non-inductive results independently by direct character convolution modulo \(p^4\).

This also proves that the normalized Frobenius unit cannot, in general, be recovered from \(p\bmod d\) alone.

---

# 7. A genuine mod-\(4\) obstruction

This is the most interesting finite-chain-ring calculation in the investigation.

## Theorem 3 — binary sign formula

Suppose \(d\) is odd, \(p=2\), and \(f=\operatorname{ord}_d(2)\). For balanced \(A\), define

\[
\epsilon_d(A)
=
\sum_{a\in A}
\sum_{j=0}^{f-1}
\mathbf 1_{\{d\le4[2^ja]_d<2d\}}
\pmod 2.
\]

Then

\[
\boxed{
\frac{J_{2^f}(A)}{2^{fm}}
=
(-1)^{\epsilon_d(A)}.
}
\]

In particular its Witt-vector reduction is

\[
\boxed{
u_{2^f}(A)\equiv1+2\epsilon_d(A)\pmod4.
}
\]

The condition depends only on the doubling action on residues.

### Proof

Put \(q=2^f\), and let \(\omega\) be the Teichmüller character of \(\mathbb F_q^\times\).

For \(0<r<q-1\), write

\[
g(r)=G(\omega^{-r}).
\]

Let \(w(r)\) be the number of ones in the \(f\)-bit expansion of \(r\), and let \(a(r)\) count cyclic adjacent pairs of ones.

We first establish

\[
\frac{g(r)}{2^{w(r)}}
\equiv
(-1)^{w(r)-1+a(r)}
\pmod4.
\tag{1}
\]

The elementary Gauss–Jacobi identity is

\[
g(a)g(b)=J(a,b)g(a+b)
\]

when \(a,b,a+b\) are nonzero modulo \(q-1\).

Construct \(r\) by adjoining its nonzero binary digits in increasing order. At each step \(b=2^j\) and \(0<a<b\).

Frobenius invariance gives

\[
g(b)=g(1).
\]

The Teichmüller addition formula in this case is

\[
[1-x]\equiv1+[x]+2[x]^{q/2}\pmod4.
\]

Indeed, its right side is the square of \(1+[x]^{q/2}\), which reduces to \(1-x\) and is the Teichmüller lift modulo \(4\).

Expansion and summation over \(\mathbb F_q^\times\) give

\[
J(a,b)\equiv
(q-1)
\left[
\binom{q-1-b}{a}
+
2(q-1-b)
\binom{q-2-b}{(a-q/2)\bmod(q-1)}
\right]
\pmod4.
\]

For the first binomial, since \(a<b\le q/2\),

\[
\binom{q-1-b}{a}
\equiv
(-1)^a\binom{a+b}{a}
\equiv
(-1)^{a+\mathbf1_{a\ge b/2}}
\pmod4.
\]

The final congruence follows from

\[
\binom{a+b}{a}=\prod_{i=1}^{a}\left(1+\frac bi\right),
\]

viewed \(2\)-adically. Only \(i=b/2\) can contribute a factor congruent to \(-1\) modulo four.

The parity of the second binomial follows by Lucas' theorem. It contributes an additional sign exactly when \(j<f-1\) and \(a\) is odd.

Since \(q-1\equiv-1\pmod4\), we obtain

\[
J(a,2^j)\equiv
(-1)^{1+\mathbf1_{a\ge2^{j-1}}
+\mathbf1_{j=f-1}(a\bmod2)}
\pmod4.
\]

The two indicator terms count adjacency with the previously adjoined binary digits, including cyclic wraparound.

Finally,

\[
g(1)/2\equiv1\pmod4.
\]

To see this, use the exact identity

\[
g(1)=-2\sum_{x\ne0}[x]^{-1}[\operatorname{Tr}(x)]
\]

and the congruence

\[
[\operatorname{Tr}(x)]
\equiv
\left(\sum_{j=0}^{f-1}[x]^{2^j}\right)^2
\pmod4.
\]

After multiplying by \([x]^{-1}\) and summing, only the squared term of exponent \(2^f\) survives. This gives \(g(1)/2\equiv-(q-1)\equiv1\pmod4\).

Applying the Gauss–Jacobi identity successively proves (1).

For our balanced tuple, let

\[
r_a=(q-1)(d-a)/d.
\]

The product of (1) over its even number of entries gives the parity of

\[
\sum_a\bigl(w(r_a)+a(r_a)\bigr).
\]

Modulo two, this equals the total number of cyclic binary transitions \(10\).

Each doubling of the fraction \(a/d\) rotates its periodic binary expansion. Complementing the digits preserves the total number of transitions. A transition \(01\) occurs precisely when the rotated fraction belongs to

\[
[1/4,1/2).
\]

This proves the stated parity formula.

The normalized return is a rational \(2\)-adic root of unity, hence belongs to \(\{1,-1\}\). Its congruence modulo \(4\) therefore determines it exactly. \(\square\)

---

## 7.1 The degree-35 obstruction

Take

\[
d=35,\qquad m=3,\qquad p=2,\qquad f=12.
\]

Consider the two locally non-inductive characters

\[
\begin{aligned}
A_-&=(1,3,8,10,26,28,31,33),\\
A_+&=(1,6,11,16,21,26,28,31).
\end{aligned}
\]

Both satisfy

\[
\sum_{a\in A_\pm}[ta]_{35}=140
\]

for all 24 units \(t\bmod35\).

Neither has a P1 or P2 decomposition.

For \(A_-\), the eight contributions to the binary sign count are

\[
(3,3,3,4,3,3,3,3),
\]

whose sum is \(25\).

For \(A_+\), they are

\[
(3,3,3,3,3,3,3,3),
\]

whose sum is \(24\).

Therefore

\[
\boxed{
J_{4096}(A_-)=-2^{36},\qquad
J_{4096}(A_+)=+2^{36}.
}
\]

Both have slope \(3\).

The linear characters have normalized return \(+1\).

### Independent integer certificate

Use the field

\[
\mathbb F_{4096}
=
\mathbb F_2[x]/(x^{12}+x^6+x^4+x+1).
\]

The script checks that powers of \(x\) exhaust its 4095 nonzero elements.

Writing \(\zeta\) for a primitive 35th root, the Gauss coefficient vector obtained from the binary trace is

\[
\begin{aligned}
C={}&(-27,-11,-11,5,-11,5,5,5,-11,-11,\\
&5,-11,5,5,5,21,-11,5,-11,5,5,5,\\
&-11,-11,5,21,5,5,5,-11,21,5,-11,5,5).
\end{aligned}
\]

Let

\[
G_a(X)=\sum_{j=0}^{34}C_jX^{aj}
\]

in \(\mathbb Z[X]/(X^{35}-1)\).

The verifier establishes the exact polynomial identities

\[
(1-X^5)(1-X^7)
\left(\prod_{a\in A_\pm}G_a(X)\mp4096^4\right)=0
\]

in that ring.

Evaluating at a primitive 35th root is legitimate because neither factor \(1-\zeta^5\) nor \(1-\zeta^7\) vanishes.

This independently proves the Gauss-product signs without using the binary sign formula.

### Complete degree-35 classification

| Category | Sorted multisets | Normalized return \(+1\) | Normalized return \(-1\) |
|---|---:|---:|---:|
| Linear | 4,845 | 4,845 | 0 |
| P1 outside recursive closure | 102 | 102 | 0 |
| Locally non-inductive | 28 | 4 | 24 |
| **Total** | **4,975** | **4,951** | **24** |

Thus this Witt-level invariant detects a genuine subset of non-inductive characters. It is not a complete test of non-inductivity.

---

## 7.2 Exact eigenvector lifting failure

Let \(M_-\) be the integral Frobenius orbit lattice of \(A_-\), and consider the divided return

\[
T=\frac{F^{12}}{2^{36}}.
\]

On this packet,

\[
T=-I.
\]

This equality holds integrally because the character decomposition is available over an unramified splitting extension and the scalar is a unit.

Modulo two,

\[
T=I.
\]

Every class in \(M_-/2M_-\) is fixed.

Suppose a nonzero such class \(x\) admits a fixed lift \(\widetilde x\) modulo four. Then

\[
-\widetilde x=\widetilde x\pmod4,
\]

so

\[
2\widetilde x=0\pmod4.
\]

This forces \(\widetilde x\equiv0\pmod2\), a contradiction.

Hence

\[
\boxed{
\ker(T-I\bmod4)\longrightarrow
\ker(T-I\bmod2)
\text{ has zero image on }M_-.
}
\]

For \(M_+\), the same map is surjective because \(T=I\).

In Witt coordinates,

\[
+1=(1,0),\qquad -1=(1,1)\in W_2(\mathbb F_2).
\]

The obstruction is exactly the second Witt coordinate.

**Scope of this result.** The Fermat hypersurface itself lifts smoothly over \(W_2\). Its underlying free crystalline classes lift as module elements. The obstruction concerns preserving the normalized Frobenius-fixed equation.

For \(m\ge2\), inspecting undivided \(F\) modulo \(p^2\) on a pure Hodge packet loses this information, since its Tate factor already contains \(p^2\).

### All odd composite degrees in the census

The number of negative normalized returns, counted as sorted multisets, is

| \(d\) | \(m=1\) | \(m=2\) | \(m=3\) |
|---:|---:|---:|---:|
| 15 | 8 | 56 | 240 |
| 21 | 12 | 124 | 736 |
| 35 | 0 | 0 | 24 |
| 45 | 8 | 200 | 2,744 |

All other odd composite degrees through 60 give zero negative returns for the three dimensions, using \(f=\operatorname{ord}_d(2)\).

---

# 8. Abelian varieties and the exact exotic Tate criterion

Let \(A/\mathbb F_q\) be an abelian variety of dimension \(g\). Write its \(H^1\) Frobenius eigenvalues, with multiplicities, as

\[
\alpha_1,\ldots,\alpha_{2g}.
\]

They form a multiset stable under

\[
\alpha\longmapsto q/\alpha.
\]

The classical exterior-algebra description gives

\[
H^r(A)=\bigwedge^rH^1(A).
\]

Over a splitting field, the Frobenius eigenbasis of \(H^{2k}\) is indexed by subsets \(I\subseteq\{1,\ldots,2g\}\) of cardinality \(2k\), with eigenvalue

\[
\alpha_I=\prod_{i\in I}\alpha_i.
\]

Repeated eigenvalues are treated as distinct basis slots.

## Theorem 4 — matching criterion

Construct a graph on the eigenvalue slots. Connect two distinct slots \(i,j\) whenever

\[
\alpha_i\alpha_j=q.
\]

Then a degree-\(2k\) Frobenius eigenmonomial is an arithmetic Tate class precisely when

\[
\alpha_I=q^k.
\]

It belongs to the divisor-generated Tate ring precisely when its induced graph has a perfect matching.

Consequently,

\[
\boxed{
\text{The arithmetic Tate ring is divisor-generated}
\iff
\text{every Tate subset has a perfect matching}.
}
\]

For geometric Tate classes, replace equality to \(q^k\) by equality up to a root of unity, both for the full subset and for the graph edges.

### Proof

The Frobenius-fixed subspace after Tate twisting has basis consisting of exactly those eigenmonomials with product \(q^k\).

A degree-two Tate eigenmonomial is precisely an edge.

A product of \(k\) degree-two eigenmonomials is nonzero exactly when their slots are disjoint. Such a product corresponds to a perfect matching of its \(2k\) slots.

Conversely, every perfect matching produces the associated eigenmonomial as a product.

Distinct exterior eigenmonomials are linearly independent, even when eigenvalues repeat. Thus sums of divisor products cannot generate an unmatched monomial.

Tate's theorem for divisors on abelian varieties identifies the degree-two Tate subspace with the divisor-class span. Descent from the splitting field preserves equality of these subspaces. \(\square\)

---

## 8.1 Minimal possible dimension

### Proposition

An abelian variety of dimension at most three has no exotic Tate classes in this sense.

### Proof

Dimension one is immediate.

In dimension two the only higher even degree is the top degree, generated by a power of a polarization.

In dimension three, consider a four-slot Tate subset \(I\). The product of all six eigenvalues is \(q^3\), hence the complementary two-slot subset has product \(q\).

Remove the complementary pair from a perfect pairing of the full multiset. If its two elements belonged to different pairs, their former partners pair with each other. The four remaining slots therefore possess a perfect matching.

The same argument works with roots of unity allowed.

Thus the first possible dimension is four, and the first possible codimension is two. \(\square\)

The following example attains both thresholds.

---

# 9. Two ordinary simple fourfolds with identical Galois graphs

Take

\[
q=5,\qquad i^2=-1,\qquad \pi=2+i.
\]

Define

\[
h_1(X)=
X^4+(1+i)X^3+X^2+5(1-i)X+25,
\]

and

\[
h_2(X)=
X^4+X^3-\pi X^2+\pi^2X+5\pi^2.
\]

Their rational Weil polynomials are

\[
\boxed{
P_1(X)=
X^8+2X^7+4X^6+12X^5+51X^4
+60X^3+100X^2+250X+625
}
\]

and

\[
\boxed{
P_2(X)=
X^8+2X^7-3X^6+2X^5+41X^4
+10X^3-75X^2+250X+625.
}
\]

Direct multiplication verifies

\[
P_j=h_j\overline{h_j}.
\]

## 9.1 Exact Weil certificates

Set \(X=\sqrt5e^{i\theta}\).

For the first polynomial,

\[
\frac{h_1(X)}{X^2}
=
10\cos(2\theta)+2\sqrt5(\cos\theta-\sin\theta)+1.
\]

At the four coordinate directions the signs alternate:

\[
+,-,+,-.
\]

These signs follow from the integer inequality \(20<81\).

There is therefore a root in each open quarter-circle. Since the polynomial has degree four, these are all its roots.

For the second polynomial,

\[
\frac{h_2(X)}{\pi X^2}
=
4\cos(2\theta)+2\sin(2\theta)
+\frac{2(2\cos\theta+\sin\theta)}{\sqrt5}-1.
\]

Again the four signs alternate. The requisite comparisons reduce to integer inequalities such as \(16<45\).

Thus all roots of both \(P_j\) have absolute value \(\sqrt5\).

This proof uses exact inequalities. No numerical approximations of roots are needed.

## 9.2 Galois groups

Use the reductions

\[
i\mapsto6\pmod{37},\qquad
i\mapsto4\pmod{17}.
\]

Both satisfy \(i^2=-1\).

The reduced quartics are given below in ascending coefficient order.

| Polynomial | Modulo 37 | Modulo 17 |
|---|---|---|
| \(h_1\) | \([25,12,1,7,1]\) | \([8,2,1,5,1]\) |
| \(h_2\) | \([24,27,29,1,1]\) | \([10,2,11,1,1]\) |

The verifier checks that both modulo-37 polynomials have neither linear nor quadratic factors. They are irreducible quartics.

Both modulo-17 polynomials have exactly one linear factor and no quadratic factor.

Consequently, their Galois groups over \(\mathbb Q(i)\) contain a 4-cycle and a 3-cycle. Irreducibility gives transitivity. These conditions force \(S_4\).

Complex conjugation acts by

\[
\alpha\mapsto5/\alpha
\]

and commutes with every Galois permutation. The two quartic factors are distinct and conjugate. Thus the rational Galois action in both examples is

\[
S_4\times C_2
\]

on four conjugate pairs.

Both rational polynomials are irreducible. Their middle coefficients are \(5\)-adic units, so they are ordinary. By the ordinary case of Honda–Tate, they occur as characteristic polynomials of simple abelian fourfolds over \(\mathbb F_5\).

---

## 9.3 The multiplicative relations differ

Let \(\alpha_1,\dots,\alpha_4\) be the roots of \(h_j\). The remaining roots are \(5/\alpha_i\).

For a subset of the eight slots, let

\[
e_i,\delta_i\in\{0,1\}
\]

record selection of \(\alpha_i\) and \(5/\alpha_i\), respectively. Put

\[
z_i=e_i-\delta_i.
\]

A normalized eigenvalue is a root of unity only if every finite valuation vanishes.

### First fourfold

At the prime \((2+i)\) over \(5\), the Newton polygon of \(h_1\) has slopes

\[
0,0,1,1.
\]

The \(S_4\)-action therefore gives

\[
2\sum_{i\in S}z_i=\sum_i z_i
\]

for every two-element subset \(S\subset\{1,2,3,4\}\).

Subtracting equations corresponding to subsets differing by one element forces

\[
z_1=z_2=z_3=z_4.
\]

Conversely, these constant vectors give exact Tate relations because

\[
\prod_{i=1}^4\alpha_i=25.
\]

The constant zero vector describes pairable classes.

The two remaining possibilities

\[
z=(1,1,1,1),\qquad z=(-1,-1,-1,-1)
\]

give two unmatched degree-four Tate eigenmonomials.

### Second fourfold

The valuations of the coefficients of \(h_2\), in ascending order, are

\[
3,2,1,0,0.
\]

The root valuations are therefore

\[
1,1,1,0.
\]

Now the Galois translates give

\[
2\sum_{i\in S}z_i=\sum_i z_i
\]

for every three-element subset \(S\).

Subtraction again forces the \(z_i\) to be constant. Substitution now gives

\[
6z=4z,
\]

so \(z=0\).

Every Tate monomial is therefore pairable.

### Exact ranks

| Fourfold | \(H^0\) | \(H^2\) | \(H^4\) | \(H^6\) | \(H^8\) |
|---|---:|---:|---:|---:|---:|
| \(P_1\) Tate | 1 | 4 | **8** | 4 | 1 |
| \(P_1\) divisor-generated | 1 | 4 | **6** | 4 | 1 |
| \(P_2\) Tate | 1 | 4 | **6** | 4 | 1 |
| \(P_2\) divisor-generated | 1 | 4 | **6** | 4 | 1 |

Thus \(P_1\) has two genuine exotic Tate dimensions.

The argument used the necessary condition for a normalized eigenvalue to be a root of unity, and all surviving possibilities give exact equality. The same ranks hold after finite extension.

---

## 9.4 Consequence for Lefschetz and Mumford–Tate groups

In both examples, the geometric endomorphism algebra is the degree-eight CM field generated by Frobenius. Indeed, the valuation computation also excludes root-of-unity ratios between distinct roots, so powers of Frobenius do not identify distinct conjugates.

The split polarization-preserving Lefschetz torus has rank four.

The connected normalized Frobenius tori have different ranks:

\[
\begin{array}{c|cc}
&\operatorname{rank}L&\operatorname{rank}T_F\\\hline
P_1&4&3\\
P_2&4&4.
\end{array}
\]

For the first example, the single independent normalized relation is the product of the four selected eigenvalues. For the second example there is no such relation.

For the corresponding ordinary canonical CM lifts, the same signed valuation patterns give Hodge-group ranks three and four, respectively. Including homotheties gives Mumford–Tate ranks four and five. This interpretation uses ordinary canonical lifting and the standard CM description of the Hodge cocharacter.

A finite-field variety by itself does not have a characteristic-zero Mumford–Tate group without specifying such a realization or lift.

### Verdict on the proposed orbit-graph criterion

The two examples have identical Galois permutation data and identical conjugate-pair graphs, at the same prime and in the same dimension.

Their exotic Tate ranks differ.

Therefore,

\[
\boxed{\text{The unlabelled Galois orbit graph is insufficient.}}
\]

### Exact corrected criterion

For geometric Tate classes, enrich every eigenvalue vertex by its normalized valuation vector

\[
v(\alpha)=
\left(v_{\mathfrak p}(\alpha)-\tfrac12v_{\mathfrak p}(q)\right)_{\mathfrak p\mid p}.
\]

A subset \(I\) is geometric Tate exactly when

\[
\sum_{i\in I}v(\alpha_i)=0.
\]

Indeed, the normalized product then has all finite valuations zero, and all complex absolute values one. Kronecker's theorem makes it a root of unity.

The geometric Tate ring is divisor-generated exactly when every even zero-sum subset of these valuation vectors admits a partition into opposite pairs.

For the arithmetic Tate ring, an additional root-of-unity equality test is necessary.

---

# 10. Ordinary, almost-ordinary and supersingular families

Over \(\mathbb F_5\), use the elliptic curves

\[
E_o:y^2=x^3+3x+2,
\qquad
E_s:y^2=x^3+1.
\]

Direct enumeration gives

\[
\#E_o(\mathbb F_5)=5,\qquad
\#E_s(\mathbb F_5)=6.
\]

Their Weil polynomials are

\[
O(X)=X^2-X+5,\qquad
S(X)=X^2+5.
\]

Thus for \(a+b=g\),

\[
P_{a,b}(X)=O(X)^aS(X)^b
\]

is realized by \(E_o^a\times E_s^b\).

The slopes are

\[
0^a,\quad(1/2)^{2b},\quad1^a.
\]

The cases \(b=0,1,g\) are ordinary, almost ordinary and supersingular, respectively.

## Exact relation counting

The ordinary eigenvalues must occur with equal multiplicities in a normalized root-of-unity product, by their unequal valuations.

The supersingular eigenvalues are

\[
i\sqrt5,\qquad -i\sqrt5.
\]

If their selected multiplicities are \(r,s\), arithmetic Tate requires

\[
r-s\equiv0\pmod4.
\]

Pairability requires \(r=s\).

Geometric Tate only requires their total multiplicity to be even.

The resulting rank vectors, indexed by \(H^0,H^2,\dots,H^{2g}\), are as follows.

| \(g\) | Type | Arithmetic Tate ranks | Divisor-generated ranks | Geometric Tate ranks |
|---:|---|---|---|---|
| 2 | Ordinary | \(1,4,1\) | \(1,4,1\) | \(1,4,1\) |
| 2 | Almost ordinary | \(1,2,1\) | \(1,2,1\) | \(1,2,1\) |
| 2 | Supersingular | \(1,4,1\) | \(1,4,1\) | \(1,6,1\) |
| 3 | Ordinary | \(1,9,9,1\) | \(1,9,9,1\) | \(1,9,9,1\) |
| 3 | Almost ordinary | \(1,5,5,1\) | \(1,5,5,1\) | \(1,5,5,1\) |
| 3 | Supersingular | \(1,9,9,1\) | \(1,9,9,1\) | \(1,15,15,1\) |
| 4 | Ordinary | \(1,16,36,16,1\) | \(1,16,36,16,1\) | \(1,16,36,16,1\) |
| 4 | Almost ordinary | \(1,10,18,10,1\) | \(1,10,18,10,1\) | \(1,10,18,10,1\) |
| 4 | Supersingular | \(1,16,38,16,1\) | \(1,16,36,16,1\) | \(1,28,70,28,1\) |

The supersingular fourfold has two arithmetic exotic dimensions which become divisor-generated after extension.

The ordinary simple \(P_1\) example is stronger because its exotic dimensions persist geometrically.

---

# 11. K3 surfaces and exact algebraic-cycle rank jumps

In odd characteristic, the Kummer surface of an abelian surface \(A\) satisfies, rationally,

\[
H^2(\operatorname{Km}(A))
\simeq
H^2(A)\oplus
\mathbb Q_\ell[A[2]](-1).
\]

The sixteen exceptional curve classes form the permutation representation on the two-torsion points.

For our elliptic curves:

- \(x^3+3x+2\) has no root in \(\mathbb F_5\);
- \(x^3+1\) has one root in \(\mathbb F_5\).

The two Frobenius cycle types on two-torsion are therefore

\[
E_o[2]:(1,3),\qquad E_s[2]:(1,1,2).
\]

A simultaneous product of cycles of lengths \(r,s\) has exactly \(\gcd(r,s)\) orbits.

Thus the numbers of exceptional divisor orbits are \(6,6,10\).

Using the abelian surface Tate ranks calculated above gives

| K3 surface | Base-field Picard rank | Geometric Picard rank |
|---|---:|---:|
| \(\operatorname{Km}(E_o^2)\) | 10 | 20 |
| \(\operatorname{Km}(E_o\times E_s)\) | 8 | 18 |
| \(\operatorname{Km}(E_s^2)\) | 14 | 22 |

These ranks are realized by algebraic divisor classes, using the blow-up description and Tate's theorem for divisors on abelian varieties.

They provide exact examples of Galois descent and Picard-rank jumps.

---

# 12. Relative Hodge–conjugate position

Let \(M\) be a free crystalline cohomology lattice over \(\mathbb Z_p\), equipped with Frobenius \(\Phi\).

Assume the hypotheses under which the Mazur–Ogus description identifies the elementary-divisor filtrations with the Hodge and conjugate filtrations. In particular, the relevant crystalline and Hodge cohomology must satisfy appropriate torsion-freeness and degeneration hypotheses.

These assumptions matter. The following formulas should not be applied indiscriminately to arbitrary torsion-bearing de Rham cohomology.

Write the decreasing Hodge filtration as \(F^i\) and the increasing conjugate filtration as \(C_j\).

For compatibility with the double-decreasing convention in the question, set

\[
G^j=C_{-j}.
\]

Define

\[
d_{ij}=\dim(F^i\cap G^j).
\]

Then the position invariant is

\[
\boxed{
m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}.
}
\]

It is the dimension of the double-graded component

\[
\frac{F^i\cap G^j}
{(F^{i+1}\cap G^j)+(F^i\cap G^{j+1})}.
\]

In particular, it is nonnegative.

For readability, below I label the columns using the increasing index \(C_j\). In this convention the same matrix is written \(M_{ij}=m_{i,-j}\).

---

## 12.1 Exact Fermat position formula

For any primitive Fermat character put

\[
b(A)=2m+1-w_1(A).
\]

Then

\[
\boxed{
M_{ij}
=
\#\{A\in\mathfrak A_m^d:
b(pA)=i,\ b(A)=j\}.
}
\]

For full middle cohomology, add the ambient hyperplane-power contribution at \((m,m)\).

### Proof

After an unramified splitting extension, the diagonal symmetry group has order prime to \(p\). Its character idempotents split primitive middle cohomology into rank-one summands.

The Hodge character calculation places the \(A\)-line in the graded Hodge index \(b(A)\).

Frobenius sends the \(A\)-line to the \(pA\)-line.

The Cartier description of conjugate cohomology places this image in conjugate index \(b(A)\). Its Hodge index is \(b(pA)\).

The simultaneous character splitting therefore counts the double-graded dimensions exactly. \(\square\)

For every balanced tuple,

\[
b(A)=b(pA)=m.
\]

Hence

\[
\boxed{
\operatorname{pos}(A)=(m,m)
\quad\text{for every }A\in\mathfrak B_m^d.
}
\]

This includes all the non-inductive characters.

### What survives over \(W_2\)?

For the standard Fermat lift, the diagonal character idempotents give a distinguished lift of each character summand. Lifting both filtrations as sums of these summands preserves the displayed position matrix.

A general pair of filtrations over \(W_2\) has additional information that the field-valued position matrix discards. Moreover, there is no universally specified conjugate subbundle over \(W_2\) without a choice of lifting construction.

For example, in \(R=\mathbb Z/25\mathbb Z\), let

\[
P=Re_1,\qquad Q=R(e_1+5e_2).
\]

Modulo \(5\), these are identical lines.

Over \(R\),

\[
P\cap Q=5Re_1,
\]

which is not a free rank-one summand. In fact its length is one, compared with length two for \(P\cap P\).

Thus residue-field position alone does not determine the chain-ring incidence type.

The verifier checks the exact intersection condition

\[
5x\equiv0\pmod{25}
\iff
x\in\{0,5,10,15,20\}.
\]

---

# 13. A sharp filtration-to-Newton inequality

## Theorem 5 — the position defect forces a Newton gap

Write a Smith decomposition

\[
\Phi=UDV,\qquad
D=\operatorname{diag}(p^{b_1},\ldots,p^{b_s}),
\]

where \(U,V\in\operatorname{GL}_s(\mathbb Z_p)\) and

\[
b_1\le\cdots\le b_s.
\]

Let

\[
H(r)=\sum_{i=1}^rb_i
\]

be the Hodge polygon, and let \(N(r)\) be the Newton polygon.

At a Hodge break

\[
r=\#\{i:b_i\le t\},
\]

define the position defect

\[
e_t=\dim_{\mathbb F_p}(F^{t+1}\cap C_t).
\]

Then

\[
\boxed{
2\bigl(N(r)-H(r)\bigr)\ge e_t.
}
\]

Furthermore,

\[
\boxed{
N(r)=H(r)\iff e_t=0.
}
\]

The coefficient \(1/2\) in the gap bound is optimal.

### Proof

Put

\[
K=VU.
\]

In Smith coordinates,

\[
F^{t+1}=V^{-1}\langle e_{r+1},\dots,e_s\rangle,
\]

and

\[
C_t=U\langle e_1,\dots,e_r\rangle
\]

after reduction modulo \(p\).

Therefore the leading \(r\times r\) block \(K_{00}\) satisfies

\[
\operatorname{rank}(K_{00}\bmod p)=r-e_t.
\tag{2}
\]

Now

\[
\Phi^2=UDKDV.
\]

Consider an arbitrary \(r\times r\) minor of \(DKD\), using row set \(I\) and column set \(J\).

Suppose \(a\) selected rows and \(b\) selected columns lie outside the first \(r\) positions.

The diagonal factors contribute valuation at least

\[
2H(r)+a+b,
\]

since every index beyond the Hodge break increases weight by at least one.

By (2), the corresponding minor of \(K\) has rank modulo \(p\) at most

\[
r-e_t+a+b.
\]

Its determinant therefore has valuation at least

\[
\max(0,e_t-a-b).
\]

The total valuation is bounded below by

\[
2H(r)+a+b+\max(0,e_t-a-b)
\ge2H(r)+e_t.
\]

Every \(r\)-minor of \(\Phi^2\) is therefore divisible by

\[
p^{2H(r)+e_t}.
\]

Equivalently, the integral matrix

\[
p^{-(2H(r)+e_t)}\bigwedge^r\Phi^2
\]

has integral entries, so its eigenvalues have nonnegative valuation.

The least valuation among the eigenvalues of \(\bigwedge^r\Phi^2\) is \(2N(r)\). This establishes the inequality.

If \(e_t=0\), the leading block \(K_{00}\) is invertible modulo \(p\).

Because \(r\) is a Hodge break, the unique minimum-weight exterior basis wedge is \(e_1\wedge\cdots\wedge e_r\). Thus

\[
p^{-H(r)}\bigwedge^r\Phi
\]

has rank-one reduction with nonzero trace, proportional to \(\det(K_{00})\).

Its characteristic polynomial has a nonzero root modulo \(p\), hence it has a unit eigenvalue over an algebraic extension. This gives

\[
N(r)=H(r).
\]

The converse follows directly from the inequality. \(\square\)

---

## 13.1 Explicit sharp matrix witness

Over \(\mathbb Z_3\), take

\[
\Phi=
\begin{pmatrix}
0&-3\\
1&0
\end{pmatrix}.
\]

Modulo three and nine, respectively,

\[
\Phi_3=
\begin{pmatrix}0&0\\1&0\end{pmatrix},
\qquad
\Phi_9=
\begin{pmatrix}0&6\\1&0\end{pmatrix}.
\]

The elementary divisors are \(1,3\), so the Hodge slopes are \(0,1\).

Furthermore,

\[
\Phi^2=-3I.
\]

The Newton slopes are therefore

\[
\frac12,\frac12.
\]

The Hodge and conjugate lines are

\[
F^1=C_0=\langle e_2\rangle.
\]

Hence \(e_0=1\), and

\[
N(1)-H(1)=\frac12=\frac{e_0}{2}.
\]

This proves sharpness.

The matrix is realized by the trace-zero supersingular elliptic curve

\[
y^2=x^3-x
\]

over \(\mathbb F_3\), in an appropriate crystalline basis.

The script also checks every invertible \(2\times2\) matrix over \(\mathbb F_3\) in the Smith form \(K\operatorname{diag}(1,3)\).

---

# 14. Artin–Mazur height and its limits

Suppose the relevant Artin–Mazur formal group is one-dimensional and its rational Dieudonné module is identified with the slope-\(<1\) part of crystalline cohomology.

For finite height \(h\),

\[
\lambda_{\min}=1-\frac1h.
\]

For infinite height, the slope-\(<1\) part vanishes.

When

\[
\dim H^n(X,\mathcal O_X)=1,
\]

the first Hodge break occurs at \(r=1\), with \(H(1)=0\).

Thus

\[
e_0=0\iff h=1,
\]

and for finite height,

\[
\boxed{
1-\frac1h\ge\frac{e_0}{2}.
}
\]

In particular, a nonzero first defect forces height at least two.

The relative position does not, in general, specify the higher height.

## 14.1 Identical positions, different heights

Over \(\mathbb F_3\), let

\[
E_1:y^2=x^3+x^2+1,\qquad
E_2:y^2=x^3-x,
\]

and

\[
C:y^2=x^5+1.
\]

Define abelian surfaces

\[
A=E_1\times E_2,\qquad B=\operatorname{Jac}(C).
\]

For a hyperelliptic curve \(y^2=f(x)\) in characteristic three, the Cartier–Manin matrix is, up to transpose convention,

\[
(c_{3i-j})_{i,j},
\]

where \(c_r\) is the coefficient of \(x^r\) in \(f(x)\).

Here the matrices are

\[
[1],\quad[0],\quad
\begin{pmatrix}
0&0\\1&0
\end{pmatrix}.
\]

Both abelian surfaces have Hasse–Witt rank one.

Their \(H^1\) relative positions therefore agree:

\[
M_{H^1}=
\begin{pmatrix}
1&1\\1&1
\end{pmatrix}.
\]

Their stable Hasse–Witt ranks differ.

For \(A\), the stable rank is one and the slopes are

\[
0,\frac12,\frac12,1.
\]

For \(B\), the Cartier matrix is nilpotent, so the stable rank is zero. In dimension two, slope duality and denominator multiplicity force all four slopes to be \(1/2\).

Pass to the Kummer K3 surfaces.

Taking exterior squares adds the bidegrees of distinct basis vectors. Adding the sixteen exceptional Tate classes gives the same relative position on both surfaces:

\[
\boxed{
M_{H^2}=
\begin{pmatrix}
0&1&0\\
1&18&1\\
0&1&0
\end{pmatrix}.
}
\]

Their Newton slopes are nevertheless

\[
\begin{aligned}
\operatorname{Km}(A):&
\quad (1/2)^2,\ 1^{18},\ (3/2)^2,\\
\operatorname{Km}(B):&
\quad 1^{22}.
\end{aligned}
\]

The K3 formal Brauer heights are respectively

\[
\boxed{h=2,\qquad h=\infty.}
\]

Both lift over \(W_2\) using lifts of the displayed smooth curve equations, their relative Jacobians and the Kummer construction.

This supplies a geometric counterexample to recovering Artin–Mazur height from the two-flag position.

---

# 15. Deligne–Illusie and the geometric lifting obstruction

The Deligne–Illusie implication, when \(\dim X<p\), is

\[
X\text{ lifts to }W_2
\Longrightarrow
E_1\text{-degeneration of Hodge–de Rham}.
\]

Let

\[
h_i=\dim H^{n-i}(X,\Omega_X^i),
\qquad
r_i=\sum_jM_{ij}.
\]

There is always the spectral-sequence inequality

\[
r_i\le h_i.
\]

Under the dimension hypothesis,

\[
X\text{ lifts to }W_2
\Longrightarrow r_i=h_i
\]

for all \(i\).

Consequently,

\[
\boxed{
h_i-r_i>0
\Longrightarrow
X\text{ has no smooth }W_2\text{-lift}.
}
\]

There is no converse supplied by the position data.

The following construction gives a stronger failure of detection.

## 15.1 Two threefolds with identical Tate data and opposite liftability

Take \(p=5\), let \(\Pi\subset\mathbb P^3_{\mathbb F_5}\) be a plane, and let

\[
v=p^2+p+1=31.
\]

There are 31 rational points and 31 rational lines in \(\Pi\).

Construct \(X\) by:

1. Blowing up all 31 rational points of \(\Pi\).
2. Blowing up the strict transforms of all 31 rational lines of \(\Pi\).

The strict transforms of these lines are disjoint because all their intersection points have already been blown up.

Construct \(Y\) using the same initial point blowups, followed by the blowup of one line inside each of the 31 distinct exceptional planes.

The second construction plainly lifts over \(\mathbb Z/25\), by lifting each point as a section and choosing a relative line inside its exceptional plane.

### Identical cohomology and position data

The projective-space blow-up formula shows that a point blowup in a threefold contributes one Tate class each in degrees two and four.

A blowup along a rational line contributes the same two Tate classes.

Thus both \(X\) and \(Y\) have

\[
b_0=b_6=1,\qquad
b_2=b_4=1+2v=63
\]

and no odd cohomology.

All their cohomology is Tate. Their Hodge and conjugate positions are identical, concentrated at

\[
(0,0),\ (1,1),\ (2,2),\ (3,3)
\]

in the corresponding degrees.

Their Newton polygons also agree with their Hodge polygons.

### Why \(X\) cannot lift

This is a finite-incidence version of the classical nonliftability construction using configurations of points and lines.

Assume that \(X\) has a smooth lift over

\[
R=\mathbb Z/25\mathbb Z.
\]

Denote by \(H\) the pullback hyperplane bundle, by \(D_P\) the exceptional divisor over a point and by \(E_L\) the exceptional divisor over a line.

The blow-up formulas give

\[
H^2(X,\mathcal O_X)=0.
\]

Hence these line bundles lift.

Their required sections also lift. For \(H\), this follows from the vanishing of \(H^1(H)\). For each exceptional divisor it follows from

\[
0\longrightarrow\mathcal O_X
\longrightarrow\mathcal O_X(D)
\longrightarrow N_{D/X}
\longrightarrow0.
\]

For \(D_P\), the normal bundle is the pullback of \(\mathcal O_{\mathbb P^2}(-1)\) to the blown-up exceptional plane. For \(E_L\), the normal bundle restricts to relative \(\mathcal O(-1)\) on the ruled surface. The requisite first-cohomology groups vanish.

The lifted sections give a morphism to \(\mathbb P^3_R\) and lifted exceptional divisors.

The restriction \(H|_{D_P}\) is trivial with one-dimensional section space. The restriction \(H|_{E_L}\) is the pullback of \(\mathcal O_{\mathbb P^1}(1)\), with two-dimensional section space. Vanishing of their first cohomology ensures base change. Consequently their images lie in lifted points and lifted lines.

When a point and line are incident in the special fiber, the corresponding divisors intersect transversely along a rational curve. The lifted intersection has a section over \(R\) by smooth lifting. Thus every original incidence is preserved.

Project from a point outside the original plane to \(\mathbb P^2_R\). This gives a lifted incidence configuration of the full finite projective plane.

We now derive a contradiction entirely in \(R\).

Normalize an affine projective frame using

\[
(0,0),\quad (1,1),
\]

and the horizontal and vertical points at infinity.

The vertical and horizontal incidence relations imply that the lifted affine points have coordinates

\[
(x_a,y_b),\qquad a,b\in\mathbb F_5.
\]

The diagonal line gives

\[
x_a=y_a,\qquad x_0=0,\qquad x_1=1.
\]

Its point at infinity is \((1:1:0)\).

The line of slope one through \((0,1)\) now forces

\[
x_{a+1}=x_a+1
\qquad(a\in\mathbb F_5).
\]

Iterating around the five-element cycle gives

\[
x_0=x_0+5,
\]

which is impossible in \(\mathbb Z/25\).

Therefore \(X\) does not lift. \(\square\)

The verifier checks the incidence configuration and exhausts the \(5^3\) possible choices

\[
x_2=2+5a,\quad x_3=3+5b,\quad x_4=4+5c.
\]

Every choice violates at least one required incidence equation.

### Consequence

Even the combination of all the following data is insufficient to decide geometric \(W_2\)-liftability:

- Hodge numbers,
- conjugate filtration dimensions,
- complete relative position matrices,
- Newton polygons,
- pure Tate cohomology.

The lifting obstruction lives in deformation and incidence data that these invariants forget.

---

# 16. Complete exact-arithmetic Python verifier

**Filename:** `verify_cloud3_hodge_motives.py`

The workspace is read-only, so the complete tested source is supplied inline as requested.

It requires Python 3.8 or newer, uses only the standard library, and contains no floating-point arithmetic. The timer uses integer nanoseconds. The measured runtime is machine-dependent.

The output census columns are

\[
(L,S,D,J,D_*,J_*,R).
\]

The script verifies the finite certificates and census. The general mathematical proofs above establish the universal statements.

```python
# verify_cloud3_hodge_motives.py

from itertools import combinations, combinations_with_replacement as cwr, product
from math import comb, factorial, gcd
from fractions import Fraction as Q
from time import perf_counter_ns


def units(d):
    return [t for t in range(1, d) if gcd(t, d) == 1]


def orbit(d, p):
    assert gcd(d, p) == 1
    t = 1
    while True:
        yield t
        t = t * p % d
        if t == 1:
            return


def slope(d, A, p):
    H = list(orbit(d, p))
    return len(A) - 1 - Q(
        sum(t * a % d for a in A for t in H),
        d * len(H),
    )


def signbits(d):
    # Exact binary transition parity.
    assert d % 2
    H = list(orbit(d, 2))
    return [
        sum(d <= 4 * (t * a % d) < 2 * d for t in H) % 2
        for a in range(d)
    ]


def unit2(d, A, p):
    # Divided return on a balanced packet.
    # The return length is ord_d(p).
    if p == 2:
        v = signbits(d)
        return (-1) ** (sum(v[x] for x in A) % 2) % 4

    f = len(list(orbit(d, p)))
    u = (-1) ** (f * (len(A) // 2))

    for x in A:
        r = (p**f - 1) * (d - x) // d
        while r:
            r, b = divmod(r, p)
            u = u * factorial(b) % p

    return pow(pow(u, -1, p), p, p * p)


def balanced(d, k, W):
    # Enumerate all sorted balanced tuples of length 2k.
    # Match equal centered signatures of reflected halves.
    bank = {}
    get = W.__getitem__

    for a in range(1, d):
        for P in cwr(range(1, a + 1), k - 1):
            v = sum(map(get, P), W[a])

            if 2 * a <= d:
                B = bank.setdefault(v, [])
                B.append(P + (a,))
            else:
                B = bank.get(v)
                if not B:
                    continue

            A = P + (a,)

            for Z in B:
                if Z[-1] + a > d:
                    break

                yield A + tuple(d - x for x in reversed(Z))

                if Z != A:
                    yield Z + tuple(d - x for x in reversed(A))


def erase(A, S):
    L = list(A)
    for x in S:
        L.remove(x)
    return tuple(L)


def census(d):
    U = units(d)

    # Signed base-1024 encoding.
    # All compared coefficient differences have magnitude < 1024.
    W = [
        sum(
            (2 * (t * x % d) - d) << (10 * j)
            for j, t in enumerate(U[:len(U) // 2])
        )
        for x in range(d)
    ]

    B4 = set(balanced(d, 2, W))

    # A balanced triple has a unique possible closing entry.
    # Store the opposite of that closing entry.
    close = {
        A[:i] + A[i + 1:]: d - A[i]
        for A in B4
        for i in range(4)
    }

    # Six-entry tuples outside the recursive closure.
    bad = set()

    def classify(A):
        n = len(A)

        # L
        if all(A[j] + A[~j] == d for j in range(n // 2)):
            return 0

        # S
        if n == 4:
            return 1

        split = False

        # P1 of type 2+(n-2).
        for i, x in enumerate(A):
            if 2 * x > d:
                break

            if d - x in A[i + 1:]:
                if n == 6 or erase(A, (x, d - x)) not in bad:
                    return 2
                split = True

        # P1 of type 4+4.
        # One block can always be chosen to contain A[0].
        if n == 8 and any(
            A[:1] + S in B4 for S in combinations(A[1:], 3)
        ):
            return 2

        # P2 of type 3+3 or 3+5.
        join = False

        for S in combinations(A, 3):
            z = close.get(S)

            if z:
                if (
                    n == 6
                    or tuple(sorted(erase(A, S) + (z,))) not in bad
                ):
                    return 2 if split else 3

                join = True

        if n == 6:
            bad.add(A)

        # D*, J*, R
        return 4 if split else (5 if join else 6)

    bits = signbits(d) if d % 2 else None

    for k in (2, 3, 4):
        counts = [0] * 7
        weights = [0] * 7
        minus = [0] * 7

        for A in (B4 if k == 2 else balanced(d, k, W)):
            j = classify(A)
            counts[j] += 1

            w = factorial(2 * k)

            for x in set(A):
                w //= factorial(A.count(x))

            weights[j] += w

            if bits and sum(map(bits.__getitem__, A)) % 2:
                minus[j] += 1

        # Independent closed formula for the linear multiset count.
        assert counts[0] == comb(d // 2 + k - 1, k)

        yield counts, weights, minus


def fermat():
    totals = [[0] * 7 for _ in range(6)]
    minus = {}

    ds = [
        d for d in range(4, 61)
        if any(d % a == 0 for a in range(2, d))
    ]

    print("d, m, sorted counts, ordered counts, negative returns")
    print("Column order: L S D J D* J* R")

    for d in ds:
        for i, (C, T, M) in enumerate(census(d)):
            print(d, i + 1, C, T, M if d % 2 else "-")

            for r, V in ((2 * i, C), (2 * i + 1, T)):
                for j, x in enumerate(V):
                    totals[r][j] += x

            if sum(M):
                minus[d, i + 1] = sum(M)

            if (d, i) == (35, 2):
                assert C == [4845, 0, 0, 0, 102, 0, 28]
                assert M == [0, 0, 0, 0, 0, 0, 24]

    assert len(ds) == 42

    assert totals == [
        [7362, 1934, 0, 0, 0, 0, 0],
        [158939, 45456, 0, 0, 0, 0, 0],
        [60440, 0, 41914, 17776, 0, 0, 858],
        [34260729, 0, 26363040, 11073300, 0, 0, 617760],
        [407981, 0, 1065022, 110274, 17842, 5698, 1870],
        [
            10807676699, 0, 32385550624, 3307528000,
            610982400, 214381440, 72898560,
        ],
    ]

    assert minus == {
        (15, 1): 8,
        (15, 2): 56,
        (15, 3): 240,
        (21, 1): 12,
        (21, 2): 124,
        (21, 3): 736,
        (35, 3): 24,
        (45, 1): 8,
        (45, 2): 200,
        (45, 3): 2744,
    }

    print("Sorted and ordered census totals", totals)
    print("Negative binary returns", minus)


def checks():
    A = (1, 3, 8, 10, 26, 28, 31, 33)
    B = (1, 6, 11, 16, 21, 26, 28, 31)
    C = (1, 6, 11, 16, 20, 21)

    # Direct checks, independent of packed signatures.
    for d, V in ((35, A), (35, B), (25, C)):
        k = len(V) // 2

        def bal(U):
            return all(
                2 * sum(t * x % d for x in U) == d * len(U)
                for t in units(d)
            )

        assert bal(V)

        # Every unit residue class, including nonprime representatives.
        assert all(slope(d, V, p) == k - 1 for p in units(d))

        # Every possible proper P1 and P2 side up to reflection.
        for n in range(2, k + 1):
            for S in combinations(V, n):
                z = (-sum(S)) % d

                if n % 2:
                    assert z == 0 or not bal(S + (z,))
                else:
                    assert not bal(S)

    assert [unit2(35, V, 2) for V in (A, B)] == [3, 1]

    assert [unit2(25, C, p) for p in (101, 251)] == [4943, 1]

    assert [
        unit2(6, (1, 3, 4, 4), p)
        for p in (7, 31)
    ] == [19, 960]

    # Independent direct Jacobi convolution for split primes.
    # Teichmuller lift modulo p^(m+2).
    for d, V, p in (
        (25, C, 101),
        (25, C, 251),
        (6, (1, 3, 4, 4), 7),
        (6, (1, 3, 4, 4), 31),
    ):
        m = len(V) // 2 - 1
        N = p ** (m + 2)
        R = [1] + [0] * (p - 1)

        for a in V:
            W = [
                pow(x, a * ((p - 1) // d) * p ** (m + 1), N)
                for x in range(p)
            ]

            R = [
                sum(
                    R[(j - x) % p] * W[x]
                    for x in range(1, p)
                ) % N
                for j in range(p)
            ]

        assert (-R[1]) % N == p**m * unit2(d, V, p)

    # Independent Gauss-product certificate.
    # F_4096 constructed using x^12+x^6+x^4+x+1.
    q = 4096
    P = [1]

    for _ in range(q - 2):
        a = P[-1] << 1
        P.append(a ^ 0x1053 if a >= q else a)

    assert len(set(P)) == q - 1
    assert P[-1] == 0x1053 >> 1

    T = [0] * 35

    for j in range(q - 1):
        t = 0

        for s in range(12):
            t ^= P[(j << s) % (q - 1)]

        assert t in (0, 1)
        T[j % 35] += 1 - 2 * t

    assert T == [
        -27, -11, -11, 5, -11, 5, 5, 5, -11, -11,
        5, -11, 5, 5, 5, 21, -11, 5, -11, 5,
        5, 5, -11, -11, 5, 21, 5, 5, 5, -11,
        21, 5, -11, 5, 5,
    ]

    for V, sign in ((A, -1), (B, 1)):
        G = [1] + [0] * 34

        for a in V:
            G = [
                sum(
                    c * G[(i - j * a) % 35]
                    for j, c in enumerate(T)
                )
                for i in range(35)
            ]

        G[0] -= sign * q**4

        # Multiply by (1-X^5)(1-X^7).
        # The imprimitive components disappear.
        assert all(
            G[i] - G[i - 5] - G[i - 7] + G[i - 12] == 0
            for i in range(35)
        )

    # Fixed vectors of -1 mod 4 all reduce to zero mod 2.
    assert [x for x in range(4) if (-x - x) % 4 == 0] == [0, 2]

    print("Fermat slope, induction and Witt certificates passed")


def weil():
    # Real and imaginary coefficient lists of the two quartics,
    # in ascending degree order.
    quartics = (
        ([25, 5, 1, 1, 1], [0, -5, 0, 1, 0]),
        ([15, 3, -2, 1, 1], [20, 4, -1, 0, 0]),
    )

    expected = (
        [625, 250, 100, 60, 51, 12, 4, 2, 1],
        [625, 250, -75, 10, 41, 2, -3, 2, 1],
    )

    for j, (A, B) in enumerate(quartics):
        P = [
            sum(
                A[r] * A[s] + B[r] * B[s]
                for r, s in product(range(5), repeat=2)
                if r + s == n
            )
            for n in range(9)
        ]

        assert P == expected[j]
        assert P[4] % 5 != 0

        print("Weil polynomial ascending", P)

        # Factorization certificates over Q(i).
        for ell, i in ((17, 4), (37, 6)):
            assert (i * i + 1) % ell == 0

            a, b, c, d, _ = [
                (x + i * y) % ell
                for x, y in zip(A, B)
            ]

            roots = [
                x for x in range(ell)
                if (
                    a + x * (b + x * (c + x * (d + x)))
                ) % ell == 0
            ]

            assert roots == (
                [[1], [8]][j] if ell == 17 else []
            )

            # Exclude every monic quadratic divisor.
            # (X^2+vX+u)(X^2+(d-v)X+w).
            for u, v in product(range(ell), repeat=2):
                w = c - u - v * (d - v)
                assert (
                    (a - u * w) % ell
                    or (b - u * (d - v) - v * w) % ell
                )

        # Enumerate all 256 eigenvalue-slot subsets.
        R = [0] * 5
        D = [0] * 5

        for e in product(range(2), repeat=8):
            if sum(e) % 2:
                continue

            z = [e[i] - e[i + 4] for i in range(4)]
            k = sum(e) // 2

            D[k] += int(not any(z))

            R[k] += int(all(
                2 * sum(S) == sum(z)
                for S in combinations(z, 2 + j)
            ))

        assert D == [1, 4, 6, 4, 1]
        assert R == [1, 4, 8 - 2 * j, 4, 1]

        print("Tate ranks", R, "divisor ranks", D)

    # Explicit elliptic curve point counts.
    for a, b in ((3, 2), (0, 1)):
        def f(x):
            return (x**3 + a * x + b) % 5

        points = 1 + sum(
            y * y % 5 == f(x)
            for x, y in product(range(5), repeat=2)
        )

        roots = sum(f(x) == 0 for x in range(5))

        assert (points, roots) == (
            (5, 0) if a == 3 else (6, 1)
        )

        print("Elliptic points and roots", points, roots)

    # Ordinary, almost-ordinary and supersingular families.
    for g in (2, 3, 4):
        for b in (0, 1, g):
            a = g - b
            R = [0] * (g + 1)
            D = R.copy()
            H = R.copy()

            for i, r, s in product(
                range(a + 1), range(b + 1), range(b + 1)
            ):
                if (r + s) % 2:
                    continue

                w = (
                    comb(a, i) ** 2
                    * comb(b, r)
                    * comb(b, s)
                )

                k = i + (r + s) // 2

                H[k] += w

                if (r - s) % 4 == 0:
                    R[k] += w

                if r == s:
                    D[k] += w

            print(
                "O,S,Tate,divisor,geometric",
                a, b, R, D, H
            )

            if g < 4:
                assert R == D

            if g == 4 and b == 4:
                assert R == [1, 16, 38, 16, 1]
                assert D == [1, 16, 36, 16, 1]
                assert H == [1, 28, 70, 28, 1]

    # Kummer rank calculation.
    ranks = []

    for L, M, t, h in (
        ([1, 3], [1, 3], 4, 4),
        ([1, 3], [1, 1, 2], 2, 2),
        ([1, 1, 2], [1, 1, 2], 4, 6),
    ):
        n = sum(gcd(x, y) for x in L for y in M)
        ranks.append((t + n, h + 16))

    assert ranks == [(10, 20), (8, 18), (14, 22)]

    print("Kummer arithmetic/geometric ranks", ranks)


def flags():
    # Exhaustive rank-two Smith-coordinate test at p=3.
    # Phi = [[a,3*b],[c,3*d]].
    for a, b, c, d in product(range(3), repeat=4):
        if (a * d - b * c) % 3 == 0:
            continue

        e = int(a % 3 == 0)
        v = Q(1, 2) if (a + 3 * d) % 3 == 0 else Q(0)

        assert 2 * v == e

    # Intersection of Re1 and R(e1+5e2) over Z/25.
    assert [
        a for a in range(25) if a * 5 % 25 == 0
    ] == [0, 5, 10, 15, 20]

    def cart(S, g):
        return [
            [
                int(3 * i - j in S)
                for j in range(1, g + 1)
            ]
            for i in range(1, g + 1)
        ]

    assert cart({3, 2, 0}, 1) == [[1]]
    assert cart({3, 1}, 1) == [[0]]
    assert cart({5, 0}, 2) == [[0, 0], [1, 0]]

    # Exterior square of the common H^1 position.
    pos = [[0] * 3 for _ in range(3)]
    pos[1][1] = 16

    for (i, j), (u, v) in combinations(
        product(range(2), repeat=2), 2
    ):
        pos[i + u][j + v] += 1

    assert pos == [
        [0, 1, 0],
        [1, 18, 1],
        [0, 1, 0],
    ]

    print("Common Kummer H^2 position", pos)

    # Finite projective plane over F_5.
    pts = [
        v for v in product(range(5), repeat=3)
        if next((x for x in v if x), 0) == 1
    ]

    assert len(pts) == 31

    lines = [
        {
            P for P in pts
            if sum(
                x * y for x, y in zip(P, L)
            ) % 5 == 0
        }
        for L in pts
    ]

    assert all(len(L) == 6 for L in lines)

    assert all(
        len(L & M) == 1
        for L, M in combinations(lines, 2)
    )

    # Exhaust the affine-coordinate lifts normalized by x0=0,x1=1.
    for a, b, c in product(range(5), repeat=3):
        x = [0, 1, 2 + 5 * a, 3 + 5 * b, 4 + 5 * c, 0]

        assert any(
            (s + 1 - t) % 25
            for s, t in zip(x, x[1:])
        )

    print("Filtration and finite-incidence certificates passed")


if __name__ == "__main__":
    start = perf_counter_ns()

    checks()
    weil()
    flags()
    fermat()

    print("Verified, elapsed nanoseconds", perf_counter_ns() - start)
```

---

# 17. Final mathematical assessment

The most useful structural distinction established by this investigation is the separation of four increasingly refined invariants.

| Invariant | Information detected | Information lost |
|---|---|---|
| Fermat balance | Rational Hodge character condition | Specific algebraic cycle construction |
| Newton slope | Valuation of Frobenius eigenvalues | Root-of-unity unit |
| Normalized Frobenius modulo \(p^2\) | Additional integral Frobenius information | General algebraic realizability |
| Hodge–conjugate position | Quantitative Newton-gap constraints | Full height and geometric deformation obstruction |

The degree-35 calculation is particularly compelling:

\[
\boxed{
\begin{array}{c|cc}
 & A_- & A_+\\\hline
\text{Hodge type}&(3,3)&(3,3)\\
\text{Shioda local obstruction}&\text{yes}&\text{yes}\\
\text{Slope at }2&3&3\\
\text{Relative position}&(3,3)&(3,3)\\
\text{Normalized return mod }2&1&1\\
\text{Normalized return mod }4&3&1\\
\text{Nonzero fixed lift mod }4&\text{impossible}&\text{possible}
\end{array}
}
\]

This is a concrete, exactly certified instance where second-Witt-level information survives after the Hodge type, Newton slope, mod-\(2\) normalized Frobenius, and relative filtration position have all failed to distinguish the two classes.

It provides a computable arithmetic obstruction. It does not resolve the Hodge conjecture, the general Tate conjecture, or Grothendieck's Standard Conjectures, and I would not claim such a breakthrough from these calculations.