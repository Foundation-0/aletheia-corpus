# Exact equilibrium, finite reconstruction, and observer inversion

**Executive verdict.** Both proposed principles admit rigorous finite-dimensional formulations. The symmetry-obstruction conjecture is true for arbitrary finite permutations. The detailed-balance conjecture is false. An exact reconstruction-error identity exists, but the spectral gap, observation window, and alphabet size alone cannot determine the error.

I executed the verification program in the Cloud container with Python 3.12.14. All mathematical computations used integers and `fractions.Fraction`. All assertions passed in under two seconds.

The workspace is read-only, so the complete standalone program is supplied in Section 8 as `verify_cloud4_equilibrium_observer.py`.

---

## 1. Executive verdict table

Since the challenge does not specify an existing N0/N1/N2 convention, I use the following accounting.

- **N0** — established mathematical results or direct consequences of standard identities.
- **N1** — additional exact derivations, constructions, or combinations proved here, without claiming research priority.
- **N2** — proposed assertions that fail as stated or require additional hypotheses.

| Result | Verdict | Class | Exact witness or threshold |
|---|---|---|---|
| Zero collision defect iff deterministic factor | Proved | N0 | \(\Delta_{\rm coll}=0\) |
| Stationarity of arbitrary partitions | Proved | N0 | \(\mu P=\mu\) |
| Equal fibers imply double stochasticity | Proved | N0 | Uniform \(\mu\) |
| Universal detailed balance | **False** | N2 | Four-state torus |
| Positive apparent randomness implies positive entropy rate | **False** | N2 | Finite reversible shift |
| Exact finite prediction depth | Proved | N1 | \(h\le N-m+1\) |
| Sharp injective reconstruction bounds | Proved | N1 | \(\lceil\log_m N\rceil\le k^*\le N-m+1\) |
| Both bounds attainable for every admissible \(N,m\) | Proved | N1 | Balanced-word construction and marked cycle |
| Centralizer symmetry obstruction | Proved | N1 | Exact equivalence |
| Cayley–Hamilton observability cutoff | Proved | N0 | \(k\le d\) |
| Rational gauge decomposition | Proved | N0 | \(\mathbb Q^d=\operatorname{row}(\mathcal O_d)\oplus\ker\mathcal O_d\) |
| Ordinary inverse formula at deficient rank | **False** | N2 | Rank-one observation |
| Rational minimum-norm deconvolution | Proved | N0 | Reduced Gram inverse |
| Exact white-noise amplification law | Proved | N0 | \(\operatorname{Tr}(G_k^{-1})\) |
| Exact two-mode spectral-gap law | Proved | N1 | Amplification \(=(3+b^2)/(1-b)^2\) at \(k=2\) |
| Universal error determined by \(m,k,\text{gap}\) | **False** | N2 | Three isospectral channels |
| Exact finite-codebook reconstruction-error identity | Proved | N1 | Gauge error plus projected within-bin covariance |

These classifications concern mathematical status. They make no claim of previously unpublished results.

---

# Part I. Reversible dynamics and apparent entropy

## 2. Exact coarse-graining theorem

Let \(X\) be a finite set of cardinality \(N\), and let \(T:X\to X\) be bijective.

Let \(\pi:X\to Y\) be surjective, with \(|Y|=m<N\). Write

\[
F_i=\pi^{-1}(i),\qquad n_i=|F_i|,
\]

and define the integer transition counts

\[
C_{ij}=|F_i\cap T^{-1}F_j|.
\]

The exact coarse transition matrix is

\[
P_{ij}=\frac{C_{ij}}{n_i}.
\]

The invariant microstate distribution is uniform. Its projected distribution is

\[
\mu_i=\frac{n_i}{N}.
\]

### Theorem 1. Exact collision defect

Define

\[
\Delta_{\rm coll}(\pi)
=
1-\frac1N\sum_{i,j}n_iP_{ij}^2.
\]

Then

\[
\boxed{
\Delta_{\rm coll}(\pi)
=
\frac{2}{N}
\sum_i\frac1{n_i}
\sum_{j<\ell}C_{ij}C_{i\ell}
}
\]

and the following statements are equivalent.

1. \(\Delta_{\rm coll}(\pi)=0\).
2. Every row of \(P\) is a point mass.
3. There exists a map \(f:Y\to Y\) satisfying
   \[
   \pi T=f\pi.
   \]
4. The partition into fibers is permuted by \(T\).

Moreover, \(f\) is necessarily a permutation.

### Proof

Each row satisfies

\[
\sum_j C_{ij}=n_i.
\]

Consequently,

\[
n_i^2-\sum_jC_{ij}^2
=
2\sum_{j<\ell}C_{ij}C_{i\ell}.
\]

Substitution yields the displayed identity.

Every term is nonnegative. The defect vanishes precisely when each row has exactly one nonzero count. This gives a uniquely defined map \(f\) satisfying

\[
T(F_i)\subseteq F_{f(i)}.
\]

Because \(T\) and \(\pi\) are surjective, \(f\) is surjective. A surjective self-map of a finite set is bijective.

It follows that

\[
T(F_i)=F_{f(i)}.
\]

Conversely, a partition permuted by \(T\) has exactly one successor fiber per fiber, so every row of \(P\) is deterministic. ∎

### Operational interpretation

Sample a coarse state \(i\) with probability \(\mu_i\). Independently sample two microstates uniformly from \(F_i\).

Then

\[
\boxed{
\Delta_{\rm coll}
=
\Pr[\pi(Tx)\ne\pi(Tx')]
}
\]

under that sampling procedure.

This is an exact rational prediction ambiguity.

It also satisfies

\[
0\le\Delta_{\rm coll}\le 1-\frac1m,
\]

because every probability row satisfies

\[
\sum_jP_{ij}^2\ge\frac1m.
\]

The upper bound is attained precisely when every row is uniform.

---

## 3. Equilibrium symmetry and the detailed-balance counterexample

### Theorem 2. Exact stationarity

For every partition,

\[
\boxed{\mu P=\mu.}
\]

If all fibers have equal cardinality, then \(P\) is doubly stochastic.

### Proof

Bijectivity gives both counting identities

\[
\sum_jC_{ij}=n_i,
\qquad
\sum_iC_{ij}=n_j.
\]

Therefore

\[
(\mu P)_j
=
\sum_i\frac{n_i}{N}\frac{C_{ij}}{n_i}
=
\frac1N\sum_iC_{ij}
=
\frac{n_j}{N}
=
\mu_j.
\]

When every \(n_i=n\),

\[
\sum_iP_{ij}
=
\frac1n\sum_iC_{ij}=1.
\]

The row sums already equal one. ∎

### Detailed balance requires a stronger condition

Detailed balance means

\[
\mu_iP_{ij}=\mu_jP_{ji}.
\]

By substitution,

\[
\boxed{
\text{Detailed balance}
\iff C_{ij}=C_{ji}\quad\forall i,j.
}
\]

Bijectivity imposes equal incoming and outgoing totals. It does not impose pairwise symmetry.

For the inverse microscopic dynamics,

\[
C^{T^{-1}}_{ij}=C^T_{ji},
\]

where the superscripts label the dynamics. Equivalently,

\[
P^{T^{-1}}_{ij}
=
\frac{\mu_jP^T_{ji}}{\mu_i}.
\]

Thus inversion of microscopic time gives the stationary time-reversed coarse kernel.

### Minimal counterexample on an \(\mathrm{SL}_2\) torus

Take

\[
X=(\mathbb Z/2\mathbb Z)^2,
\qquad
T=
\begin{pmatrix}
0&1\\
1&1
\end{pmatrix}.
\]

Its determinant is \(1\) modulo \(2\).

The orbit structure is

\[
00\longmapsto00,
\qquad
01\longmapsto11\longmapsto10\longmapsto01.
\]

Choose

\[
F_0=\{00,11\},\qquad
F_1=\{10\},\qquad
F_2=\{01\}.
\]

Then

\[
C=
\begin{pmatrix}
1&1&0\\
0&0&1\\
1&0&0
\end{pmatrix},
\]

\[
P=
\begin{pmatrix}
1/2&1/2&0\\
0&0&1\\
1&0&0
\end{pmatrix},
\qquad
\mu=(1/2,1/4,1/4).
\]

Directly,

\[
\mu P=\mu,
\qquad
\Delta_{\rm coll}=\frac14.
\]

Yet

\[
\mu_0P_{01}=\frac14,
\qquad
\mu_1P_{10}=0.
\]

Detailed balance fails.

This is minimal among proper coarse-grainings since stationary two-state kernels always satisfy detailed balance. A counterexample requires \(m\ge3\), hence \(N\ge4\).

### Equal-fiber counterexample

Take six microstates, with

\[
T=(0\ 1\ 2)(3)(4)(5)
\]

and fibers

\[
F_i=\{i,i+3\},\qquad i=0,1,2.
\]

Then

\[
P=\frac12
\begin{pmatrix}
1&1&0\\
0&1&1\\
1&0&1
\end{pmatrix}.
\]

This kernel is doubly stochastic and has

\[
\Delta_{\rm coll}=\frac12,
\]

while detailed balance fails.

### Physical conclusion

A stationary coarse distribution and positive one-step prediction ambiguity coexist exactly.

There is an important limitation to the physical interpretation. A finite permutation preserves the microscopic ensemble entropy, and every deterministic observation of it has zero asymptotic entropy rate.

Indeed, regardless of history length, there are at most \(N\) distinct observation histories. The total information in an arbitrarily long history therefore remains bounded.

Consequently, \(\Delta_{\rm coll}>0\) measures finite-resolution prediction uncertainty. It does not establish positive thermodynamic entropy production or positive asymptotic information production.

---

# Part II. Exact finite delay reconstruction

## 4. Branching, prediction depth, and injectivity

Define the delay map

\[
\Phi_k(x)=
\bigl(\pi(x),\pi(Tx),\ldots,\pi(T^{k-1}x)\bigr).
\]

Write

\[
\mathcal H_k=\Phi_k(X),
\qquad
D_k=|\mathcal H_k|.
\]

For an observed word \(w\in\mathcal H_k\), let

\[
n_w=|\Phi_k^{-1}(w)|
\]

and

\[
n_{wa}=|\Phi_{k+1}^{-1}(wa)|.
\]

Define the algebraic branching excess

\[
\boxed{
B_k=
\sum_{w\in\mathcal H_k}
\left(
|\{a:n_{wa}>0\}|-1
\right)
=D_{k+1}-D_k.
}
\]

The associated collision defect is

\[
\boxed{
\Delta_k=
1-\frac1N\sum_{w,a}\frac{n_{wa}^2}{n_w}.
}
\]

At \(k=1\), this recovers the original defect.

The argument of Theorem 1 gives

\[
\Delta_k=0
\iff B_k=0
\iff D_{k+1}=D_k.
\]

### Theorem 3. Finite stabilization

Define the prediction depth

\[
h=\min\{k\ge1:B_k=0\}.
\]

Then

\[
\boxed{h\le N-m+1.}
\]

Once \(B_h=0\),

\[
D_{h+t}=D_h,\qquad
B_{h+t}=0,\qquad
\Delta_{h+t}=0
\]

for every integer \(t\ge0\).

### Proof

If \(B_h=0\), every realized length-\(h\) word has a unique successor symbol.

Therefore two states with equal length-\(h\) histories also agree at time \(h\). Their shifted length-\(h\) histories agree as well.

Repeated application shows agreement at every future time.

Thus no subsequent refinement occurs.

Before stabilization, each increase of \(D_k\) is at least one. Since

\[
D_1=m,\qquad D_k\le N,
\]

there can be at most \(N-m\) strict increases. ∎

A further exact identity is

\[
\boxed{
\sum_{k=1}^{h-1}B_k=D_h-m.
}
\]

Let \(D_\infty=D_h\). Then

\[
N-D_\infty
=
N-m-\sum_{k=1}^{h-1}B_k.
\]

This counts the residual loss of distinguishable state classes.

### Exact prediction uncertainty decreases with history

Under the stationary uniform microscopic distribution,

\[
\boxed{\Delta_{k+1}\le\Delta_k.}
\]

To see this, represent the next-symbol distribution conditional on a suffix of length \(k\) as the weighted mixture of its distributions conditional on length-\((k+1)\) histories.

For probability vectors \(p_j\) and weights \(\alpha_j\) summing to one,

\[
\sum_j\alpha_j\|p_j\|^2
-
\left\|\sum_j\alpha_jp_j\right\|^2
=
\frac12\sum_{i,j}\alpha_i\alpha_j
\|p_i-p_j\|^2
\ge0.
\]

Stationarity identifies the suffix prediction problem with the original length-\(k\) problem. Subtracting the resulting collision probabilities from one proves the inequality.

Every quantity in this proof is rational.

---

## 5. Sharp finite reconstruction thresholds

Define

\[
k^*=\min\{k:\Phi_k\text{ is injective}\},
\]

with \(k^*=\infty\) when no such \(k\) exists.

### Theorem 4. Sharp reconstruction bounds

For \(2\le m<N\), whenever \(k^*<\infty\),

\[
\boxed{
\min\{k:m^k\ge N\}
\le k^*
\le N-m+1.
}
\]

Both bounds are attainable for every admissible pair \(N,m\).

The lower threshold is conventionally written \(\lceil\log_mN\rceil\). No logarithms are needed to compute it.

### Proof of the bounds

There are at most \(m^k\) length-\(k\) observation words. Injectivity requires

\[
N\le m^k.
\]

For the upper bound, if reconstruction is possible, stabilization cannot occur before \(D_k=N\). Apply Theorem 3. ∎

### Sharp upper-bound construction

Let \(T\) be a single cycle of length \(N\).

Put

\[
a=N-m+1.
\]

Color successive points along the cycle by the cyclic word

\[
0^a\,1\,2\,\cdots\,(m-1).
\]

For \(1\le k\le a\), all starts whose entire length-\(k\) window lies in the zero run give the same word.

There are precisely \(a-k+1\) such starts.

Every remaining window contains a nonzero symbol. Each nonzero symbol occurs exactly once in the cycle, so its position in the window identifies the start.

Hence

\[
D_k=N-(a-k+1)+1=m+k-1.
\]

In particular,

\[
D_{a-1}=N-1,\qquad D_a=N.
\]

Therefore

\[
\boxed{k^*=N-m+1.}
\]

The branching excess is exactly one at every refinement before reconstruction.

### Sharp lower-bound construction for arbitrary \(N,m\)

The following balanced-word construction gives

\[
\boxed{D_j=\min(N,m^j)}
\]

through the first reconstructing depth.

Let

\[
K=\min\{j:m^j\ge N\}.
\]

Construct nonnegative integer multiplicities \(c_j(w)\) on words of length \(j\) satisfying three properties.

1. Their total is \(N\).
2. Any two multiplicities differ by at most one.
3. Prefix and suffix marginals both equal \(c_{j-1}\).

For \(j=1\), distribute \(N\) as evenly as possible over \(m\) letters.

Suppose \(c_j\) has been constructed. For each middle word \(u\) of length \(j-1\), construct an \(m\times m\) integer matrix with entries

\[
c_{j+1}(aub),
\]

row sums \(c_j(au)\), and column sums \(c_j(ub)\).

The totals match by marginal consistency.

Set

\[
q=\left\lfloor\frac{N}{m^{j+1}}\right\rfloor.
\]

Begin each entry at \(q\). The remaining row and column degrees lie in \(\{0,\dots,m\}\), and each list is balanced.

A binary matrix with these degrees exists by the following explicit procedure.

- Sort columns in descending order of desired remaining degree.
- Visit rows in order.
- For a row requiring \(r\) ones, place them in the next \(r\) cyclically consecutive columns.
- Continue from the next column.

No row repeats a column because \(r\le m\). The resulting column totals are balanced, with larger totals assigned first. They therefore equal the prescribed column degrees.

This constructs the required multiplicities.

At length \(K\), every multiplicity is zero or one. Regard each occupied length-\(K\) word as a state.

For each length-\((K-1)\) word, match states ending in that word bijectively to states beginning in it. The equal marginals make this possible.

The combined matching defines a permutation \(T\). Let \(\pi\) read the first letter.

The overlap condition ensures that the first \(K\) observations of each state reproduce its defining word. Distinct states therefore have distinct length-\(K\) histories.

The balanced multiplicities give

\[
D_j=\min(N,m^j)
\]

at every earlier depth. Thus \(k^*=K\). ∎

### The special case \(m=1\)

For \(N>1\),

\[
h=1,\qquad k^*=\infty.
\]

Prediction is already perfect, while no individual microstate can be identified.

---

## 6. Exact symmetry-obstruction theorem

Let

\[
\operatorname{Cent}(T)=
\{\sigma\in S_X:\sigma T=T\sigma\}.
\]

Define the observation-preserving subgroup

\[
G_\pi=
\{\sigma\in\operatorname{Cent}(T):\pi\sigma=\pi\}.
\]

### Theorem 5. Complete obstruction criterion

For a finite permutation system,

\[
\boxed{
k^*=\infty
\iff
G_\pi\ne\{\mathrm{id}\}.
}
\]

Equivalently,

\[
\boxed{
\Phi_{N-m+1}\text{ injective}
\iff
G_\pi=\{\mathrm{id}\}.
}
\]

### Proof

**Forward implication from symmetry to failure of reconstruction.**

Suppose \(\sigma\ne\mathrm{id}\) belongs to \(G_\pi\).

Choose \(x\) such that \(\sigma x\ne x\).

For every \(t\ge0\),

\[
\pi(T^t\sigma x)
=
\pi(\sigma T^tx)
=
\pi(T^tx).
\]

The two distinct states have identical histories of every finite length.

**Converse implication from failure of reconstruction to symmetry.**

Suppose reconstruction fails.

By finite stabilization, there exist distinct \(x,y\) satisfying

\[
\pi(T^tx)=\pi(T^ty)
\quad\forall t\ge0.
\]

There are two cases.

**Case I. The points lie on the same cycle.**

Write \(y=T^ax\), where the shift is nontrivial on that cycle.

Define \(\sigma=T^a\) on the cycle and let \(\sigma\) be the identity elsewhere.

It commutes with \(T\) and preserves every observed symbol by assumption.

**Case II. The points lie on different cycles.**

Let their cycle lengths be \(p,q\). Their common infinite observation sequence is periodic. Let its least positive period be \(r\).

Then

\[
r\mid p,\qquad r\mid q.
\]

If \(p>r\), the shift \(T^r\) on the first cycle is a nonidentity observation-preserving symmetry.

The same argument applies when \(q>r\).

The only remaining possibility is \(p=q=r\). In this case exchange the two cycles by

\[
T^ix\longleftrightarrow T^iy,
\qquad 0\le i<r,
\]

and fix all remaining states.

This exchanges equal observation symbols and commutes with \(T\).

In every case, a nonidentity member of \(G_\pi\) exists. ∎

**Scope.** This theorem uses the full permutation centralizer. If one restricts \(\sigma\) to linear or symplectic transformations, the converse requires separate justification.

### Exact algebraic torus witnesses

Consider

\[
T_b=
\begin{pmatrix}
1&b\\
0&1
\end{pmatrix}
\in\mathrm{SL}_2(\mathbb Z/q\mathbb Z),
\qquad
\pi(x,y)=x.
\]

Then

\[
T_b^t(x,y)=(x+tby,y).
\]

Put

\[
g=\gcd(b,q).
\]

The complete history determines \(x\) and \(by\). There are exactly \(g\) possible values of \(y\) for every realized \(by\).

Hence

\[
\boxed{
D_1=q,\qquad D_k=\frac{q^2}{g}\quad(k\ge2).
}
\]

Each one-step row has \(q/g\) equally probable outcomes, giving

\[
\boxed{
\Delta_{\rm coll}=1-\frac gq.
}
\]

Therefore

\[
\boxed{
k^*=
\begin{cases}
2,&g=1,\\
\infty,&g>1.
\end{cases}
}
\]

When \(g>1\), the translation

\[
\sigma(x,y)=(x,y+q/g)
\]

commutes with \(T_b\), preserves \(\pi\), and is nontrivial.

| \(q\) | \(b\) | \(\Delta_{\rm coll}\) | \(D_1\) | \(D_2\) | \(k^*\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | \(1/2\) | 2 | 4 | 2 |
| 3 | 1 | \(2/3\) | 3 | 9 | 2 |
| 4 | 2 | \(1/2\) | 4 | 8 | \(\infty\) |
| 4 | 1 | \(3/4\) | 4 | 16 | 2 |

The four-state shear with \(q=2,b=1\) is the smallest nontrivial square torus.

Observing \(y\) instead gives

\[
\Delta_{\rm coll}=0,\qquad k^*=\infty.
\]

### Minimal branching obstruction

On the four-state shear, label the two fixed points and one point of the two-cycle by zero, and the remaining point by one.

With a suitable enumeration,

\[
T=(0)(1)(2\ 3),\qquad
\pi=(0,0,0,1).
\]

Then

\[
D_1=2,\qquad D_2=3,\qquad D_k=3\quad(k\ge2),
\]

and

\[
\Delta_{\rm coll}=\frac13.
\]

Exchanging the two fixed points is a hidden symmetry.

This is minimal for positive branching together with permanent reconstruction failure. For \(N=3,m=2\), positive branching forces \(D_2=3\).

### Reversible binary shift

Take

\[
X=\{0,1\}^{\ell},
\qquad
T(x_0,\ldots,x_{\ell-1})
=
(x_1,\ldots,x_{\ell-1},x_0).
\]

For \(\pi(x)=x_0\),

\[
D_k=2^{\min(k,\ell)},
\qquad
k^*=\ell.
\]

For \(\ell\ge2\),

\[
\Delta_{\rm coll}=\frac12.
\]

This achieves the information-theoretic lower bound.

Now observe

\[
\pi'(x)=x_0\oplus x_1.
\]

The first \(\ell-1\) successive differences determine the word up to its initial bit. The last difference is determined by the preceding differences.

Thus

\[
D_k=2^{\min(k,\ell-1)},
\qquad
h=\ell-1,\qquad k^*=\infty.
\]

The complement transformation

\[
\sigma(x)=x\oplus(1,\ldots,1)
\]

is the hidden symmetry.

For \(\ell=3\), this gives positive one-step ambiguity, exact prediction at depth two, and permanent twofold microstate ambiguity.

---

## Exhaustive finite census

The program enumerates every permutation and every unlabeled non-discrete partition of labeled sets through \(N=5\).

For this census only, define three mutually exclusive outcome counts.

- \(C_0\) counts deterministic coarse factors.
- \(C_1\) counts branching systems with finite microstate recovery.
- \(C_2\) counts branching systems with permanent hidden ambiguity.

| \(N\) | \(C_0\) | \(C_1\) | \(C_2\) | Total |
|---:|---:|---:|---:|---:|
| 2 | 2 | 0 | 0 | 2 |
| 3 | 12 | 12 | 0 | 24 |
| 4 | 96 | 216 | 24 | 336 |
| 5 | 720 | 4,320 | 1,080 | 6,120 |
| **Total** | **830** | **4,548** | **1,104** | **6,482** |

For every case the program independently enumerates fiber-preserving candidate permutations and checks the centralizer obstruction.

**All 6,482 cases passed.**

---

# Part III. Exact observer-medium inversion

## 7. Observability, gauge freedom, and noise

Let

\[
M=M_L\cdots M_1\in\mathbb Q^{d\times d}
\]

and

\[
O\in\mathbb Q^{r\times d}.
\]

Define

\[
A_k=\mathcal O_k=
\begin{pmatrix}
O\\
OM\\
\vdots\\
OM^{k-1}
\end{pmatrix}.
\]

The observed data satisfy

\[
Y_k=A_ks_0+\varepsilon.
\]

No invertibility assumption on the individual propagation stages is necessary for the observability results.

### Theorem 6. Exact Cayley–Hamilton cutoff

Let

\[
K_k=\ker A_k.
\]

Then

\[
\boxed{
K_d=K_{d+1}=\cdots
=
\bigcap_{t\ge0}\ker(OM^t).
}
\]

Full state reconstruction is possible precisely when

\[
\boxed{\operatorname{rank}(A_d)=d.}
\]

### Proof

The characteristic polynomial of \(M\) has the form

\[
p(z)=z^d+\sum_{j=0}^{d-1}a_jz^j.
\]

Cayley–Hamilton gives

\[
M^d=-\sum_{j=0}^{d-1}a_jM^j.
\]

Multiplying by \(O\),

\[
OM^d=-\sum_{j=0}^{d-1}a_jOM^j.
\]

Repeated multiplication expresses every subsequent observation block as a linear combination of the first \(d\) blocks.

Thus no later observation introduces a new row direction. ∎

More sharply, if the minimal polynomial of \(M\) has degree \(\nu\), the same cutoff holds at \(\nu\).

If \(s=\operatorname{rank}(O)>0\), an observable system satisfies

\[
\boxed{
\left\lceil\frac ds\right\rceil
\le k_{\rm obs}\le d-s+1.
}
\]

The lower bound follows because each block contributes at most \(s\) independent rows.

For the upper bound, a rank plateau makes the accumulated row space invariant under right multiplication by \(M\). It then cannot grow later. Before full rank, each step must therefore increase rank by at least one.

The universal cutoff \(d\) is sharp for a single-coordinate observer of a cyclic coordinate permutation.

### Spectral rank-defect criterion

Over a splitting field, observability is equivalent to

\[
\boxed{
Mv=\lambda v,\quad Ov=0
\quad\Longrightarrow\quad v=0.
}
\]

Indeed, any invisible eigenvector is invisible at every time.

Conversely, \(K_d\) is \(M\)-invariant. If it is nonzero, its scalar extension contains an eigenvector of the restricted operator.

This proves the criterion without approximating eigenvalues. The rational rank test itself requires no extension field.

---

### Theorem 7. Rational gauge decomposition

Set

\[
A=A_k,\qquad K=\ker A.
\]

Using the ordinary rational Euclidean inner product, define

\[
V_{\rm rec}=K^\perp=\operatorname{im}A^\top.
\]

Then

\[
\boxed{\mathbb Q^d=V_{\rm rec}\oplus K.}
\]

At \(k\ge d\), this is the permanent observable–unobservable decomposition.

### Proof

Every element \(A^\top z\) is orthogonal to every \(v\in K\), since

\[
v^\top A^\top z=(Av)^\top z=0.
\]

Rank-nullity gives the complementary dimensions.

An element in both spaces is orthogonal to itself, so its sum of squared rational coordinates vanishes. It must be zero. ∎

Every state decomposes uniquely as

\[
s_0=s_{\rm rec}+s_{\rm gauge},
\]

with

\[
As_0=As_{\rm rec}.
\]

No observer using these measurements can distinguish states differing by an element of \(K\).

---

### Theorem 8. Exact rational minimum-norm inverse

Let \(W\) be a rational symmetric positive-definite matrix acting on observation space.

If \(A\) has full column rank, then

\[
\boxed{
R_W=(A^\top WA)^{-1}A^\top W.
}
\]

It satisfies

\[
R_WA=I_d.
\]

All entries are rational.

At deficient rank, choose any rational matrix \(U\) whose columns form a basis of \(V_{\rm rec}\), and put

\[
C=AU.
\]

Then the correct formula is

\[
\boxed{
R_W=
U(C^\top WC)^{-1}C^\top W.
}
\]

For zero rank, take \(R_W=0\).

### Proof

The restriction of \(A\) to \(V_{\rm rec}\) is injective. Hence \(C\) has full column rank.

Every candidate signal can be expressed uniquely as

\[
s=Uz+v,\qquad v\in K.
\]

Its weighted residual is

\[
(As-Y)^\top W(As-Y)
=
(Cz-Y)^\top W(Cz-Y).
\]

The unique minimizing coordinate vector satisfies the normal equations

\[
C^\top WCz=C^\top WY.
\]

The Gram matrix is positive definite, giving

\[
z=(C^\top WC)^{-1}C^\top WY.
\]

The kernel component does not affect the residual. Orthogonality shows that the unique minimum-Euclidean-norm minimizing signal has \(v=0\).

All basis construction and inversion steps can be performed over \(\mathbb Q\). ∎

The resulting operators satisfy

\[
ARA=A,\qquad RAR=R,
\]

\[
(RA)^\top=RA,
\qquad
(WAR)^\top=WAR.
\]

For \(W=I\), these are the Moore–Penrose equations.

In particular,

\[
\boxed{RA=\Pi_{V_{\rm rec}}.}
\]

The reconstruction is exact on the recoverable subspace.

### Rank-deficient witness

Take

\[
M=I_2,\qquad O=(1,1),\qquad k=2.
\]

Then

\[
A=
\begin{pmatrix}
1&1\\
1&1
\end{pmatrix}.
\]

Its ordinary Gram inverse does not exist.

Nonetheless,

\[
A^+=\frac14
\begin{pmatrix}
1&1\\
1&1
\end{pmatrix},
\]

and

\[
A^+A=
\frac12
\begin{pmatrix}
1&1\\
1&1
\end{pmatrix}.
\]

Thus

\[
V_{\rm rec}=\operatorname{span}\{(1,1)\},
\qquad
K=\operatorname{span}\{(1,-1)\}.
\]

For example, the signal \((3,1)^\top\) produces measurements \((4,4)^\top\). Its minimum-norm reconstruction is \((2,2)^\top\).

### Weighted witness

Take

\[
M=\operatorname{diag}(1,0),\qquad O=(1,1),
\]

\[
A=
\begin{pmatrix}
1&1\\
1&0\\
1&0
\end{pmatrix},
\qquad
W=\operatorname{diag}(1,2,3).
\]

Exact inversion yields

\[
\boxed{
R_W=
\begin{pmatrix}
0&2/5&3/5\\
1&-2/5&-3/5
\end{pmatrix}.
}
\]

Direct multiplication gives \(R_WA=I_2\).

---

## 7.1 Exact noise-amplification law

Assume initially that \(A\) has full column rank and \(W=I\).

Let

\[
G_k=A_k^\top A_k,
\qquad
R_k=G_k^{-1}A_k^\top.
\]

Define the rational squared amplification

\[
\mathcal A_k=\|R_k\|_F^2.
\]

### Theorem 9. Trace identity

\[
\boxed{
\mathcal A_k=\operatorname{Tr}(G_k^{-1}).
}
\]

For every deterministic error vector,

\[
\boxed{
\|R_k\varepsilon\|^2
\le
\mathcal A_k\|\varepsilon\|^2.
}
\]

For zero-mean noise with covariance

\[
\mathbb E[\varepsilon\varepsilon^\top]=\sigma^2I,
\]

the exact mean squared error is

\[
\boxed{
\mathbb E\|\widehat s-s_0\|^2
=
\sigma^2\operatorname{Tr}(G_k^{-1}).
}
\]

### Proof

First,

\[
R_kR_k^\top
=
G_k^{-1}A_k^\top A_kG_k^{-1}
=
G_k^{-1}.
\]

Taking traces gives the identity.

Applying Cauchy–Schwarz to each row of \(R_k\) proves the deterministic inequality.

Finally,

\[
\begin{aligned}
\mathbb E\|R_k\varepsilon\|^2
&=
\operatorname{Tr}
\left(
R_k\mathbb E[\varepsilon\varepsilon^\top]R_k^\top
\right)\\
&=\sigma^2\operatorname{Tr}(G_k^{-1}).
\end{aligned}
\]

∎

The deterministic trace bound can be conservative. The white-noise identity is exact.

For rational positive-definite covariance \(\Sigma\), choosing \(W=\Sigma^{-1}\) gives

\[
\boxed{
\operatorname{Cov}(\widehat s-s_0)
=
(A^\top\Sigma^{-1}A)^{-1}.
}
\]

### Exact rational condition-number substitute

A scale-invariant squared Frobenius condition measure is

\[
\boxed{
\kappa_F^2(A)
=
\operatorname{Tr}(A^\top A)
\operatorname{Tr}((A^\top A)^{-1}).
}
\]

For full column rank,

\[
\kappa_F^2(A)\ge d^2,
\]

with equality precisely when \(A^\top A\) is a scalar multiple of \(I_d\).

This follows from matrix Cauchy–Schwarz, or from applying the scalar inequality to the positive eigenvalues of the Gram matrix. Its value is computable using rational matrix arithmetic alone.

### More observations cannot worsen this white-noise amplification

Write

\[
H=OM^k.
\]

Then

\[
G_{k+1}=G_k+H^\top H.
\]

For full-rank \(G_k\), the inverse update gives

\[
G_k^{-1}-G_{k+1}^{-1}
=
G_k^{-1}H^\top
(I+HG_k^{-1}H^\top)^{-1}
HG_k^{-1}.
\]

The right side is positive semidefinite. Consequently,

\[
\boxed{\mathcal A_{k+1}\le\mathcal A_k.}
\]

Equality holds precisely when \(H=0\).

This conclusion assumes independent observations with the same noise variance.

---

## 7.2 When medium mixing helps

Consider the coordinate-exchange medium

\[
M=
\begin{pmatrix}
0&1\\
1&0
\end{pmatrix},
\qquad
O=(1,0).
\]

At depth two,

\[
A_2=I_2.
\]

Both coordinates are fully recovered despite the single-coordinate observer.

For arbitrary \(k\ge2\),

\[
G_k=
\begin{pmatrix}
\lceil k/2\rceil&0\\
0&\lfloor k/2\rfloor
\end{pmatrix},
\]

giving

\[
\boxed{
\mathcal A_k
=
\frac1{\lceil k/2\rceil}
+
\frac1{\lfloor k/2\rfloor}.
}
\]

At even \(k\),

\[
\mathcal A_k=\frac4k.
\]

For comparison, the medium \(M=I_2\) with this observer leaves the second coordinate permanently invisible.

The benefit comes from spreading the observed row directions across the state space.

---

## 7.3 Exact spectral degeneracy and amplification

Consider the rational two-mode model

\[
M_b=
\begin{pmatrix}
1&0\\
0&b
\end{pmatrix},
\qquad
O=(1,1).
\]

Let

\[
S_1=\sum_{t=0}^{k-1}b^t,
\qquad
S_2=\sum_{t=0}^{k-1}b^{2t}.
\]

Then

\[
G_k=
\begin{pmatrix}
k&S_1\\
S_1&S_2
\end{pmatrix}.
\]

Its determinant has the exact expression

\[
\boxed{
\det G_k
=
kS_2-S_1^2
=
\sum_{0\le i<j<k}(b^i-b^j)^2.
}
\]

This follows by expanding the pairwise squared differences.

For \(k\ge2\), full reconstruction is possible precisely when \(b\ne1\).

Moreover,

\[
\boxed{
\mathcal A_k
=
\frac{k+S_2}
{\displaystyle\sum_{i<j}(b^i-b^j)^2}.
}
\]

At \(k=2\),

\[
A_2=
\begin{pmatrix}
1&1\\
1&b
\end{pmatrix},
\qquad
R_2=\frac1{b-1}
\begin{pmatrix}
b&-1\\
-1&1
\end{pmatrix}.
\]

Write the rational spectral separation as

\[
g=|1-b|.
\]

Then

\[
\boxed{
\mathcal A_2=\frac{3+b^2}{g^2}.
}
\]

| \(b\) | Spectral separation \(g\) | Exact amplification |
|---:|---:|---:|
| \(0\) | \(1\) | \(3\) |
| \(1/2\) | \(1/2\) | \(13\) |
| \(9/10\) | \(1/10\) | \(381\) |
| \(99/100\) | \(1/100\) | \(39,801\) |
| \(1\) | \(0\) | Full recovery impossible |

All four finite amplification values were verified by exact Gram inversion.

For arbitrary \(k\), every difference factors as

\[
b^i-b^j
=
(1-b)b^i
\sum_{a=0}^{j-i-1}b^a,
\qquad i<j.
\]

Therefore

\[
\mathcal A_k
=
\frac{k+S_2}{g^2Q_k(b)},
\]

where

\[
Q_k(b)=
\sum_{i<j}
b^{2i}
\left(\sum_{a=0}^{j-i-1}b^a\right)^2.
\]

This explicitly separates the inverse-square spectral-gap factor from temporal accumulation.

This law applies to the specified two-mode observation geometry. It cannot be generalized using eigenvalue separation alone.

---

# Part IV. Exact link between resolution and reconstruction error

## 7.4 A universal finite-codebook identity

An error formula requires a prior or a specified signal ensemble, a loss function, and a quantizer.

Choose a uniform finite codebook

\[
S\subseteq\mathbb Q^d,\qquad |S|=N.
\]

Let each scalar observation be quantized into \(m\) bins. With \(r\) observer coordinates and \(k\) time steps, the complete quantized history is

\[
w(s)=Q_m(A_ks).
\]

There are at most \(m^{rk}\) possible words.

For each nonempty observation cell \(S_w\), define

\[
n_w=|S_w|,
\qquad
\bar s_w=\frac1{n_w}\sum_{s\in S_w}s.
\]

### Theorem 10. Exact minimum reconstruction risk

Under squared Euclidean loss, the optimal estimator is

\[
\widehat s(w)=\bar s_w.
\]

Its risk is

\[
\boxed{
\mathcal E_{m,k}
=
\frac1N
\sum_w\sum_{s\in S_w}
\|s-\bar s_w\|^2.
}
\]

Equivalently,

\[
\boxed{
\mathcal E_{m,k}
=
\frac1{2N}
\sum_w\frac1{n_w}
\sum_{s,t\in S_w}\|s-t\|^2.
}
\]

### Proof

For an arbitrary reconstruction \(a_w\),

\[
\sum_{s\in S_w}\|s-a_w\|^2
=
\sum_{s\in S_w}\|s-\bar s_w\|^2
+
n_w\|\bar s_w-a_w\|^2.
\]

The unique minimizer is therefore \(\bar s_w\).

Expanding the pairwise squared distances gives

\[
\sum_{s,t\in S_w}\|s-t\|^2
=
2n_w\sum_{s\in S_w}\|s-\bar s_w\|^2.
\]

∎

This yields the exact equivalence

\[
\boxed{
\mathcal E_{m,k}=0
\iff
Q_mA_k\text{ is injective on }S.
}
\]

The same identity applies directly to the delay cells of Part II whenever microstates have rational vector representations.

### Exact lower bound from finite resolution

Define

\[
\delta^2=\min_{s\ne t\in S}\|s-t\|^2,
\qquad
D_{m,k}=|\{w(s):s\in S\}|.
\]

Each cell contains \(n_w(n_w-1)\) ordered pairs of distinct states.

Consequently,

\[
\boxed{
\mathcal E_{m,k}
\ge
\frac{\delta^2}{2N}
(N-D_{m,k})
\ge
\frac{\delta^2}{2N}
\max(0,N-m^{rk}).
}
\]

This turns the combinatorial reconstruction threshold into a quantitative rational error bound.

For the finite permutation problem specifically, the optimal probability of correctly identifying a uniformly chosen microstate is

\[
\boxed{
p_{\rm correct}(k)
=
\frac{D_k}{N}
=
\frac{m+\sum_{j=1}^{k-1}B_j}{N}.
}
\]

Indeed, each nonempty observation cell contributes exactly \(1/N\) to the optimal success probability.

Thus the exact improvement in optimal identification probability from one additional observation is

\[
\boxed{
p_{\rm correct}(k+1)-p_{\rm correct}(k)
=
\frac{B_k}{N}.
}
\]

This is a direct quantitative bridge between branching and reconstruction.

---

## 7.5 Exact gauge–resolution–medium decomposition

Let

\[
A=A_k,\qquad R=A^+,\qquad P=RA.
\]

For each observation cell, write

\[
u_s=s-\bar s_w,
\qquad
z_s=Au_s.
\]

Because \(P\) is an orthogonal projector,

\[
u_s=(I-P)u_s+Rz_s
\]

is an orthogonal decomposition.

Therefore

\[
\boxed{
\mathcal E_{m,k}
=
\mathcal E_{\rm gauge}
+
\operatorname{Tr}(R\Sigma_{m,k}R^\top)
}
\]

with

\[
\mathcal E_{\rm gauge}
=
\frac1N\sum_w\sum_{s\in S_w}
\|(I-P)(s-\bar s_w)\|^2
\]

and

\[
\Sigma_{m,k}
=
\frac1N\sum_w\sum_{s\in S_w}
z_sz_s^\top.
\]

This is an exact rational identity.

The first term records hidden state variation. The second records variation in unquantized measurements that remains inside each quantized observation cell, transformed by the reconstruction operator.

### Quantitative upper bound

Suppose all scalar observations lie in \([-H,H]\), with equal-width bins of width

\[
\eta=\frac{2H}{m}.
\]

The variance of any scalar supported on an interval of width \(\eta\) is at most \(\eta^2/4\). This follows by bounding the variance by the mean squared deviation from the interval midpoint.

Hence

\[
\operatorname{Tr}(\Sigma_{m,k})
\le
\frac{rkH^2}{m^2}.
\]

Using the Frobenius amplification inequality,

\[
\boxed{
\mathcal E_{m,k}
\le
\mathcal E_{\rm gauge}
+
\frac{rkH^2}{m^2}\|A_k^+\|_F^2.
}
\]

In the full-rank case this becomes

\[
\boxed{
\frac{\delta^2}{2N}\max(0,N-m^{rk})
\le
\mathcal E_{m,k}
\le
\frac{rkH^2}{m^2}
\operatorname{Tr}(G_k^{-1}).
}
\]

For the two-mode medium of Section 7.3,

\[
\boxed{
\mathcal E_{m,k}
\le
\frac{kH^2(k+S_2)}
{m^2g^2Q_k(b)}.
}
\]

This gives the requested explicit trade-off between resolution, temporal depth, spectral separation, and reconstruction error under stated hypotheses.

At \(k=2\),

\[
\boxed{
\mathcal E_{m,2}
\le
\frac{2H^2(3+b^2)}{m^2g^2}.
}
\]

Under the separate model of additive independent centered measurement errors of variance \(H^2/(3m^2)\), the corresponding full-rank linear-estimator identity is exactly

\[
\boxed{
\mathbb E\|\widehat s-s_0\|^2
=
\frac{H^2(k+S_2)}
{3m^2g^2Q_k(b)}.
}
\]

That variance assumption must be supplied. Ordinary deterministic quantization does not automatically satisfy it.

---

## 7.6 Falsification of a universal scalar spectral-gap law

Use the codebook

\[
S=\{(-1,-1),(-1,1),(1,-1),(1,1)\},
\]

the observer

\[
O=(1,1),
\]

and the observation window \(k=2\).

Consider three media

\[
M_A=
\begin{pmatrix}
1&0\\
0&1/2
\end{pmatrix},
\]

\[
M_B=
\begin{pmatrix}
3/4&1/4\\
1/4&3/4
\end{pmatrix},
\]

\[
M_C=
\begin{pmatrix}
1&-3/2\\
0&1/2
\end{pmatrix}.
\]

All three have eigenvalues \(1,1/2\). Their spectral separation is exactly \(1/2\).

Their observation matrices are

\[
A_A=
\begin{pmatrix}
1&1\\
1&1/2
\end{pmatrix},
\quad
A_B=
\begin{pmatrix}
1&1\\
1&1
\end{pmatrix},
\quad
A_C=
\begin{pmatrix}
1&1\\
1&-1
\end{pmatrix}.
\]

Quantize scalar measurements on \([-2,2]\) using

\[
Q_m(v)=
\min\left(m-1,
\left\lfloor\frac{m(v+2)}4\right\rfloor
\right).
\]

Exact enumeration gives the following minimum mean squared reconstruction errors.

| Medium | Rank | Gap | \(m=2\) | \(m=3\) | \(m=4\) |
|---|---:|---:|---:|---:|---:|
| \(M_A\) | 2 | \(1/2\) | \(1/2\) | \(1\) | \(0\) |
| \(M_B\) | 1 | \(1/2\) | \(4/3\) | \(1\) | \(1\) |
| \(M_C\) | 2 | \(1/2\) | \(1/2\) | \(0\) | \(0\) |

The full-rank channels \(A_A,A_C\) already yield different risks at \(m=3\), despite identical \(m,k\), observer, eigenvalues, codebook, and quantizer.

Hence no universal function

\[
\mathcal E=F(m,k,\text{spectral gap})
\]

can exist.

The actual observation geometry matters.

This example also shows why increasing the number of bins need not monotonically improve error when quantizer boundaries move. Monotonicity is guaranteed for nested refinements.

---

# 8. Complete standalone Python verifier

**Filename:** `verify_cloud4_equilibrium_observer.py`

**Dependencies:** Python 3 standard library only.

**Execution:** `python3 verify_cloud4_equilibrium_observer.py`

All divisions involving nonintegral quantities use `Fraction`. No floating-point literals, numerical linear algebra packages, approximate eigenvalue computations, randomized tests, or numerical tolerances are used.

```python
# verify_cloud4_equilibrium_observer.py
from fractions import Fraction as F
from itertools import permutations, product
from collections import Counter

def histories(t, p):
    w = [()] * len(t)
    for _ in t:
        w = [(p[i],) + w[j] for i, j in enumerate(t)]
        yield w

def audit(t, p):
    n, m = len(t), max(p)+1
    size = Counter(p)
    c = Counter(zip(p, (p[j] for j in t)))
    P = [[F(c[i,j], size[i]) for j in range(m)] for i in range(m)]
    for j in range(m):
        assert sum(size[i]*P[i][j] for i in range(m)) == size[j]
    if len(set(size.values())) == 1:
        assert all(sum(col)==1 for col in zip(*P))
    D = 1-sum(size[i]*a*a for i,row in enumerate(P) for a in row)/n
    assert (D==0) == all(len({p[t[i]] for i in range(n) if p[i]==b})==1
                         for b in range(m))
    counts = [len(set(w)) for w in histories(t,p)]
    h = counts.index(counts[-1])+1
    assert h <= n-m+1 and counts[:h] == sorted(set(counts))
    assert counts[h-1:] == [counts[-1]]*(n-h+1)
    assert (h==1) == (D==0)
    k = h if counts[-1]==n else None
    if k:
        assert m**k >= n
    return P,D,counts,k

def census(n):
    X = tuple(range(n))
    perms = list(permutations(X))
    totals = [0]*3
    for p in product(X, repeat=n):
        if max(p)==n-1 or any(a>1+max(p[:i],default=-1)
                              for i,a in enumerate(p)):
            continue
        group = [s for s in perms if s!=X and tuple(p[j] for j in s)==p]
        for t in perms:
            P,D,counts,k = audit(t,p)
            sym = any(all(t[s[i]]==s[t[i]] for i in X) for s in group)
            assert sym == (k is None)
            totals[0 if not D else 1 if k else 2] += 1
    return totals

for n,expected in enumerate(([2,0,0],[12,12,0],[96,216,24],[720,4320,1080]),2):
    got = census(n)
    assert got==expected
    print(n,got)

def cycle(n):
    return tuple(range(1,n))+(0,)

for n in range(3,13):
    for m in range(2,n):
        a = n-m+1
        assert audit(cycle(n), (0,)*a+tuple(range(1,m)))[3]==a

def balanced(n,m):
    letters = range(m)
    c = {(i,):n//m+int(i<n%m) for i in letters}
    while max(c.values())>1:
        h = len(next(iter(c)))
        a = n//m**(h+1)
        new = {}
        for w in product(letters, repeat=h-1):
            cols = sorted(letters,key=lambda j:-c[w+(j,)])
            pos = 0
            for i in letters:
                r = c[(i,)+w]-m*a
                chosen = {cols[(pos+j)%m] for j in range(r)}
                pos += r
                for j in letters:
                    new[(i,)+w+(j,)] = a+int(j in chosen)
        c = new
    words = [w for w in c if c[w]]
    starts = {}
    for i,w in enumerate(words):
        starts.setdefault(w[:-1],[]).append(i)
    t = tuple(starts[w[1:]].pop() for w in words)
    p = tuple(w[0] for w in words)
    for j,W in enumerate(histories(t,p),1):
        assert len(set(W))==min(n,m**j)
        if m**j>=n:
            break

for m in range(2,9):
    for n in range(m+1,65):
        balanced(n,m)

def torus(q,b):
    t = tuple(((x+b*y)%q)*q+y for x,y in product(range(q),repeat=2))
    return t, tuple(i//q for i in range(q*q))

for q in range(2,9):
    t,p = torus(q,1)
    assert audit(t,p)[1:] == (F(q-1,q),[q]+[q*q]*(q*q-1),2)
    assert audit(t,tuple(i%q for i in range(q*q)))[1]==0
t,p = torus(4,2)
assert audit(t,p)[1:]==(F(1,2),[4]+[8]*15,None)
assert audit((0,1,3,2),(0,0,0,1))[1:]==(F(1,3),[2,3,3,3],None)
P,D,_,_ = audit((0,3,1,2),(0,2,1,0))
assert P==[[F(1,2),F(1,2),0],[0,0,1],[1,0,0]] and D==F(1,4)
P,D,_,_ = audit((1,2,0,3,4,5),(0,1,2,0,1,2))
assert D==F(1,2) and P[0][1]!=P[1][0]
for l in range(2,7):
    X = list(product(range(2),repeat=l))
    t = tuple(X.index(x[1:]+x[:1]) for x in X)
    assert audit(t,tuple(x[0] for x in X))[3]==l
    a = audit(t,tuple(x[0]^x[1] for x in X))
    assert a[2][:l]==[2**min(i,l-1) for i in range(1,l+1)] and a[3] is None

def tr(A):
    return list(map(list,zip(*A)))

def mul(A,B):
    return [[sum(x*y for x,y in zip(r,c)) for c in tr(B)] for r in A]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def reduce_rows(A):
    B = [list(map(F,r)) for r in A]
    piv = []
    for j in range(len(B[0])):
        i = len(piv)
        u = next((u for u in range(i,len(B)) if B[u][j]),None)
        if u is None:
            continue
        B[i],B[u] = B[u],B[i]
        B[i] = [a/B[i][j] for a in B[i]]
        for v,row in enumerate(B):
            if v!=i:
                B[v] = [a-row[j]*b for a,b in zip(row,B[i])]
        piv.append(j)
    return B,piv

def inv(A):
    n = len(A)
    B,piv = reduce_rows([r+s for r,s in zip(A,eye(n))])
    assert piv[:n]==list(range(n))
    return [r[n:] for r in B]

def obs(O,M,k):
    A = []
    for _ in range(k):
        A.extend(O)
        O = mul(O,M)
    return A

def filt(A,W=None):
    W = eye(len(A)) if W is None else W
    B,piv = reduce_rows(A)
    if not piv:
        return tr(A)
    U = tr(B[:len(piv)])
    C = mul(A,U)
    H = mul(tr(C),W)
    R = mul(U,mul(inv(mul(H,C)),H))
    Q,J = mul(R,A),mul(A,R)
    assert mul(A,Q)==A and mul(Q,R)==R and Q==tr(Q)
    assert mul(W,J)==tr(mul(W,J))
    return R

def amp(A):
    G = inv(mul(tr(A),A))
    R = filt(A)
    assert mul(R,tr(R))==G
    return sum(row[i] for i,row in enumerate(G))

O = [[1,1]]
def medium(b):
    return [[1,0],[0,b]]

assert filt(obs(O,eye(2),2))==[[F(1,4)]*2]*2
assert filt(obs(O,medium(0),3),[[1,0,0],[0,2,0],[0,0,3]])==[
    [0,F(2,5),F(3,5)],[1,F(-2,5),F(-3,5)]]
for k in range(2,8):
    assert amp(obs([[1,0]],[[0,1],[1,0]],k))==F(1,k//2)+F(1,(k+1)//2)
    for b in [0,F(1,2),F(9,10),F(99,100)]:
        z = [b**i for i in range(k)]
        L = sum((z[i]-z[j])**2 for i in range(k) for j in range(i))
        a = amp(obs(O,medium(b),k))
        assert a==F(k+sum(x*x for x in z),L)
        if k==2:
            assert a==F(3+b*b,(1-b)**2)
            print(b,a)

def center(rows):
    mu = [F(sum(c),len(rows)) for c in zip(*rows)]
    return [[x-y for x,y in zip(r,mu)] for r in rows]

def norm2(A):
    return sum(x*x for r in A for x in r)

def risk(A,m):
    groups = {}
    for s in product((-1,1), repeat=2):
        y = mul([s],tr(A))[0]
        assert all(-2<=v<=2 for v in y)
        w = tuple(min(m-1,((v+2)*m)//4) for v in y)
        groups.setdefault(w,[]).append(s)
    R = filt(A)
    total = 0
    for S in groups.values():
        X = center(S)
        Z = mul(X,tr(A))
        V = mul(Z,tr(R))
        K = [[x-y for x,y in zip(u,v)] for u,v in zip(X,V)]
        assert norm2(X)==norm2(K)+norm2(V)
        total += norm2(X)
    e = F(total,4)
    assert e >= 4*F(4-len(groups),8)
    if len(reduce_rows(A)[1])==2:
        assert e <= amp(A)*len(A)*F(4,m*m)
    return e

A = obs(O,medium(F(1,2)),2)
assert A==obs(O,mul(medium(2),medium(F(1,4))),2)
assert risk(A,2)==F(1,2) and risk(A,4)==0
assert risk(obs(O,medium(F(1,2)),3),2)==F(1,2)
B = obs(O,[[F(3,4),F(1,4)],[F(1,4),F(3,4)]],2)
C = obs(O,[[1,F(-3,2)],[0,F(1,2)]],2)
assert amp(C)==1 and risk(A,3)==1 and risk(C,3)==0
assert risk(C,2)==F(1,2) and risk(C,4)==0
assert risk(B,3)==1
print([[risk(D,m) for m in (2,3,4)] for D in (A,B,C)])
assert risk(B,2)==F(4,3) and risk(B,4)==1
print("All checks passed")
```

### Actual Cloud execution output

```text
2 [2, 0, 0]
3 [12, 12, 0]
4 [96, 216, 24]
5 [720, 4320, 1080]
0 3
1/2 13
9/10 381
99/100 39801
[[Fraction(1, 2), Fraction(1, 1), Fraction(0, 1)], [Fraction(4, 3), Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 2), Fraction(0, 1), Fraction(0, 1)]]
All checks passed
```

---

# 9. Final mathematical synthesis

The common mathematical object underlying both problems is the equivalence relation induced by complete observations.

For reversible finite dynamics,

\[
x\sim y
\iff
\pi(T^tx)=\pi(T^ty)\quad\forall t\ge0.
\]

For rational linear dynamics,

\[
s\sim s'
\iff
s-s'\in\ker\mathcal O_d.
\]

For quantized observation,

\[
s\sim s'
\iff
Q_m(A_ks)=Q_m(A_ks').
\]

The permanent observation classes determine the exact limit of recoverability.

| Property | Finite reversible system | Rational linear medium |
|---|---|---|
| Observation refinement | \(D_k\) increases | \(\operatorname{rank}A_k\) increases |
| Stabilization cutoff | \(N-m+1\) | \(d\) |
| Permanent ambiguity | Identical infinite words | Kernel of \(A_d\) |
| Obstruction | Observation-preserving centralizer symmetry | Invisible invariant subspace |
| Exact reconstruction | Singleton history cells | Full column rank |
| Finite-resolution uncertainty | Collision defect | Within-cell covariance |
| Noise sensitivity | Cell geometry | Inverse Gram trace |

The strongest justified physical conclusions are these.

1. **Reversible microscopic dynamics can generate positive finite-resolution prediction ambiguity at exact macroscopic equilibrium.**
2. **Finite observation histories always restore deterministic prediction in a finite reversible system.** Complete microstate recovery additionally requires the absence of hidden observational symmetries.
3. **A spatially localized observer can recover an entire multidimensional latent state through temporal measurements** precisely when the accumulated observations separate its degrees of freedom.
4. **Medium inversion has a mathematically unavoidable noise cost.** The exact white-noise cost is the inverse Gram trace.
5. **Resolution, observation time, and spectral separation interact through observation geometry.** Their scalar values alone cannot determine reconstruction accuracy.

The resulting foundation is exact and falsifiable. Extending these statements to thermodynamic entropy production, continuous phase spaces, or physical spacetime propagation would require additional physical assumptions beyond the finite models proved here.