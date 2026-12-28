# CLOUD17 — Research report

**I did not obtain two independently verified resolutions of the requested open conjectures.** The live-source checks eliminated several apparently promising targets that already have solutions.

I did obtain a candidate asymptotic theorem for the higher-dimensional version of a recent Formal Conjectures problem. Its proof is given below, together with an exact computational certificate for the construction used in the upper bound.

| Result | Status |
|---|---|
| Minimum size of spanning line-all-even sets | Candidate sharp asymptotic \(m_d=(8+o(1))d\) |
| Minimum size of all-even sets | Candidate lower bound \(n>d^{7/6}/128\) |
| Exact three-dimensional minimum | Unresolved |
| Nonexistence of all-even sets in three dimensions | Unresolved |
| Exact Python verification | Passed in three interpreter modes |
| Lean 4.37.1 | Uncompiled certificate source provided below |

The two mathematical results concern growing dimension. They merit independent proof review before any publication or priority claim.

---

# 1. Live status and prior-art audit

Checks performed on **27 December 2026 UTC**, using the Cloud environment's clock.

## 1.1 Formal Conjectures — ArXiv 2612.11566

**Source:** Daniel Kalmanovich and Gabriel Nivasch, [*Line-all-even sets in all dimensions*](https://arxiv.org/abs/2612.11566), 7 December 2026.

**Formal statement:** [LineAllEvenSets.lean](https://github.com/google-deepmind/formal-conjectures/blob/cb7ce829bfba29dc3254fc8d616ea4e2d39a493a/FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean).

The repository's two declarations are

```lean
Arxiv.«2612.11566».smallest_non_planar_line_all_even
Arxiv.«2612.11566».no_all_even_set_in_R3
```

Both were labelled `research open` in the inspected source.

### Exact question A — Problem 5.1

A finite nonempty set \(S\subset\mathbb R^d\) is **line-all-even** if, for every nonzero vector \(u\), the number of distinct affine lines parallel to \(u\) meeting \(S\) is even.

The authors ask:

> What is the smallest cardinality of a non-planar line-all-even set in \(\mathbb R^3\)?

Write \(m_d\) for the minimum cardinality of an affinely spanning line-all-even set in \(\mathbb R^d\).

### Exact question B — Seoane-Sepúlveda's question

A finite nonempty set \(S\subset\mathbb R^d\) is **all-even** if, for every nonzero linear functional \(f\), the set \(f(S)\) has even cardinality.

The question is whether every finite nonempty subset of \(\mathbb R^3\) has a one-dimensional projection of odd cardinality.

### Prior results located

| Source | Result |
|---|---|
| [Kalmanovich–Nivasch, arXiv:2610.38864](https://arxiv.org/abs/2610.38864) | Original projection-parity questions and planar constructions |
| [Kalmanovich–Nivasch, arXiv:2612.11566](https://arxiv.org/abs/2612.11566) | \(m_d\le8\cdot5^{d-2}\), with \(10\le m_3\le40\) |
| [Zenodo 25633670](https://doi.org/10.5281/zenodo.25633670) | 38-point construction |
| [36-point construction](https://github.com/octopus-sios/math-killer/blob/93fd87bac30e321f2a6ce8e2d5199244c09368e3/results/line-all-even-nonplanar-min/PROOF.md) | \(m_3\le36\) |
| [Omega Institute PR 42236](https://github.com/the-omega-institute/trureturing/pull/42236) | Reported Lean exclusion of ten-point examples |
| [Foundation-0 PR 375](https://github.com/Foundation-0/math0/pull/375) | \(m_3\le34\), \(m_d\le8d+14\), and a lower bound \(56(d+1)/25-11\) for \(d\ge1000\) |
| [Foundation-0 PR 377](https://github.com/Foundation-0/math0/pull/377) | Structural obstruction using central symmetry |
| [solved-conjectures issue 3214](https://github.com/1337isnot1337/solved-conjectures/issues/3214) | Separate investigation of the all-even question, released without a solution |

The strongest located three-dimensional interval is therefore

\[
\boxed{12\le m_3\le34.}
\]

I found no resolution of either exact three-dimensional question in the inspected material.

Direct requests to Zenodo and erdosproblems.com were blocked by the environment. Zenodo records were cross-checked through DataCite, GitHub and DOI references. The [community Erdős database](https://github.com/teorth/erdosproblems) was accessible.

These limitations prevent an exhaustive priority determination.

---

# 2. Candidate theorem — Sharp asymptotic size of line-all-even sets

## Statement

Let \(m_d\) be defined as above.

**Theorem A, proposed.**

\[
\boxed{\displaystyle \lim_{d\to\infty}\frac{m_d}{d}=8.}
\]

More precisely, the argument gives

\[
8d-O(d^{4/5})\le m_d\le8d+14.
\]

The upper bound is prior work. The proposed contribution is the matching leading coefficient in the lower bound.

## 2.1 Elementary parity observations

For a finite set \(S\), define

\[
L_S(u)=|S|-\#\{\text{occupied lines parallel to }u\}.
\]

A line containing \(k\) points contributes \(k-1\) to \(L_S(u)\).

A generic direction has no parallel secant, so every line-all-even set has even cardinality. Consequently its loss is even in every direction.

In particular, a direction determined by exactly one pair is impossible.

We will repeatedly use the following consequence of the central-symmetry obstruction in Foundation-0 PR 377.

### Lemma 1 — Unpaired points span

For every \(o\in\mathbb R^d\), if \(S\) is spanning and line-all-even, then

\[
\{s-o:s\in S,\ 2o-s\notin S\}
\]

spans \(\mathbb R^d\) linearly.

**Proof.**

Translate \(o\) to zero. Suppose all unpaired points lie in a linear hyperplane \(H\). The points outside \(H\) occur in opposite pairs.

Write \(B=S\cap H\).

If \(B=-B\), the entire configuration is centrally symmetric. A line direction through the origin and a nonzero point of \(S\) has precisely one fixed occupied line under negation. The other occupied lines pair off, giving an odd count.

Otherwise put \(E=B\triangle(-B)\). Choose a generic linear functional \(\ell\) on \(H\) uniquely maximized on \(E\) at \(e\), with \(\ell(e)>0\).

Use coordinates \((p,z)\in H\oplus\mathbb R\). Among upper points \(z>0\), minimize

\[
\frac{\ell(p)-\ell(e)}z.
\]

For a minimizer put \(w=(p-e)/z\).

Under projection along \((w,1)\), each upper point has image \(p'-z'w\) with functional value at least \(\ell(e)\). One image is \(e\). The lower images are their negatives.

The union of the upper and lower images has even size and intersects \(E\) precisely at \(e,-e\). Its intersection with \(B\) therefore has odd size. Since \(B\) has even size, the complete projected image has odd size, a contradiction. \(\square\)

---

## 2.2 A quotient with few exceptional pairs

Let \(n=|S|\), and assume \(n\le9d\), since otherwise the desired lower bound is automatic.

Put \(T=\lceil d^{1/5}\rceil\).

For a linear subspace \(K\), let \(c(K)\) count the distinct nonzero projective directions represented by the image of \(S\) in \(\mathbb R^d/K\).

Choose \(K\) minimizing

\[
c(K)+T\dim K.
\]

This minimum exists since both quantities are nonnegative integers and their possible values are bounded for the purpose of minimization by the value at \(K=0\).

Write \(V=\mathbb R^d/K\), \(r=\dim V\).

We have

\[
\dim K\le n/T=O(d^{4/5}).
\]

Moreover, quotienting \(V\) by any additional one-dimensional subspace decreases the number of represented projective directions by at most \(T\).

Take any basis \(e_1,\dots,e_r\) consisting of represented directions.

The \(i\)-th column is the set of original points projecting to nonzero multiples of \(e_i\).

Call a pair \(\{i,j\}\) exceptional if some difference of projected points has support exactly \(\{i,j\}\) without coming from a point in column \(i\) and a point in column \(j\).

### Lemma 2 — Exceptional-pair bound

Uniformly in the selected basis, the number of exceptional pairs is

\[
O(n^{3/2}\sqrt T+n)=O(d^{8/5}).
\]

**Proof.**

Points projecting outside the coordinate axes will be called exterior points.

Pairs involving one exterior point and either a coordinate-axis point or zero give at most \(O(n)\) different labels. For a fixed exterior point, cancelling all but two coordinates permits at most three possible two-element support labels.

For the remaining labels choose one exterior-exterior witnessing edge per label. Thus every edge of the resulting graph has a distinct two-coordinate support.

Any two vertices have \(O(T+1)\) common neighbors.

To see this, write their projected positions as \(p,q\). The two support labels associated to a common neighbor must be distinct.

If \(p-q\) has three or four nonzero coordinates, there are boundedly many possible pairs of labels. Distinctness of edge labels bounds the number of neighbors.

If \(p-q\) has support \(\{i,j\}\), a common neighbor either belongs to a bounded exceptional list or has one of two forms

\[
c+\lambda_k e_k,
\]

where \(c\ne0\) is fixed for each form and the varying indices \(k\) are distinct.

Quotienting by \(c\) merges each of these projective directions with an existing coordinate direction. The represented directions before quotienting are distinct apart from at most a bounded number of coincidences. Optimality of \(K\) bounds the size of either family by \(T+O(1)\).

Support zero or one cannot arise from two distinct support labels with a common endpoint in the remaining cases.

If the graph has \(N\le n\) vertices and \(E\) edges, double-counting two-edge paths gives

\[
\sum_v\binom{\deg v}{2}=O(TN^2).
\]

Cauchy–Schwarz gives \(E=O(N^{3/2}\sqrt T+N)\), proving the assertion. \(\square\)

A pair that is not exceptional will be called good.

---

## 2.3 The affine-group calculation

Choose a linear splitting of the quotient. A column consists of points

\[
ae_i+b,\qquad a\ne0,\quad b\in K.
\]

Represent such a point by the affine map \(g=(a,b)\) acting on \(K\) by

\[
x\longmapsto ax+b.
\]

The group operation is

\[
(a,b)(c,f)=(ac,b+af).
\]

For two distinct good columns \(A,B\), equality of cross-secant directions is exactly equality of

\[
g^{-1}h,\qquad g\in A,\ h\in B.
\]

Indeed, normalizing the coefficient on \(e_i\) gives the two invariants

\[
\frac ca,\qquad \frac{f-b}{a}.
\]

No such line contains a third point, by goodness of the pair and linear independence of the coordinate axes.

Consequently, in the group algebra over \(\mathbb F_2\),

\[
A^*B=0,\qquad A^*=\sum_{g\in A}g^{-1}.
\tag{1}
\]

Here a finite set also denotes the sum of its elements in the group algebra.

### Lemma 3 — Transfer of central symmetry

Suppose \(A\) is invariant under left multiplication by a reflection \(s=(-1,b)\). If \(A^*B=0\), then \(sB=B\).

**Proof.**

Choose the positive-slope representative from every reflection pair in \(A\), obtaining \(C\). Then

\[
A=(1+s)C,\qquad A^*=C^*(1+s).
\]

The positive-slope affine group admits a multiplication-invariant total ordering, using scale first and then a lexicographic order on translations. A finite nonempty product of two nonzero group-algebra elements supported in this group has a unique extreme product and cannot vanish.

The same injectivity holds on each of the two slope-sign cosets.

Thus \(C^*(1+s)B=0\) implies \((1+s)B=0\), as required. \(\square\)

### Lemma 4 — Few centrally symmetric columns

For every represented basis, at most \(O(d^{4/5})\) columns are centrally symmetric.

**Proof.**

Put \(D=d^{4/5}\). By Lemma 2 there are \(O(D^2)\) bad pairs.

A symmetric column has a unique center, lying in \(K\). Two symmetric good columns have the same center by Lemma 3.

If there are more than \(O(D)\) symmetric columns, one center occurs on all but \(O(D)\) of them, by counting the bad pairs between distinct center classes.

Retain a subset of these common-center columns in a basis. Complete the basis using images of unpaired points relative to that center, which is possible by Lemma 1.

All retained columns are unchanged as projective classes. Each newly chosen column contains an unpaired point, so every pair between the retained and new columns is exceptional by Lemma 3.

Choose the retained number at most \(r/2\). The resulting number of exceptional pairs contradicts Lemma 2 unless the original symmetric-column count was \(O(D)\). \(\square\)

---

## 2.4 Classification of small columns

The following elementary group-algebra classification is the key finite step.

### Lemma 5

Let \(A\) be a finite set of affine maps with nonzero scalar slopes. Suppose

\[
A^*A=0,\qquad 2\le |A|\le6.
\]

Then either

1. \(A\) is invariant under a common left reflection, or
2. \(|A|=6\), and after rescaling and changing the lift of the corresponding basis vector, the column has the form

\[
\{e+x:x\in X\}\cup\{-e+x:x\in X\},
\qquad |X|=3.
\tag{2}
\]

**Proof.**

Project to the group of positive absolute slopes. Its group algebra is an integral domain by the extreme-product argument. It follows that every absolute slope occurs an even number of times.

If two distinct extreme absolute slopes are present, the ratio of the largest to the smallest can arise only between their two corresponding levels.

The resulting cross product vanishes. At least one extreme level has two elements. A two-element set whose inverse product with a nonempty finite set vanishes must consist of a reflection pair. Indeed the quotient of the two maps permutes a finite nonempty set by left multiplication, so it has finite order. The only nonidentity finite-order scalar affine maps are reflections.

Lemma 3 forces both extreme levels to have the same reflection.

This handles two levels. With three levels, each has two points. The coefficient at absolute ratio one shows that the middle level is itself a reflection pair. Unless the middle absolute slope is the geometric mean of the extremes, its reflection agrees with theirs by the unique intermediate ratio.

In the remaining geometric-mean case, normalize the minimum-slope pair to

\[
(l,0),\quad(-l,0).
\]

Write the maximum pair as

\[
(u,v),\quad(-u,-v)
\]

and the middle pair as

\[
(m,z+w),\quad(-m,z-w),
\qquad m^2=lu.
\]

At positive ratio \(m/l=u/m\), cancellation gives equality modulo two of the two translation multisets

\[
\left\{\frac{w+z}{l},\frac{w-z}{l}\right\},
\qquad
\left\{\frac{v-w+z}{m},\frac{v-w-z}{m}\right\}.
\]

If \(z\ne0\), the two differences have respective magnitudes proportional to \(1/l\) and \(1/m\), which is impossible. Hence \(z=0\), proving common symmetry.

Finally assume only one absolute slope occurs. Rescale it to one. Let \(P,N\) be the translation sets of the positive and negative slopes.

The condition at positive ratio one says that \(P\) and \(N\) have equal difference multisets modulo two.

For cardinalities at most six, unequal nonzero sizes would have to be \(1,3\), \(1,5\), or \(2,4\), up to interchange. The first two are impossible by a uniquely extreme nonzero difference. The third is impossible because \(\binom22\) and \(\binom42\) have different parity. An empty side is also impossible.

Thus the sizes are equal.

For size one or two on each side they are reflected translates, giving central symmetry. For size three, a triple with a repeated unoriented difference is an arithmetic progression. Its odd difference multiset determines its endpoints. Otherwise the three unoriented differences determine the triple up to translation and reflection, as can be seen by choosing a generic ordering functional and recovering the two consecutive gaps.

A reflected translate gives central symmetry. A translate gives (2) after changing the lift of the basis vector. \(\square\)

### Applying the classification

Odd-size columns can never make a good pair with one another, since their cross product contains an odd number of terms. Hence there are \(O(D)\) odd columns.

We also need to justify applying the self-product hypothesis in Lemma 5 to actual columns.

For columns of a fixed size \(m\in\{2,4,6\}\), order their elements arbitrarily. A good pair admits a perfect matching of its \(m^2\) ordered cross pairs into equal ratios, by (1). Color each good pair by one such matching.

There are finitely many colors depending only on \(m\).

A monochromatic triangle of columns \(i<j<k\) forces the middle column to satisfy \(A_j^*A_j=0\). Indeed a matched entry \((s,t)\leftrightarrow(s',t')\) asserts equality of the left quotients

\[
g_{i,s'}g_{i,s}^{-1}
=
g_{j,t'}g_{j,t}^{-1}.
\]

Using the same matching on the other two edges gives the corresponding equality within the middle column.

The finite Ramsey theorem now implies that all but \(O(D)\) small columns satisfy the self-product classification. Otherwise, the graph of exceptional pairs on the unclassified columns would need \(\Omega(k^2)\) edges to prevent a sufficiently large good clique.

Combining this with Lemma 4, all but \(O(D)\) columns have size at least eight or have the six-point form (2).

---

## 2.5 Excluding a large population of six-point columns

Let \(s\) denote the number of remaining six-point columns, and let \(R\) be the number of exterior points.

Let \(W\subset V\) be the span of the exterior projections and the \(O(D)\) exceptional columns from the preceding classification.

Put \(w=\dim W\).

A basis of the exterior projections can be extended to a represented basis of \(V\). Applying the previous argument to that basis gives

\[
6w\le R+O(D).
\tag{3}
\]

Here each selected exterior direction consumes at least six exterior points apart from the bounded exceptional population.

Choose a basis for the subspace of \(W\) generated by its vectors with support at most three, using such vectors as basis elements. The union of their supports has size at most \(3w\).

An index outside this union cannot occur in any relation belonging to \(W\) with support at most three.

Suppose a six-point index \(i\) lies outside the union. Its two caps are \(X\pm e_i\), as in (2). Set

\[
H=\pi^{-1}(W),\qquad B=S\cap H,
\]

where \(\pi\) is the original quotient map.

For every direction contained in \(H+\mathbb Re_i\) but outside \(H\), all collisions occur within \(B\cup(X+e_i)\cup(X-e_i)\).

Otherwise a relation involving \(i\) and at most two other coordinate indices would lie in \(W\).

Thus for every \(a\in H\),

\[
\big|B\cup(X+a)\cup(X-a)\big|
\quad\text{is even}.
\tag{4}
\]

Also \(|B|\) is even, since all remaining exterior-to-\(H\) columns have even cardinality.

We use the following three-layer obstruction, adapting the cap argument from Foundation-0 PR 375.

### Lemma 6 — Triangular caps are impossible

Suppose \(|X|=3\) and \(X\) is noncollinear. Then no even finite \(B\) satisfies (4).

**Proof.**

By an affine coordinate transformation, normalize

\[
X=\{(0,0),(2,0),(0,2)\}.
\]

Additional coordinates in \(H\) may be retained as zero coordinates of the cap.

Let

\[
f(a)=|(X+a)\cap B|\pmod2.
\]

For \(a\ne0\), the parity equation is

\[
f(a)+f(-a)+g(a)=0,
\]

where \(g(a)\) counts the intersections of the two translated caps that lie outside \(B\).

At \(a=0\), (4) implies \(f(0)=1\).

Summing over unordered opposite pairs of nonzero shifts, the sum of the two \(f\)-terms is

\[
3|B|-f(0)\equiv1\pmod2.
\]

Hence an odd number of the three cap-pair midpoints lie outside \(B\).

Now restrict to integral shifts in the normalized cap plane. Work in

\[
\mathbb F_4=\mathbb F_2[t]/(1+t+t^2)
\]

and weight a shift \((i,j)\) by \(t^{i+2j}\).

The weighted sum of each \(f\)-term vanishes because the three cap weights sum to

\[
1+t+t^2=0.
\]

Each missing midpoint contributes \(t+t^2=1\) across its two opposite shifts. Consequently the number of missing midpoints must be even, a contradiction. \(\square\)

### Lemma 7 — Collinear caps

Suppose \(X\) lies on a line \(L\subset H\), and the number of occupied \(L\)-parallel lines of \(B\) is even. Then (4) is impossible.

**Proof.**

Translate the cap line to a linear subspace \(L\). For a nonzero class \(y\in H/L\), choose a representative fiber of \(B\).

If the fiber at \(y\) is nonempty, take an extreme longitudinal shift so that exactly one point of the shifted cap meets it. At this shift the two caps are on distinct parallel lines. Equation (4) forces the opposite fiber at \(-y\) to be occupied.

Hence all nonzero occupied fibers pair off. Even horizontal line count implies the zero fiber is empty.

Shift along \(L\) by half the distance between the two extreme cap points. The two caps meet in exactly one point, and neither meets \(B\). Their union with \(B\) consequently has odd size. \(\square\)

For completeness, the required horizontal parity can be arranged simultaneously for the remaining collinear caps.

Discard the \(O(D)\) columns having more than \(O(D)\) exceptional neighbors. Choose one remaining collinear six-point column as an anchor if any remain.

For every good partner column, split it into fibers according to absolute slope and translation modulo the anchor's line \(L\). The cross-product identity (1) forces opposite fibers to be simultaneously occupied. To see this, in any nonempty fiber take an extreme longitudinal difference against the anchor triple. Its unique extreme term must cancel with a term of the opposite-sign fiber.

Such a partner therefore contributes an even number of occupied \(L\)-parallel lines.

Also, any collinear six-point good partner has its cap line parallel to \(L\). If the two cap lines were independent, the cross difference map on the two triples would be injective. Cancellation would force the anchor triple to be centrally symmetric, contrary to the exclusion of symmetric columns.

Enlarge \(W\) by the exceptional neighbors of the anchor. This increases \(w\) by \(O(D)\). Every remaining relevant column outside \(H\) contributes evenly in direction \(L\). Hence \(B\) has even horizontal line count, and Lemma 7 applies.

We conclude

\[
s\le3w+O(D).
\tag{5}
\]

---

## 2.6 Final count

Accounting for at least eight points per ordinary column, six per exceptional six-point column, and the exterior points gives

\[
n\ge8d-2s+R-O(D).
\]

Using (3) and (5),

\[
2s\le6w+O(D)\le R+O(D).
\]

Therefore

\[
\boxed{n\ge8d-O(d^{4/5}).}
\]

Together with the construction below, this gives the proposed limit

\[
\boxed{\lim_{d\to\infty}m_d/d=8.}
\]

**Review boundary.** The quotient argument, small-column classification and six-column elimination are the substantive proposed proof. I have not obtained an independent referee check or an end-to-end formal verification of these steps. In particular, the exceptional-column bookkeeping in Section 2.5 deserves scrutiny.

---

# 3. Candidate theorem — A superlinear obstruction for all-even sets

The stronger hyperplane condition provides parity for every lower-dimensional linear image.

Indeed, if \(P\) is any linear map with positive-dimensional target, choose a generic linear functional on its target that separates the finitely many distinct points of \(P(S)\). Its composite with \(P\) proves that \(|P(S)|\) is even.

This permits simultaneous collapse of several coordinate columns.

## Statement

**Theorem B, proposed.** Every finite nonempty all-even set in \(\mathbb R^d\) satisfies

\[
\boxed{|S|>\frac{d^{7/6}}{128}.}
\]

The main content is superlinear growth.

## Proof

Write \(n=|S|\) and \(t=\lceil n/d\rceil\).

Assume for contradiction that

\[
d\ge(64t)^6.
\]

Use the quotient of Section 2.2 with \(T=16t\). Its dimension is at least \(15d/16\).

The exceptional-pair proof gives at most

\[
7t^2d^{3/2}
\]

exceptional pairs. One can use the common-neighbor bound \(40t\) in the two-edge-path calculation, together with the \(3n\) labels charged directly to exterior points.

By Lemmas 1 and 3 and the mixed-basis argument of Lemma 4, fewer than \(d/8\) columns are centrally symmetric under the assumed inequality on \(d\).

Fewer than \(d/8\) columns have cardinality exceeding \(8t\).

Thus there are at least \(d/2\) nonsymmetric columns of cardinality at most \(8t\).

Independently retain each of these columns with probability

\[
p=\frac{64t}{d}.
\]

The expected retained count is at least \(32t\).

The expected number of retained exceptional pairs is at most

\[
7t^2d^{3/2}p^2
=
\frac{28672t^4}{\sqrt d}
<t.
\]

For each difference of projected points with support at least three, select three coordinates of its support. The expected number of these selected triples retained in full is at most

\[
n^2p^3
\le
\frac{262144t^5}{d}
\le t.
\]

Delete a point from every surviving obstruction. Some outcome retains at least \(8t\) columns, every pair good, such that no difference with support at least three is supported on the retained coordinates.

Since the retained columns are pairwise good, at most one has odd cardinality. We may retain at least \(8t\) even columns using the slack in the preceding calculation.

Call this family \(A_1,\dots,A_k\).

For each \(i\), choose a representative \(a_i\in A_i\). Quotient the original space by the span of the differences of these representatives.

The projected coordinate directions are identified with a single new coordinate. The image of each column is represented by the set

\[
A_i a_i^{-1}.
\]

The support exclusions guarantee that every other point remains distinct and cannot collide with one of these images.

Apply this operation to every nonempty subset of the retained columns, with the chosen representatives fixed. Since each column is even and all relevant linear images have even size, every such union has even cardinality.

Inclusion-exclusion modulo two now gives

\[
\left|\bigcap_{i=1}^k A_i a_i^{-1}\right|
\equiv0\pmod2.
\tag{6}
\]

The identity belongs to the intersection.

Fix the first representative. There are at most \(8t-1\) nonidentity elements of \(A_1a_1^{-1}\).

For each of them, assign a different remaining column. A nonidentity affine transformation cannot stabilize any of our columns, because a nonidentity element stabilizing a nonempty finite affine-map set has finite order and must be a reflection. These columns were chosen nonsymmetric.

Therefore, for each assigned element \(g\), choose its column representative \(a_i\) so that

\[
ga_i\notin A_i.
\]

This excludes \(g\) from the intersection.

The intersection is now precisely the singleton identity, contradicting (6).

Thus \(d<(64t)^6\). Since an all-even set necessarily spans and \(n\ge d+1\),

\[
t\le2n/d.
\]

It follows that

\[
d^{1/6}<128n/d,
\]

which establishes the claimed bound. \(\square\)

### Scope

This result does not imply nonexistence in \(\mathbb R^3\). It would establish a quantitative distinction between the two projection-parity problems in growing dimension.

---

# 4. Explicit exact construction for the upper bound

The construction in this section is **prior work**, included to make the asymptotic statement and its computational verification self-contained.

Define

\[
A=\{(0,0),(2,0),(0,2),(-2,-2)\}.
\]

Define \(B\) by the following complete coordinate table.

| \(x\) | Values of \(y\) |
|---:|---|
| -5 | -3 |
| -4 | -5 |
| -3 | -3, -2, -1, 0, 1 |
| -1 | -4, -2, -1, 0, 1, 4 |
| 0 | -3, -1, 1, 3 |
| 1 | -2, 0, 1, 3 |
| 2 | -1, 1, 3, 5 |
| 3 | -2, 0, 3 |
| 4 | 3 |
| 5 | 1 |

Thus \(|A|=4\), \(|B|=30\).

For \(d\ge3\), put

\[
S_d=(B\times\{0\}^{d-2})
\cup
\{(a,\pm e_i):a\in A,\ 1\le i\le d-2\}.
\]

Then

\[
|S_d|=30+8(d-2)=8d+14.
\]

The set spans because \(B\) affinely spans the first two coordinates and opposite caps provide each remaining coordinate direction.

### Proof of line parity

A secant direction has at most two nonzero coordinates outside the first plane.

- With no such coordinate, each cap contributes the same number of occupied lines as its opposite. The middle layer has even line counts, as verified by the certificate.
- With exactly one such coordinate, all collisions are confined to the corresponding 38-point seed. Its loss is even.
- With exactly two such coordinates, a contributing pair has form
  \[
  (a,se_i),\quad(b,te_j).
  \]
  Its parallel partner is
  \[
  (a,-te_j),\quad(b,-se_i).
  \]
  This is an involution without fixed pairs whenever \(a\ne b\). When \(a=b\), the four choices of the common cap point give even multiplicity. No line in these directions has three points.
- All other directions have no collisions.

Therefore every \(S_d\) is line-all-even.

The exact three-dimensional certificate has the following histogram.

| Occupied lines | Number of directions |
|---:|---:|
| 16 | 3 |
| 22 | 3 |
| 28 | 6 |
| 32 | 24 |
| 34 | 25 |
| 36 | 75 |
| **Total** | **136** |

---

# 5. Standalone exact Python verifier

This script uses only Python's standard library. It contains no floating-point arithmetic and no `assert` statements.

It verifies the explicit construction by two independent counts, checks the midpoint parity calculation, exhaustively stress-tests the finite affine-group classification on a specified rational pool, and reproduces the integer bit encoding used in the Lean certificate.

The finite tests do not establish the unrestricted asymptotic proofs.

```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def check(ok):
    if not ok:
        raise RuntimeError("failed certificate")


A = [(0, 0), (2, 0), (0, 2), (-2, -2)]

B = [(x, y) for x, row in [
    (-5, [-3]),
    (-4, [-5]),
    (-3, [-3, -2, -1, 0, 1]),
    (-1, [-4, -2, -1, 0, 1, 4]),
    (0, [-3, -1, 1, 3]),
    (1, [-2, 0, 1, 3]),
    (2, [-1, 1, 3, 5]),
    (3, [-2, 0, 3]),
    (4, [3]),
    (5, [1])
] for y in row]


def points(d):
    return [p + (0,) * (d - 2) for p in B] + [
        p + tuple(s * int(i == j) for j in range(d - 2))
        for i in range(d - 2)
        for s in (-1, 1)
        for p in A
    ]


def direction(p, q):
    v = [x - y for x, y in zip(p, q)]
    g = gcd(*v)
    check(g > 0)
    if next(a for a in v if a) < 0:
        g = -g
    return tuple(a // g for a in v)


def audit(S):
    n = len(S)
    check(n == len(set(S)) and n % 2 == 0)

    # First method: incremental loss.
    loss = Counter()
    for i, p in enumerate(S):
        loss.update({direction(p, q) for q in S[:i]})

    # Second method: exact quotient-line labels.
    for v, t in loss.items():
        j = next(i for i, x in enumerate(v) if x)
        lines = {
            tuple(v[j] * x - p[j] * y for x, y in zip(p, v))
            for p in S
        }
        check(len(lines) == n - t)

    return Counter(n - t for t in loss.values())


for d in range(3, 7):
    S = points(d)
    check(len(S) == 8 * d + 14)
    h = audit(S)
    check(all(k % 2 == 0 for k in h))
    print(d, len(S), sum(h.values()))

    if d == 3:
        check(h == {
            16: 3,
            22: 3,
            28: 6,
            32: 24,
            34: 25,
            36: 75
        })


# Negative control.
bad = points(3)
bad[0] = (17, 19, 23)
check(any(k % 2 for k in audit(bad)))


# F4 additive encoding:
# 0 -> 0, 1 -> 1, t -> 2, 1+t -> 3.
# The two nontrivial cube roots sum to 1.
for mask in range(8):
    value = 0
    for j in range(3):
        if mask >> j & 1:
            value ^= 2 ^ 3
    check(value == mask.bit_count() % 2)

check((1 ^ 2 ^ 3) == 0)


# Independent finite stress test of the affine-group lemma.
def ratio(p, q):
    a, b = p
    c, e = q
    return (F(c, a), F(e - b, a))


pool = list(product((-4, -2, -1, 1, 2, 4), range(3)))

table = {
    (p, q): ratio(p, q)
    for p in pool
    for q in pool
}

for m in (2, 4, 6):
    for C in combinations(pool, m):
        counts = Counter(table[p, q] for p in C for q in C)
        if any(k % 2 for k in counts.values()):
            continue

        a, b = C[0]
        sym = any(
            all((-x, b + e - y) in C for x, y in C)
            for c, e in C if c == -a
        )

        if not sym:
            pos = sorted(y for x, y in C if x > 0)
            neg = sorted(y for x, y in C if x < 0)
            check(m == 6)
            check(len({abs(x) for x, y in C}) == 1)
            check(len(pos) == len(neg) == 3)
            check(len({x - y for x, y in zip(pos, neg)}) == 1)


check(7 * 64**2 < 64**3 and 64**3 < 64**6)


# Same translated data and bit indexing as the Lean check.
middle = [
    (0, 2), (1, 0),
    (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
    (4, 1), (4, 3), (4, 4), (4, 5), (4, 6), (4, 9),
    (5, 2), (5, 4), (5, 6), (5, 8),
    (6, 3), (6, 5), (6, 6), (6, 8),
    (7, 4), (7, 6), (7, 8), (7, 10),
    (8, 3), (8, 5), (8, 8),
    (9, 8), (10, 6)
]

caps = [(5, 5), (7, 5), (5, 7), (3, 3)]

P = [(x, y, 1) for x, y in middle] + [
    (x, y, z) for z in (0, 2) for x, y in caps
]

check(set(P) == {
    (x + 5, y + 5, z + 1) for x, y, z in points(3)
})


def key(p):
    x, y, z = p
    return x + 11 * y + 121 * z


mask = 0

for i, p in enumerate(P):
    row = 0
    for q in P[i + 1:]:
        a, b = sorted([p, q], key=key, reverse=True)
        x, y, z = (j - k for j, k in zip(a, b))
        g = gcd(x, y, z)
        row |= 1 << (
            10 + x // g
            + 21 * (10 + y // g)
            + 441 * (2 + z // g)
        )
    mask ^= row

check(mask == 0)

print("OK")
```

## Actual Cloud execution results

All three commands passed:

```bash
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

The scripts were supplied to the local Python interpreter through standard input because the filesystem was read-only.

Identical output in all three modes:

```text
3 38 136
4 46 241
5 54 372
6 62 529
OK
```

The three columns are dimension, point count and number of distinct unoriented secant directions.

---

# 6. Lean 4.37.1 certificate source

**Verification status:** Lean was unavailable in the Cloud environment. The following source is intended for `Init`-only Lean 4.37.1. I have not compiled it, so I cannot certify compilation or kernel acceptance.

Its scope is the exact 38-point direction-parity certificate and the final arithmetic implication of the proposed lower bound.

It does not formalize the full asymptotic geometry argument.

```lean
import Init

namespace Cloud17

abbrev Point := Nat × Nat × Nat

def middle : List (Nat × Nat) :=
  [(0,2), (1,0),
   (2,2), (2,3), (2,4), (2,5), (2,6),
   (4,1), (4,3), (4,4), (4,5), (4,6), (4,9),
   (5,2), (5,4), (5,6), (5,8),
   (6,3), (6,5), (6,6), (6,8),
   (7,4), (7,6), (7,8), (7,10),
   (8,3), (8,5), (8,8),
   (9,8), (10,6)]

def caps : List (Nat × Nat) :=
  [(5,5), (7,5), (5,7), (3,3)]

def liftLayer (z : Nat) (a : List (Nat × Nat)) :
    List Point :=
  a.map (fun p => (p.1, p.2, z))

def seed : List Point :=
  liftLayer 1 middle ++
  liftLayer 0 caps ++
  liftLayer 2 caps

def pointKey (p : Point) : Nat :=
  p.1 + 11 * p.2.1 + 121 * p.2.2

def absDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

def orientedCode (p q : Point) : Nat :=
  let dx := absDiff p.1 q.1
  let dy := absDiff p.2.1 q.2.1
  let dz := absDiff p.2.2 q.2.2
  let g := Nat.gcd dx (Nat.gcd dy dz)
  let x := (10 * g + p.1 - q.1) / g
  let y := (10 * g + p.2.1 - q.2.1) / g
  let z := (2 * g + p.2.2 - q.2.2) / g
  x + 21 * y + 441 * z

def dirCode (p q : Point) : Nat :=
  if pointKey p < pointKey q then
    orientedCode q p
  else
    orientedCode p q

def rowMask (p : Point) (rest : List Point) : Nat :=
  rest.foldl
    (fun acc q =>
      Nat.lor acc (Nat.shiftLeft 1 (dirCode p q)))
    0

def lossMask : List Point → Nat
  | [] => 0
  | p :: rest =>
    Nat.xor (rowMask p rest) (lossMask rest)

def inBox (p : Point) : Bool :=
  (p.1 ≤ 10) && (p.2.1 ≤ 10) && (p.2.2 ≤ 2)

def seedCertificate : Bool :=
  (seed.length == 38) &&
  (seed.eraseDups.length == 38) &&
  seed.all inBox &&
  (lossMask seed == 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_certificate :
    seedCertificate = true := by
  decide +kernel

theorem count_implication
    (n d s w exterior err : Nat)
    (capacity :
      8 * d + exterior ≤ n + 2 * s + 8 * err)
    (sparse :
      s ≤ 3 * w + err)
    (rank :
      6 * w ≤ exterior + 6 * err) :
    8 * d ≤ n + 16 * err := by
  omega

theorem sampling_constants :
    7 * 64 ^ 2 < 64 ^ 3 ∧
    64 ^ 3 < 64 ^ 6 := by
  decide

theorem construction_count (d : Nat) (hd : 2 ≤ d) :
    30 + 8 * (d - 2) = 8 * d + 14 := by
  omega

end Cloud17
```

### Meaning of the bit certificate

The coordinates have been translated by \((5,5,1)\), preserving all parallelism.

For each point, the bitwise OR records every distinct direction from that point to a later point. A line containing \(k\) points therefore contributes exactly \(k-1\) occurrences of its direction.

XOR across all rows records the parity of each direction's total loss.

The encoding is injective on the oriented primitive direction vectors in the indicated box because their coordinate ranges are bounded by

\[
[-10,10],\quad[-10,10],\quad[-2,2].
\]

The Python verifier independently checks this encoding against the ordinary quotient-line count.

---

# 7. Rejected targets and duplicate prevention

Several repository entries initially appeared suitable but failed the novelty audit.

| Target | Reason excluded |
|---|---|
| Four-colour quadratic polynomial van der Waerden coefficient, arXiv:2611.14913 | [O'Neill, Kirkby and Astra](https://github.com/charlieoneill11/maths-releases/tree/main/quadratic-differences) already report \(C_4=57\) |
| Graffiti.pc 384b | [Formal Conjectures PR 10928](https://github.com/google-deepmind/formal-conjectures/pull/10928) reports a solution |
| Graffiti.pc 392f | [PR 10388](https://github.com/google-deepmind/formal-conjectures/pull/10388) reports a refutation |
| Graffiti.pc 395a | [PR 10613](https://github.com/google-deepmind/formal-conjectures/pull/10613) reports a kernel-verified refutation |
| Graffiti.pc 402 | [PR 10214](https://github.com/google-deepmind/formal-conjectures/pull/10214) reports a refutation |
| Graffiti.pc 389a, floor variant | [PR 10203](https://github.com/google-deepmind/formal-conjectures/pull/10203) reports a refutation |
| Erdős 301 | Still listed as open, but [recent partial results](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-301-density) already establish an upper coefficient \(179/240\) |

I also investigated cyclic four-colour constructions for quadratic polynomial differences and symmetric three-dimensional point configurations. Neither search produced a qualifying new counterexample.

---

# 8. Novelty assessment

Using the following conservative scale:

- **N0** — Previously documented result or reproduction.
- **N1** — Potentially new mathematical contribution, with independent review outstanding.
- **N2** — Verified new resolution or improvement with sufficient prior-art clearance.

| Contribution | Classification |
|---|---|
| 38-point seed | N0 |
| Upper bound \(8d+14\) | N0 |
| Unpaired-point spanning obstruction | N0 |
| Proposed lower bound \(8d-O(d^{4/5})\) | N1 |
| Proposed all-even lower bound \(d^{7/6}/128\) | N1 |
| Exact three-dimensional resolution | None |
| Fully compiled end-to-end Lean proof | None |

**No N2 claim is made.**

The strongest research lead is the proposed sharp asymptotic coefficient eight. If independently validated, it would improve the located asymptotic lower coefficient from \(56/25\) to the optimal value eight. The exact three-dimensional problems and the requested complete Lean verification remain outstanding.