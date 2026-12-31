# Integral spectral geometry, moving-leg shtukas, and a finite-ring KdV model

**The main outcome is an exact constructive bridge, with two important limitations.** Relative-position realizability admits an integral permutation criterion in every rank. Leg fusion requires more information than the modification multisets. A discrete Darboux construction produces a cuspidal spectral algebra whose conductor is exactly the annihilator of a finite-ring Frobenius defect, provided one specifies the integral lift of Frobenius.

I executed the verification program in the cloud container using Python 3.12.14. The complete run passed in under three seconds. All mathematical computations used integers or `fractions.Fraction`.

## 1. Executive verdict

| Result | Verdict | Sharp conclusion |
|---|---|---|
| Conservation of modification weights | **PROVEN** | \(\sum_{h,j}\lambda_{h,j}=0\) |
| Realizability in ranks \(2,3,4\) | **PROVEN** | Exact bounded permutation-walk criterion with at most \(2,6,24\) transitions per state |
| Realizability in arbitrary rank | **PROVEN** | The same criterion works for every \(n\) |
| Majorization as a sufficient criterion | **FALSIFIED** | Three legs, rank two, depth two suffice for failure |
| Ordinary Hall/Littlewood–Richardson support as a sufficient criterion | **FALSIFIED** | Explicit cyclic-module extension gives a false positive |
| Minimal number of legs reaching a prescribed filtration | **PROVEN** | Closed formula with simultaneous amplitude and rank constraints |
| Maximum total positive modification weight | **PROVEN** | \(r\min(n\lfloor m/2\rfloor,\lfloor ms/2\rfloor)\) |
| Relative-position support rank | **PROVEN** | A metric, with exact unrestricted-amplitude geodesics |
| Fusion determined by the three modification multisets | **FALSIFIED** | Identical input and output types can give \(0\) or \(q-1\) realizations |
| Fusion retaining endpoint flags | **PROVEN** | Exact finite Hecke-algebra polynomial formula |
| Projective finite-ring Axiom 6 model | **PROVEN** | Explicit sharp height threshold depending on shortness precision |
| Minimal simultaneous height/shortness failure | **PROVEN** | \(\mathbb Z/8\), precision \(2\), height bound \(2\) |
| Unital algebra-flag Axiom 6 model | **PROVEN** | Exact minimum-height formula and first failure at height increment one |
| Discrete stationary KdV spectral algebra | **PROVEN** | \(R[z^2,z^{2g+1}]\), with \(B^2=L^{2g+1}\) |
| Cusp conductor and Frobenius defect | **PROVEN** | \(\operatorname{Ann}(\operatorname{im}E)=(z^{2g})\) |
| Independence from the choice of Frobenius lift | **FALSIFIED** | Defect ranks \(2\) and \(0\) for two lifts modulo \(9\) |

**Novelty scope.** The arguments use established ingredients from simultaneous flag splitting, finite Hecke algebras, integral lattices, Darboux transformations and numerical semigroup rings. I give self-contained proofs of their combination and the specific sharp formulas below. I have not established research-priority claims. The finite-ring uniqueness theorems concern explicitly defined toy models of Axiom 6. They do not prove the original absolute-shtuka uniqueness conjecture.

---

# Part I. Exact moving-leg geometry

## 2. Simultaneous splitting and the fundamental conservation law

Let \(D\) be an \(n\)-dimensional vector space over any field \(k\).

Write \(\mathbf 0\) for the trivial filtration

\[
\mathbf 0^0=D,\qquad \mathbf 0^j=0\quad(j\ge1).
\]

Define the weight

\[
w(P)=\sum_{i\ge1}\dim P^i.
\]

A depth bound \(r\) means \(P^{r+1}=0\).

### Theorem 1. Simultaneous splitting

For every pair \(P,Q\), there is a basis \(e_1,\ldots,e_n\) and two nonnegative integer vectors \(x,y\) such that

\[
P^i=\langle e_a:x_a\ge i\rangle,
\qquad
Q^j=\langle e_a:y_a\ge j\rangle.
\]

Moreover,

\[
\boxed{\operatorname{pos}(P,Q)=
\{y_1-x_1,\ldots,y_n-x_n\}.}
\]

In particular,

\[
\boxed{\sum\operatorname{pos}(P,Q)=w(Q)-w(P).}
\]

### Proof

Put \(C_{ij}=P^i\cap Q^j\). Choose a complement \(U_{ij}\) of

\[
C_{i+1,j}+C_{i,j+1}
\]

inside \(C_{ij}\).

The intersection of these two summands is \(C_{i+1,j+1}\). Consequently,

\[
\dim U_{ij}
=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}
=m_{ij}.
\]

Descending induction on the indices gives

\[
C_{ij}=\bigoplus_{a\ge i,\ b\ge j}U_{ab}.
\]

Taking bases in the \(U_{ij}\) produces a basis of \(D\). Each basis vector in \(U_{ij}\) has depths \(i,j\).

Its contribution to the relative position is \(j-i\). Its contribution to \(w(P)\) is \(i\), and its contribution to \(w(Q)\) is \(j\). Summing proves both identities. \(\square\)

### Theorem 2. Exact reduction of the shtuka condition

A map satisfying the stated moving-leg condition determines a finite chain

\[
P_0=\mathbf0,\ P_1,\ldots,P_{m-1},\ P_m=\mathbf0
\]

with

\[
\operatorname{pos}(P_{h-1},P_h)=\lambda_h.
\]

Conversely, every such chain defines a map satisfying the moving-leg condition for any choice of increasing positive legs.

### Proof

Pass to logarithmic coordinates. The multiplicative group becomes a dense additive subgroup. Away from the leg locations, the transport equality gives invariance under sufficiently small positive translations from this subgroup.

On a leg-free interval, repeated sufficiently small translations connect points in a dense subgroup orbit while staying inside the interval. Left-local constancy extends equality from this dense orbit to every point of the interval.

Thus the map is constant between consecutive legs. Compact support imposes the trivial filtration at both ends.

For the converse, define

\[
T(\mu)=
\begin{cases}
P_0&\mu\le a_1,\\
P_h&a_h<\mu\le a_{h+1},\\
P_m&\mu>a_m.
\end{cases}
\]

Choose \(\varepsilon>0\) sufficiently small that

\[
(1+\varepsilon)a_h<a_{h+1}
\]

for every adjacent pair.

Then \(\mu/t\) crosses precisely one leg on each prescribed modification interval, and crosses none elsewhere. This is exactly the required condition. \(\square\)

### Corollary 2.1. Conservation and prefix bounds

Every realizable sequence satisfies

\[
\boxed{\sum_{h=1}^m\sum_{a=1}^n\lambda_{h,a}=0.}
\]

More strongly, writing

\[
S_h=\sum_{j=1}^h\sum_a\lambda_{j,a},
\]

we have

\[
\boxed{0\le S_h\le nr,\qquad S_m=0.}
\]

Indeed, \(S_h=w(P_h)\).

These are necessary constraints, but they leave substantial arithmetic information undetected.

---

## 3. Exact realizability in ranks two, three and four

Write \(v^\downarrow\) for decreasing rearrangement.

Let

\[
\mathcal X_{n,r}
=\{x\in\mathbb Z^n:r\ge x_1\ge\cdots\ge x_n\ge0\}.
\]

Its cardinality is

\[
|\mathcal X_{n,r}|=\binom{n+r}{n}.
\]

### Theorem 3. Integral permutation-walk criterion

Initialize

\[
X_0=\{(0,\ldots,0)\}.
\]

Recursively define

\[
\boxed{
X_h=
\left\{
(x+\sigma\lambda_h)^\downarrow:
\begin{array}{l}
x\in X_{h-1},\ \sigma\in S_n,\\
0\le x_i+(\sigma\lambda_h)_i\le r
\end{array}
\right\}.
}
\]

Then the prescribed moving-leg sequence is realizable if and only if

\[
\boxed{(0,\ldots,0)\in X_m.}
\]

Equivalently, there exist permutations \(\sigma_1,\ldots,\sigma_m\) satisfying

\[
0\le \sum_{h=1}^j(\sigma_h\lambda_h)_a\le r
\]

for every \(a,j\), and

\[
\sum_{h=1}^m\sigma_h\lambda_h=0
\]

coordinatewise.

### Proof

Suppose a filtration chain exists. Simultaneously split each adjacent pair by Theorem 1.

Given a labeling of the depth vector at stage \(h-1\), relabel the splitting basis of the next pair so that its first depth vector agrees with that labeling.

The second depth vector is obtained by adding a permutation of \(\lambda_h\). Repeat this procedure through the chain.

This produces the required coordinate walk. The argument does not assume a common splitting basis for all the original filtrations.

Conversely, choose one fixed basis \(e_1,\ldots,e_n\). Given the coordinate walk \(x^{(h)}\), define

\[
P_h^j=\langle e_a:x_a^{(h)}\ge j\rangle.
\]

The relative positions are the specified multisets by Theorem 1. The coordinate bounds ensure validity, and the endpoint equations ensure triviality at both ends. \(\square\)

This provides a complete finite obstruction theory.

| Rank | Maximum permutations per transition | Maximum states |
|---:|---:|---:|
| 2 | 2 | \(\binom{r+2}{2}\) |
| 3 | 6 | \(\binom{r+3}{3}\) |
| 4 | 24 | \(\binom{r+4}{4}\) |

The criterion is field-independent.

If no depth bound is specified, one may use

\[
r=\sum_{h,a}\max(\lambda_{h,a},0),
\]

which bounds every coordinate of any realizable walk.

### 3.1 Rank two in closed arithmetic form

Write \(\lambda_h=(a_h,b_h)\) with \(a_h\ge b_h\). Define

\[
c_h=a_h+b_h,\qquad d_h=a_h-b_h.
\]

Then realizability is equivalent to a choice of signs \(\epsilon_h\in\{-1,1\}\) for which

\[
S_j=\sum_{h\le j}c_h,\qquad
G_j=\sum_{h\le j}\epsilon_hd_h
\]

satisfy

\[
\boxed{
|G_j|\le\min(S_j,2r-S_j),\quad
S_m=G_m=0.
}
\]

Indeed, the two coordinate depths are

\[
\frac{S_j+G_j}{2},\qquad \frac{S_j-G_j}{2}.
\]

Integrality follows automatically because \(c_h\equiv d_h\pmod2\).

The signed gap equation \(G_m=0\) is an exact obstruction invisible to total-weight conservation.

### 3.2 Explicit integral coordinates for ranks three and four

For \(n=3\) or \(4\), track

\[
b_i=x_i-x_n,\qquad 1\le i<n.
\]

Define the finite step set

\[
\mathcal D_n(\lambda)=
\left\{
(\lambda_{\sigma(1)}-\lambda_{\sigma(n)},\ldots,
\lambda_{\sigma(n-1)}-\lambda_{\sigma(n)})
:\sigma\in S_n
\right\}.
\]

At each leg add one element of this set.

Given the cumulative weight \(S\), put

\[
C=S-\sum_{i<n}b_i.
\]

The exact admissibility conditions are

\[
\boxed{
C\equiv0\pmod n,\qquad
0\le C\le nr,\qquad
0\le C+nb_i\le nr.
}
\]

At the endpoint require \(S=0\) and \(b_i=0\).

The proof follows from the reconstruction formulas

\[
x_n=C/n,\qquad x_i=C/n+b_i.
\]

Thus ranks three and four have exact integer tests in dimensions two and three respectively, including all intermediate-depth constraints.

---

## 4. Majorization, Hall support and their sharp limitations

For a vector \(v\), write

\[
K_j(v)=\sum_{i=1}^jv_i^\downarrow.
\]

### Theorem 4. Majorization obstruction

For one transition from depth shape \(x\) to depth shape \(y\) of type \(\lambda\),

\[
\boxed{
(x^\downarrow+\lambda^\uparrow)^\downarrow
\preceq y^\downarrow
\preceq x^\downarrow+\lambda^\downarrow.
}
\]

Here \(\preceq\) means equality of total sums and comparison of all decreasing partial sums.

### Proof

The upper inequality follows because the sum of any \(j\) coordinates of \(x+\sigma\lambda\) is bounded by \(K_j(x)+K_j(\lambda)\).

For the lower inequality, consider two coordinates \(a\ge b\) and two increments \(c\ge d\). The aligned pair

\[
(a+c,b+d)
\]

has the same sum and at least as large a maximum as the crossed pair

\[
(a+d,b+c).
\]

Replacing aligned pairs by crossed pairs therefore weakly decreases every decreasing partial sum. Repeated adjacent interchanges produce the oppositely sorted arrangement. \(\square\)

Hence the ranks in question have respectively one, two and three nontrivial partial-sum inequalities per direction.

### Stronger triangle inequalities

For arbitrary \(P,Q,R\), put

\[
\alpha=\operatorname{pos}(P,Q),\quad
\beta=\operatorname{pos}(Q,R),\quad
\gamma=\operatorname{pos}(P,R).
\]

Then

\[
\boxed{K_j(\gamma)\le K_j(\alpha)+K_j(\beta).}
\]

To prove this, for a \(j\)-dimensional subspace \(U\subset D\) define

\[
w_P(U)=\sum_{i\ge1}\dim(U\cap P^i).
\]

In a splitting basis for \(P,Q\), the weight \(w_P(U)\) equals the minimum sum of \(P\)-depths over nonzero \(j\)-coordinate minors of a basis matrix for \(U\). This follows by row reduction in increasing depth order, selecting the earliest independent columns.

Consequently,

\[
w_Q(U)-w_P(U)\le K_j(\alpha).
\]

Equality is attained by the coordinate subspace corresponding to the \(j\) largest depth differences. Thus

\[
K_j(\alpha)=\max_{\dim U=j}(w_Q(U)-w_P(U)).
\]

Add the two weight differences through \(Q\) and take the maximum to obtain the claimed inequality.

### Counterexample 1. Minimal majorization and Hall false positive

Take \(n=2,r=2,m=3\), with

\[
\boxed{
\lambda_1=(2,0),\qquad
\lambda_2=(1,-1),\qquad
\lambda_3=(0,-2).
}
\]

Conservation holds. The prefix weights are \(2,2,0\).

After the first leg the shape must be \((2,0)\). The last leg forces the preceding shape to be \((2,0)\) as well.

At the middle leg, the only candidate labeled outputs are

\[
(2,0)+(1,-1)=(3,-1),
\]

and

\[
(2,0)+(-1,1)=(1,1).
\]

Neither gives the required shape.

Yet the majorization bounds permit \((2,0)\), since

\[
(1,1)\preceq(2,0)\preceq(3,-1).
\]

The classical module-extension test also permits the relevant shifted shapes.

Add \((1,1)\) to the middle modification and to its proposed output. The resulting extension data are

\[
(2,0)+(2,0)\longrightarrow(3,1).
\]

Over \(k[u]\), take

\[
V=k[u]/u^3\oplus k[u]/u
\]

and the submodule generated by \((u,1)\).

It is cyclic of length two, and the quotient is generated by the image of \((1,0)\), also of length two. Therefore the Hall support is nonempty.

This proves that the ordinary Hall support condition can return a false positive for the filtration problem.

Padding the three original modification types with zeros produces the same obstruction in ranks three and four. The entry \(-1\) must consume the unique coordinate of depth two, after which the required depth-two shape cannot remain.

**Minimality in rank and number of legs.**

* In rank one, the prefix sums completely determine realizability.
* With one leg, the only realizable type is zero.
* With two legs, the two types must be the depth vector of a filtration and its negative.

For depth one, all filtrations are single subspaces. If \(a=\dim P^1\), and a type has \(u\) positive ones and \(v\) negative ones, the exact transition constraints are

\[
v\le a,\qquad u\le n-a,\qquad \dim Q^1=a+u-v.
\]

They follow by choosing an intersection of dimension \(a-v\).

For the analogous bounded lattice-extension problem, all lattices between \(k[[u]]^n\) and \(u^{-1}k[[u]]^n\) correspond exactly to such subspaces by reduction modulo \(k[[u]]^n\). Thus the depth-two Hall failure above is minimal when the same absolute depth bound is imposed on the lattice states.

---

## 5. Exact rank defects and minimal-leg formulas

Define

\[
\rho(P,Q)=\#\{a:\operatorname{pos}(P,Q)_a\ne0\}.
\]

Also define

\[
d_1(P,Q)=\sum_a|\operatorname{pos}(P,Q)_a|,
\qquad
d_\infty(P,Q)=\max_a|\operatorname{pos}(P,Q)_a|.
\]

### Theorem 5. Three metrics

All three quantities are metrics on the space of filtrations.

### Proof for \(d_1\)

By simultaneous splitting,

\[
d_1(P,Q)=
\sum_{j\ge1}
\left(
\dim P^j+\dim Q^j-2\dim(P^j\cap Q^j)
\right).
\]

Each summand is a subspace-distance metric. Its triangle inequality follows from

\[
\dim(U\cap W)\ge
\dim(U\cap V)+\dim(V\cap W)-\dim V.
\]

Summing proves the assertion.

### Proof for \(d_\infty\)

Simultaneous splitting gives the equivalence

\[
d_\infty(P,Q)\le b
\iff
\begin{cases}
P^{j+b}\subseteq Q^j,\\
Q^{j+b}\subseteq P^j
\end{cases}
\quad\text{for all }j\ge0.
\]

Compose these inclusions through an intermediate filtration to obtain the triangle inequality.

### Proof for \(\rho\)

Let \(\mathcal O=k[[u]]\) and associate the lattice

\[
L_P=\sum_{j\ge0}u^{-j}P^j\mathcal O
\subset D\otimes_k k((u)).
\]

In a splitting basis,

\[
L_P=\bigoplus_a u^{-x_a}\mathcal O e_a.
\]

For two lattices \(A,B\), denote by \(\mu(A,B)\) the minimum number of generators of

\[
(A+B)/A.
\]

The splitting description gives

\[
\mu(L_P,L_Q)
=\#\{\operatorname{pos}(P,Q)_a>0\}.
\]

For three lattices \(A,B,C\), the module \((A+C)/A\) is a submodule of \((A+B+C)/A\).

Over a discrete valuation ring, a submodule of a finite torsion module needs at most as many generators as the ambient module. This follows directly by induction on the number of cyclic summands, projecting onto the first cyclic summand and using that its submodules are cyclic.

The exact sequence obtained by inserting \(A+B\) therefore gives

\[
\mu(A,C)\le\mu(A,B)+\mu(B,C).
\]

Adding the reverse-direction inequality proves

\[
\rho(P,R)\le\rho(P,Q)+\rho(Q,R).
\]

Symmetry and definiteness follow immediately from simultaneous splitting. \(\square\)

### Theorem 6. Exact minimum to reach a prescribed shape

Impose the requirements

\[
\rho(P_{h-1},P_h)\le s,\qquad
d_\infty(P_{h-1},P_h)\le b
\]

with \(1\le s\le n\), \(1\le b\le r\).

Let the target filtration have depth vector \(x\). Define

\[
c_a=\left\lceil\frac{x_a}{b}\right\rceil.
\]

The exact minimum number of legs from the trivial filtration is

\[
\boxed{
L(x;b,s)=
\max\left(
\max_a c_a,\,
\left\lceil\frac{\sum_a c_a}{s}\right\rceil
\right).
}
\]

The exact minimum number of legs for a closed excursion visiting this filtration is

\[
\boxed{2L(x;b,s).}
\]

### Proof

In the coordinate walk of Theorem 3, coordinate \(a\) must change on at least \(c_a\) occasions.

Each leg can affect that coordinate once, and can affect at most \(s\) coordinates altogether. This proves both lower bounds.

For sufficiency, split \(x_a\) into \(c_a\) positive chunks of size at most \(b\).

Create \(L=L(x;b,s)\) slots in a circle. Assign the chunks for each coordinate to consecutive slots, continuing around the circle from the previous coordinate.

Since \(c_a\le L\), a coordinate appears at most once in each slot. The total slot occupancy differs by at most one, so each slot contains at most \(s\) chunks.

Performing these increments reaches \(x\) monotonically within the depth bound.

A basis adapted to the prescribed target gives the actual target filtration. Reversing the path supplies the return journey.

Every closed excursion through that filtration contains an incoming and outgoing path, each requiring at least \(L\) legs. \(\square\)

### Corollary 6.1. Exact inverse rank requirement

Given \(L>0\) legs, the required minimum peak rank is

\[
\boxed{
s_{\min}
=
\left\lceil
\frac{\sum_a\lceil x_a/b\rceil}{L}
\right\rceil
}
\]

provided \(L\ge\max_a\lceil x_a/b\rceil\). Otherwise the target is unreachable.

### Corollary 6.2. Arbitrary endpoints

For fixed \(P,Q\), unrestricted amplitude \(b=r\) gives

\[
\boxed{
L_{\min}(P,Q;r,s)=
\left\lceil\frac{\rho(P,Q)}s\right\rceil.
}
\]

The lower bound is the metric inequality. For the upper bound, simultaneously split \(P,Q\) and update at most \(s\) differing coordinates per step.

At unit amplitude the exact answer is

\[
\boxed{
L_{\min}(P,Q;1,s)=
\max\left(
d_\infty(P,Q),\,
\left\lceil d_1(P,Q)/s\right\rceil
\right).
}
\]

The lower bounds follow from the two metrics. The chunk construction in a simultaneous splitting basis proves attainability.

For intermediate amplitude and arbitrary endpoints, changing the splitting basis along a path can improve on the coordinatewise chunk count. The collision example below exhibits precisely this phenomenon.

---

## 6. Sharp maximum variation for a bounded closed shtuka

Define the total positive modification weight

\[
\mathcal V=
\sum_{h=1}^m\sum_a\max(\lambda_{h,a},0).
\]

Conservation implies that the total absolute variation is \(2\mathcal V\).

### Theorem 7. Exact variation capacity

Under depth bound \(r\), rank bound \(s\) per leg and \(m\) available legs,

\[
\boxed{
\mathcal V_{\max}
=
r\min\left(
n\left\lfloor\frac m2\right\rfloor,\,
\left\lfloor\frac{ms}{2}\right\rfloor
\right).
}
\]

Every integer between zero and this maximum is attainable.

### Proof

Consider a coordinate walk and let \(k_a\) be the number of nonzero changes in coordinate \(a\).

Since the coordinate starts and ends at zero, the number of positive runs equals the number of negative runs. Each positive run contributes at most \(r\). Thus its positive variation is bounded by

\[
r\left\lfloor k_a/2\right\rfloor.
\]

We have \(k_a\le m\) and \(\sum k_a\le ms\), giving both upper bounds.

For attainment, let

\[
N=\min(n\lfloor m/2\rfloor,\lfloor ms/2\rfloor).
\]

Distribute \(N\) pairs of changes among the \(n\) coordinates, at most \(\lfloor m/2\rfloor\) pairs per coordinate.

Assign each coordinate's required slots consecutively in the cyclic list \(1,\ldots,m,1,\ldots,m,\ldots\).

No coordinate repeats a slot. Each slot has at most \(s\) assigned changes because the total number is \(2N\le ms\).

Within the assigned slots of a coordinate, ordered chronologically, alternate \(+r,-r\). Every coordinate stays in \([0,r]\) and returns to zero.

For a prescribed smaller variation, use fewer pairs and decrease the amplitude of one pair if necessary. \(\square\)

### Corollary 7.1. Exact minimal leg count for variation \(V>0\)

Put \(N=\lceil V/r\rceil\). Then

\[
\boxed{
m_{\min}=
\max\left(
2\left\lceil N/n\right\rceil,\,
\left\lceil2N/s\right\rceil
\right).
}
\]

This is the exact inverse of the preceding bound.

---

# Part II. Noncommutative leg collision

## 7. Exact fusion with endpoint data

Work over \(\mathbb F_q\).

For fixed endpoint filtrations \(P,R\), define

\[
C_{P,R}^{\alpha,\beta}(q)
=
\#\{Q:\operatorname{pos}(P,Q)=\alpha,\
\operatorname{pos}(Q,R)=\beta\}.
\]

Use the same depth bound \(r\).

### Theorem 8. Exact Hecke-polynomial fusion

Refine the two endpoint filtrations to complete flags, ordering their basis depths decreasingly. Write their depth vectors as \(x,z\), and their complete-flag relative permutation as \(w\).

For a possible middle shape \(y\), define

\[
D(x,y;u)=
\{y_{u(i)}-x_i:1\le i\le n\}.
\]

Use permutation products in path order, so \(uv(i)=v(u(i))\).

Let \(T_u\) denote the complete-flag relative-position adjacency operators. For a simple adjacent transposition \(s\), their multiplication is

\[
T_uT_s=
\begin{cases}
T_{us}&\ell(us)=\ell(u)+1,\\
qT_{us}+(q-1)T_u&\ell(us)=\ell(u)-1.
\end{cases}
\]

Write

\[
H_{u,v}^w(q)=[T_w]T_uT_v.
\]

Then

\[
\boxed{
C_{P,R}^{\alpha,\beta}(q)
=
\sum_{y\in\mathcal X_{n,r}}
\frac{
\displaystyle
\sum_{\substack{u,v\in S_n\\
D(x,y;u)=\alpha\\
D(y,z;v)=\beta}}
H_{u,v}^w(q)
}{
\displaystyle
\prod_{a=0}^r[m_a(y)]_q!
}.
}
\]

Here \(m_a(y)\) is the multiplicity of depth \(a\), and

\[
[j]_q!=\prod_{i=1}^j\frac{q^i-1}{q-1}.
\]

The result is an integer polynomial in \(q\).

### Proof

Fix a complete flag and change exactly its \(i\)-dimensional subspace, keeping the neighboring subspaces fixed.

The choices correspond to lines in a two-dimensional quotient. There are \(q+1\) such lines, of which \(q\) differ from the original choice.

The first endpoint flag induces one distinguished line in this quotient. Choosing that line gives the shorter of the two possible relative permutations. Each of the other \(q\) lines gives the longer one.

Counting possible intermediate flags for a fixed final flag gives the two multiplication cases above.

Every permutation can be reached along a reduced sequence of adjacent transpositions. At each length-increasing step the first rule applies, so multiplication along a reduced word gives \(T_v\). Repeated use of the displayed formulas produces \(H_{u,v}^w(q)\).

This proves the complete-flag counting formula.

For a middle filtration of shape \(y\), independently refine its equal-depth graded pieces. A vector space of dimension \(a\) has

\[
[a]_q!
\]

complete flags, as follows by choosing its first line and then proceeding in the quotient.

Thus each middle filtration is counted exactly

\[
\prod_a[m_a(y)]_q!
\]

times. Division yields the stated formula.

For polynomiality, the numerator is an integer polynomial, and its denominator is monic in \(q\). Perform polynomial division over \(\mathbb Z[q]\). The remainder divided by the denominator is integral for every prime power \(q\), and has absolute value below one for all sufficiently large \(q\). It therefore vanishes identically. \(\square\)

The length-increasing and length-decreasing branches give an exact Bruhat-order computation. The verification program checks every complete-flag structure coefficient in ranks two through four over \(\mathbb F_2\).

---

## 8. Two explicit fusion obstructions

### Counterexample 2. Order-sensitive collision

Take \(n=2,r=2\). Let \(P=\mathbf0\) and let \(R\) have shape \((2,1)\), with its depth-two line \(L\).

Set

\[
\alpha=(1,0),\qquad \beta=(2,0).
\]

Then

\[
\boxed{
C_{P,R}^{\alpha,\beta}(q)=q,\qquad
C_{P,R}^{\beta,\alpha}(q)=1.
}
\]

**Proof.**

For the first ordering, \(Q\) has shape \((1,0)\), determined by a line \(A\).

If \(A=L\), the second modification is \((1,1)\).

If \(A\ne L\), the second modification is \((2,0)\). There are \(q\) lines different from \(L\).

For the reverse ordering, \(Q\) must have shape \((2,0)\). Its depth-two line must be \(L\) to produce the final modification \((1,0)\). There is exactly one choice. \(\square\)

This proves actual noncommutativity of the corresponding transition operators.

### Counterexample 3. Even the support is not determined by the three types

Let

\[
\alpha=\beta=(2,0),\qquad \gamma=(3,1).
\]

Fix \(c\ge1\) and \(r\ge c+3\).

**Configuration A.** Take \(P\) of constant depth \(c\), and \(R\) of shape \((c+3,c+1)\).

The relative position is \(\gamma\). A first modification of type \((2,0)\) produces shape \((c+2,c)\). A second such modification can only produce

\[
(c+4,c)\quad\text{or}\quad(c+2,c+2).
\]

Neither is the required shape. Thus the count is zero.

**Configuration B.** Take \(P\) of shape \((c+1,c)\), with high line \(A\), and \(R\) of shape \((c+3,c+2)\), with high line \(C\ne A\).

Again \(\operatorname{pos}(P,R)=\gamma\).

A middle filtration \(Q\) of shape \((c+2,c+1)\), with high line \(B\) distinct from both \(A,C\), has the desired two modifications.

There are \(q-1\) possible lines \(B\).

The remaining possible first-step shape is \((c+3,c)\), with high line \(A\). Its second modification is \((3,-1)\), so it contributes nothing.

Therefore

\[
\boxed{
C^{(2,0),(2,0)}_{P,R}(q)
=
\begin{cases}
0&\text{in configuration A},\\
q-1&\text{in configuration B}.
\end{cases}
}
\]

Both configurations have the same three relative-position multisets.

This rules out any universal fusion law depending solely on \(\alpha,\beta,\gamma\), even with unlimited room above the filtrations.

It also illustrates the intermediate-amplitude issue from Theorem 6. In configuration B, two rank-one moves of amplitude two realize endpoint differences \((3,1)\). A fixed splitting basis would require

\[
\lceil3/2\rceil+\lceil1/2\rceil=3
\]

rank-one moves.

---

# Part III. Exact finite-ring Axiom 6 models

## 9. A projective lattice-flag model with a sharp height threshold

The original Axiom 6 description does not specify a finite-ring height, an equivalence relation or a precise shortness predicate. These must be chosen before a uniqueness threshold has a mathematical meaning.

The following model uses integral generator height and congruence precision.

Let

\[
R=\mathbb Z/\ell^k\mathbb Z,\qquad k\ge1.
\]

Fix \(d\ge2\), and let \(J\) be the upper shift Jordan matrix of size \(d\).

Take either

\[
A=R[J]\cong R[X]/X^d
\]

or

\[
A=M_d(R).
\]

Set

\[
F=I+J.
\]

In \(R[J]\), use the power basis. In the matrix algebra, use the elementary matrix basis.

### Definition 9.1. Candidate flags

A primitive element \(y\in A\) determines a free rank-one summand

\[
Y=Ry.
\]

Its associated lattice flag is

\[
0\subset \ell^{k-1}Y\subset\cdots\subset\ell Y\subset Y\subset A.
\]

Require \(\operatorname{Ad}(F)Y=Y\).

Two flags are identified precisely when their top summands agree. This identifies generators differing by a unit.

### Definition 9.2. Integral height

Define

\[
\operatorname{ht}(Y)=
\min_{\substack{y\text{ generates }Y\\
\tilde y\text{ integral lift}}}
\|\tilde y\|_\infty.
\]

This is an integer height measuring the size of a primitive integral generator.

### Definition 9.3. Frobenius shortness

For \(0\le s\le k\), impose

\[
\boxed{\ell^{k-s}F\in Y.}
\]

The corresponding shortness tolerance is

\[
\theta=\ell^{-s}.
\]

Larger \(s\) imposes greater precision.

The distinguished flag is

\[
Y_0=RF.
\]

It has height one and satisfies every precision condition.

---

## 10. Sharp uniqueness theorem

### Theorem 9. Exact projective Axiom 6 threshold

Define the first competing height by

\[
C_{\ell,k}(s)=
\begin{cases}
1&s=0,\\
+\infty&s=k,\\
1&0<s<k,\ \ell^s=2,\\
(\ell^s+1)/2&0<s<k,\ \ell\text{ odd},\\
\ell^s/2+1&0<s<k,\ \ell=2,\ s\ge2.
\end{cases}
\]

Then the number of admissible flags of height at most \(H\) obeys

\[
\boxed{
\begin{array}{c|c}
\text{Parameter range}&\text{Number of flags}\\ \hline
H<1&0\\
1\le H<C_{\ell,k}(s)&1\\
H\ge C_{\ell,k}(s),\ s<k&\ge2
\end{array}
}
\]

The unique flag in the middle range is \(RF\).

This holds in both the commutative and full matrix algebras, including the conjugation-stability requirement.

### Proof

For \(1\le s\le k\), shortness is equivalent to

\[
y\equiv uF\pmod{\ell^s}
\]

for some unit \(u\).

Indeed, write

\[
\ell^{k-s}F=ay.
\]

Since some coordinate of \(y\) is a unit, \(a\) must be divisible by \(\ell^{k-s}\). Write \(a=\ell^{k-s}b\) and cancel this power to obtain

\[
F\equiv by\pmod{\ell^s}.
\]

Primitivity of \(F\) forces \(b\) to be a unit. The converse is immediate.

Put \(q=\ell^s\), with \(0<s<k\).

The coordinates of \(F\) are zero or one. At least two coordinates equal one.

Every integral lift of a short generator has the following properties.

* All coordinates supported on \(F\) are congruent modulo \(q\) to one common unit.
* Every other coordinate is divisible by \(q\).

If the off-support coordinates all vanish modulo \(\ell^k\) and the supported coordinates are all equal modulo \(\ell^k\), the line is \(RF\).

Thus a distinct candidate must have either a nonzero off-support coordinate of magnitude at least \(q\), or two supported coordinates differing by a nonzero multiple of \(q\).

The latter alternative requires height at least

\[
\min_{\ell\nmid a}\max(|a|,|a-q|).
\]

For odd \(\ell\), the nearest integers to \(q/2\) are units and the minimum is \((q+1)/2\).

For \(q=2\), the pair \(1,-1\) realizes height one.

For \(q\ge4\) a power of two, the midpoint \(q/2\) is even and forbidden. The nearest odd integers give height \(q/2+1\).

This proves the lower bound.

For attainment choose the minimizing positive \(a\) and put

\[
\boxed{y=aI+(a-q)J.}
\]

It commutes with \(F\), has the required height, and satisfies

\[
y\equiv aF\pmod q.
\]

Because \(q<\ell^k\), its two coefficients are unequal in \(R\), so \(Ry\ne RF\).

Finally, at \(s=0\) the line \(RI\) is a distinct height-one competitor. At \(s=k\), shortness requires \(F\in Y\), which forces \(Y=RF\). \(\square\)

### Minimal simultaneous counterexample

Take

\[
\boxed{R=\mathbb Z/8,\quad s=2,\quad H=2.}
\]

The threshold is \(C_{2,3}(2)=3\). Therefore \(RF\) is the unique admissible flag.

Relax the height by one. The generator

\[
y_1=I-3J
\]

has height three and is congruent to \(F\) modulo four. It gives a distinct flag.

Instead relax precision by one, keeping \(H=2\). Then

\[
y_2=I-J
\]

has height one and is congruent to \(F\) modulo two. This also gives a distinct flag.

\[
\boxed{
\begin{array}{c|c|c}
s&H&\text{Outcome}\\ \hline
2&2&\text{Unique}\\
2&3&\text{Nonunique}\\
1&2&\text{Nonunique}
\end{array}
}
\]

**Minimality.** A simultaneous one-unit failure requires \(0<s<k\) and \(C_{\ell,k}(s)>1\).

The only prime-power ring of cardinality below eight admitting an interior precision is \(\mathbb Z/4\). Its only interior precision gives \(q=2\), with competing height one. There is no nonempty uniqueness window at that precision.

Dimension two for \(R[J]\) is minimal because a free ambient module of rank one has only one primitive projective line.

---

## 11. A second toy model with actual unital algebra flags

The projective model measures integral generator size. A complementary model uses the module length of an order and enforces multiplication closure.

Keep \(R,J,F,A\) as above.

Consider an increasing sequence

\[
Y_1\subseteq\cdots\subseteq Y_t\subseteq A
\]

of unital \(R\)-subalgebras stable under \(\operatorname{Ad}(F)\).

Prescribe nondecreasing shortness precisions

\[
0\le s_1\le\cdots\le s_t\le k
\]

and require

\[
\ell^{k-s_i}F\in Y_i.
\]

Define

\[
\operatorname{ht}_{\rm alg}(Y)=
\sum_{i=1}^t\operatorname{length}_R(Y_i).
\]

Equivalently,

\[
|Y_i|=\ell^{\operatorname{length}_R(Y_i)}.
\]

### Theorem 10. Exact algebra-flag threshold

Put

\[
B_s=R[\ell^{k-s}J]
\]

and

\[
h_d(s)=
\sum_{j=0}^{d-1}\max(k-j(k-s),0).
\]

The unique minimum-height flag is

\[
\boxed{Y_i=B_{s_i}.}
\]

Its height is

\[
\boxed{H_0=\sum_i h_d(s_i).}
\]

Below \(H_0\) there are no admissible flags. At \(H_0\) there is exactly one.

For \(A=M_d(R)\), uniqueness always fails at \(H_0+1\).

For \(A=R[J]\), uniqueness fails at \(H_0+1\) whenever some \(s_i<k\). If every \(s_i=k\), the flag is forced at every feasible height.

### Proof

Since \(Y_i\) is unital, shortness implies

\[
\ell^{k-s_i}J\in Y_i.
\]

Multiplicative closure forces

\[
B_{s_i}\subseteq Y_i.
\]

The required subalgebras are nested and commute with \(F\).

The power basis gives the direct decomposition

\[
B_s=
\bigoplus_{j=0}^{d-1}
\ell^{\min(k,j(k-s))}RJ^j.
\]

The summand with exponent \(a\) has length \(k-a\). This proves the height formula.

Strict inclusion of finite \(R\)-modules increases length by at least one. Hence the minimum flag is unique.

For the first competing height, suppose a stage has \(s<k\). Choose the last such stage. Put

\[
a=\min(k,(d-1)(k-s)).
\]

Then \(a\ge1\), and

\[
B_s'=B_s+\ell^{a-1}RJ^{d-1}
\]

has length exactly one more than \(B_s\).

It is a subalgebra because \(J^{d-1}\) annihilates all positive powers of \(J\), and it commutes with \(F\). It is contained in the next stage if one exists.

This produces the required competing flag.

It remains to handle the matrix algebra when every precision is \(k\). In this case \(B_k=R[J]\).

Let

\[
X=\ell^{k-1}E_{1,d-1},
\]

using one-based matrix indices. Then

\[
JX=0,\qquad XJ=\ell^{k-1}J^{d-1}.
\]

Also \(X^2=0\) for \(d>2\), while \(X^2=\ell^{k-1}X\) for \(d=2\).

Therefore

\[
R[J]+RX
\]

is a subalgebra. The displayed multiplication identities also imply stability under conjugation by \(I+J\) and its inverse.

Since \(X\notin R[J]\) and \(\ell X=0\), this is a length-one extension. Enlarge the final stage by this extension. \(\square\)

For the smallest nontrivial commutative example \(d=2\),

\[
h_2(s)=k+s.
\]

At fixed \(s<k\), the minimum order is \(RI+\ell^{k-s}RJ\). Increasing the permitted height by one admits \(RI+\ell^{k-s-1}RJ\).

Relaxing precision from \(s\ge1\) to \(s-1\) at the original minimum height admits both \(B_{s-1}\) and \(B_s\).

These give exact analogues of the two ways uniqueness can break.

---

# Part IV. A discrete KdV–Frobenius cusp dictionary

## 12. Construction over a finite chain ring

Fix

\[
g\ge1,\qquad p>2g\text{ prime},\qquad k\ge2,
\]

and set

\[
R=\mathbb Z/p^k,\qquad S=\mathbb Z/p^{k-1}.
\]

The restriction \(p>2g\) ensures that all factorials required below are units.

Let

\[
K=R[t]_{\{f:\bar f\ne0\}},
\]

where the denominators are polynomials whose reductions modulo \(p\) are nonzero.

Use the translation automorphism

\[
\tau(f(t))=f(t+1)
\]

and write

\[
\Delta=\tau-1.
\]

In the formal difference-operator ring, multiplication is governed by

\[
\tau a(t)=a(t+1)\tau.
\]

In particular, operator multiplication retains the shift information.

### Falling-factorial jets

For \(0\le j<p\), put

\[
f_j(t)=\binom tj
=\frac{t(t-1)\cdots(t-j+1)}{j!},
\qquad f_{-1}=0.
\]

Pascal's identity gives

\[
\boxed{\Delta f_j=f_{j-1}.}
\]

Define the odd jet space

\[
\boxed{W_g=\langle f_1,f_3,\ldots,f_{2g-1}\rangle_R.}
\]

This free rank-\(g\) module is stable under \(\Delta^2\), and is annihilated by \(\Delta^{2g+1}\).

These two properties will produce the spectral cusp.

---

## 13. The discrete Darboux operator

### Theorem 11. Existence of the singular dressing operator

There exists a unique monic difference operator of order \(g\),

\[
D_g=\Delta^g+d_{g-1}(t)\Delta^{g-1}
+\cdots+d_0(t),
\]

with coefficients in \(K\), annihilating \(W_g\).

Its defining Casoratian

\[
\Phi_g(t)=
\det\left(\Delta^i f_{2j-1}(t)\right)_{
0\le i<g,\ 1\le j\le g}
\]

has degree

\[
h=\frac{g(g+1)}2
\]

and unit leading coefficient.

### Proof

Let \(m_j=2j-1\). Since

\[
\Delta^if_{m_j}=f_{m_j-i},
\]

the maximum determinant degree is

\[
\sum_{j=1}^gm_j-\sum_{i=0}^{g-1}i
=g^2-\frac{g(g-1)}2
=\frac{g(g+1)}2.
\]

Its prospective leading coefficient is

\[
\det\left(\frac{1}{(m_j-i)!}\right)_{i,j},
\]

with entries interpreted as zero when \(m_j<i\).

Extracting \(1/m_j!\) from column \(j\) leaves the determinant of the monic falling-factorial polynomials of degrees \(0,\ldots,g-1\), evaluated at the distinct points \(m_j\).

Elementary row operations turn these polynomials into ordinary powers. Thus the determinant is Vandermonde, giving

\[
\operatorname{lc}(\Phi_g)=
\frac{\prod_{a<b}(m_b-m_a)}
{\prod_jm_j!}.
\]

Every factor is a unit modulo \(p\) because \(p>2g\).

Hence \(\Phi_g\) is invertible in \(K\). The conditions \(D_gf_{2j-1}=0\) form a linear system with this invertible determinant. They determine the coefficients uniquely. \(\square\)

We will also need

\[
\boxed{D_g1\in K^\times.}
\]

To see this, append the column corresponding to \(f_0=1\) and the additional row of order \(g\). The same Vandermonde argument now uses the distinct degrees \(0,1,3,\ldots,2g-1\). Its determinant has unit leading coefficient. By the determinant expression for the monic annihilator, its ratio with \(\Phi_g\), up to sign, is \(D_g1\).

---

## 14. Exact spectral algebra

### Theorem 12. Discrete cuspidal Darboux correspondence

For a polynomial \(a(z)\in R[z]\), there exists a difference operator \(A_a\) satisfying

\[
\boxed{D_ga(\Delta)=A_aD_g}
\]

if and only if

\[
\boxed{a(z)\in R[z^2,z^{2g+1}].}
\]

The map

\[
a\longmapsto A_a
\]

is an injective \(R\)-algebra homomorphism.

In particular, setting

\[
L=A_{z^2},\qquad B=A_{z^{2g+1}},
\]

we obtain

\[
\boxed{
[L,B]=0,\qquad B^2=L^{2g+1}.
}
\]

The generated algebra has the exact presentation

\[
\boxed{
R[L,B]\cong
R[x,y]/(y^2-x^{2g+1}).
}
\]

### Proof

A polynomial belongs to \(R[z^2,z^{2g+1}]\) precisely when all its odd coefficients of degrees less than \(2g\) vanish.

Such a polynomial preserves \(W_g\) under \(z\mapsto\Delta\).

Perform right division by the monic operator \(D_g\) to write

\[
D_ga(\Delta)=A_aD_g+C,
\qquad \operatorname{ord}C<g.
\]

Since \(a(\Delta)\) preserves \(W_g\), the remainder \(C\) annihilates all \(g\) odd jets.

The invertible Casoratian forces \(C=0\).

Conversely, suppose there is a first nonzero forbidden odd coefficient \(a_j\), with \(j<2g\).

Apply the intertwining identity to \(f_j\in W_g\).

All lower even powers of \(\Delta\) send \(f_j\) into \(W_g\). All lower odd coefficients vanish by minimality. Higher powers annihilate \(f_j\).

The identity therefore gives

\[
0=D_ga(\Delta)f_j=a_jD_g1.
\]

Since \(D_g1\) is a unit, this is impossible.

This establishes the equivalence.

Uniqueness of the quotient gives compatibility with addition. Furthermore,

\[
D_ga(\Delta)b(\Delta)=A_aA_bD_g,
\]

proving multiplicativity.

If \(a\ne0\), the highest-order coefficient of \(D_ga(\Delta)\) is the highest nonzero coefficient of \(a\). Thus \(A_a\ne0\), proving injectivity even over the chain ring.

The commuting and spectral identities follow from the corresponding polynomial identities.

Finally every class in

\[
R[x,y]/(y^2-x^{2g+1})
\]

has a unique representative \(U(x)+yV(x)\). Under \(x\mapsto z^2,\ y\mapsto z^{2g+1}\), its two portions have disjoint even and odd exponent supports. Its image can vanish only if both portions vanish. \(\square\)

### Why this is a stationary discrete KdV construction

For precision, define the two-reduced discrete KP, or discrete KdV, dressing model by a formal difference operator

\[
\mathcal Q=D_g\Delta D_g^{-1}.
\]

The inverse exists in the Laurent difference-operator ring of series bounded above in shift order. Its coefficients are obtained successively by matching leading terms, using monicity.

The two-reduction and stationary odd-flow conditions are

\[
(\mathcal Q^2)_-=0,\qquad
[(\mathcal Q^{2g+1})_+,\mathcal Q^2]=0,
\]

where positive and negative parts refer to shift powers.

Theorem 12 gives

\[
\mathcal Q^2=L,\qquad
\mathcal Q^{2g+1}=B.
\]

Both are genuine difference operators, and they commute. Thus this is an exact stationary solution of that specified difference hierarchy.

No continuous limiting argument is required.

### Explicit rational singularity

Write

\[
D_g=\Delta^g+d(t)\Delta^{g-1}+\cdots.
\]

Cramer's rule and the leading determinant calculation give

\[
d(t)=-\frac ht+O(t^{-2}),
\qquad h=\frac{g(g+1)}2.
\]

Here the notation denotes a formal Laurent expansion at infinity.

For completeness, the numerator determinant replaces the row of order \(g-1\) by the row of order \(g\). In the leading-degree calculation this is exactly the derivative of the continuous leading-term Wronskian, because differentiating any earlier row duplicates the next row. Therefore its leading coefficient is \(h\operatorname{lc}(\Phi_g)\).

Write

\[
L=\Delta^2+u(t)\Delta+v(t).
\]

Comparing coefficients of order \(g+1\) in

\[
D_g\Delta^2=LD_g
\]

gives

\[
u(t)=d(t)-d(t+2).
\]

Consequently,

\[
\boxed{u(t)=-2h\,t^{-2}+O(t^{-3}).}
\]

The coefficient \(-2h=-g(g+1)\) is nonzero modulo \(p\). Hence the reduced rational function is nonzero and vanishes at infinity. It must have a finite pole over an algebraic closure.

For \(g=1\), directly,

\[
D_1=\Delta-\frac1t,
\]

and

\[
\boxed{u(t)=-\frac{2}{t(t+2)}.}
\]

This gives an explicit rational singular stationary solution with spectral equation \(y^2=x^3\).

---

# Part V. Exact conductor–Frobenius defect preservation

## 15. The cusp conductor

Let

\[
\mathcal A_R=R[z^2,z^{2g+1}],\qquad
\mathcal B_R=R[z].
\]

Define the conductor relative to this polynomial overring by

\[
\mathfrak c_R=
\{b\in\mathcal B_R:b\mathcal B_R\subseteq\mathcal A_R\}.
\]

This formulation remains meaningful over a ring with nilpotents.

### Theorem 13. Exact conductor and gap module

\[
\boxed{\mathfrak c_R=z^{2g}R[z].}
\]

Moreover,

\[
\boxed{
\mathcal B_R/\mathcal A_R
\cong
\bigoplus_{j=1}^gRz^{2j-1},
}
\]

as \(R\)-modules, and

\[
\boxed{
\mathcal B_R/\mathfrak c_R
\cong R[z]/z^{2g}.
}
\]

The gap rank is \(g\); the conductor colength is \(2g\).

### Proof

All exponents at least \(2g\) occur in the semigroup generated by \(2\) and \(2g+1\).

The missing exponents are exactly

\[
1,3,\ldots,2g-1.
\]

This immediately proves the gap-module formula.

If \(b\) belongs to the conductor, then both \(b\) and \(zb\) belong to \(\mathcal A_R\).

The first condition forces all odd coefficients below \(2g\) to vanish. The second forces all even coefficients below \(2g\) to vanish.

Hence \(z^{2g}\mid b\). The converse is immediate because every exponent at least \(2g\) belongs to the semigroup. \(\square\)

---

## 16. How the Frobenius operator arises

Let

\[
U=\langle f_0,\ldots,f_{p-1}\rangle_R.
\]

Translation acts on this free rank-\(p\) module by

\[
\tau=I+N,\qquad Nf_j=f_{j-1}.
\]

Modulo \(p\), this has a literal arithmetic Frobenius interpretation.

Consider the Artin–Schreier algebra

\[
\mathbb F_p[t]/(t^p-t-1).
\]

There,

\[
t^p=t+1.
\]

For every polynomial with coefficients in \(\mathbb F_p\),

\[
f(t)^p=f(t+1).
\]

Thus translation on degree-\(<p\) representatives is exactly the Frobenius action modulo \(p\).

The integral translation matrix on the falling-factorial jets specifies a particular \(R\)-linear lift.

Starting from the Darboux kernel \(W_g\), define

\[
H_g=R[N]W_g,
\qquad
V_g=\{v\in U:Nv\in H_g\}.
\]

The first space is the smallest translation-stable submodule containing the dressing kernel. The second is its first inverse image under the difference operator.

Since \(f_{2g-1}\in W_g\), repeated application of \(N\) gives

\[
\boxed{
H_g=\langle f_0,\ldots,f_{2g-1}\rangle_R,
\qquad
V_g=\langle f_0,\ldots,f_{2g}\rangle_R.
}
\]

Consequently,

\[
\operatorname{rank}H_g=2g,\qquad
\operatorname{rank}V_g=2g+1.
\]

Let

\[
M=\tau|_{V_g}=I+N.
\]

The matrix size is derived from the Darboux kernel and its first prolongation.

---

## 17. Main bridge theorem

### Theorem 14. Exact conductor–holonomy isomorphism

Let \(\pi(p)\) denote the order of \(M\) modulo \(p\). Then

\[
\boxed{\pi(p)=p.}
\]

Define the normalized Frobenius defect over \(S=\mathbb Z/p^{k-1}\) by

\[
\boxed{E=\frac{M^p-I}{p}.}
\]

Division is performed on entries divisible by \(p\) modulo \(p^k\), producing well-defined classes modulo \(p^{k-1}\).

Then

\[
\boxed{
\operatorname{im}E=H_g\otimes_RS
\cong
\left(S[z]/z^{2g}\right)^\vee.
}
\]

The module action of \(z\) on the image is \(N\).

In particular,

\[
\boxed{
\operatorname{Ann}_{S[z]}(\operatorname{im}E)
=
(z^{2g})
=
\mathfrak c_S.
}
\]

There are also exact identities

\[
\boxed{
\operatorname{rank}_S E=2g,\qquad
\operatorname{rank}_S\ker E=1,
}
\]

and, for every \(a\ge0\),

\[
\boxed{
\operatorname{rank}_S E^a
=\max(2g+1-a,0).
}
\]

### Proof

Since \(N^{2g+1}=0\) and \(2g+1\le p\), the binomial theorem gives

\[
M^p=(I+N)^p\equiv I+N^p=I\pmod p.
\]

The reduction of \(M\) is nonidentity. Since \(p\) is prime, its order is exactly \(p\).

Over the chain ring,

\[
E=
N+\sum_{j=2}^{2g}
\frac{\binom pj}{p}N^j.
\]

All coefficients are integers because \(1\le j<p\).

Factor

\[
E=NU(N),
\qquad
U(N)=I+\sum_{j=2}^{2g}
\frac{\binom pj}{p}N^{j-1}.
\]

The positive-degree part of \(U\) is nilpotent, so \(U\) has inverse given by a finite geometric series.

Furthermore \(U\) commutes with \(N\). Hence

\[
\operatorname{im}E^a=\operatorname{im}N^a,
\qquad
\ker E^a=\ker N^a.
\]

The explicit shift action gives

\[
\operatorname{im}N^a=
\langle f_0,\ldots,f_{2g-a}\rangle_S
\]

when \(a\le2g\), and zero thereafter.

This proves all rank assertions.

Define the pairing

\[
\langle z^i,f_j\rangle=\delta_{ij},
\qquad 0\le i,j<2g.
\]

It is perfect over \(S\), and

\[
\langle z^{i+1},f_j\rangle
=
\langle z^i,Nf_j\rangle.
\]

Thus \(H_g\otimes_RS\) is the \(S[z]\)-dual of \(S[z]/z^{2g}\).

Its annihilator is exactly \((z^{2g})\), since applying any annihilating polynomial to \(f_{2g-1}\) forces every coefficient of degree below \(2g\) to vanish.

Theorem 13 identifies this ideal with the cusp conductor. \(\square\)

This is the central defect-preservation identity of the model.

### Additional gap-space isomorphism

The same pairing gives

\[
\boxed{
W_g\otimes_RS
\cong
(\mathcal B_S/\mathcal A_S)^\vee.
}
\]

There is also a direct defect map

\[
\boxed{
W_g\otimes_RS
\xrightarrow{\;\;E\;\;}
(H_g\otimes_RS)/(W_g\otimes_RS)
}
\]

where the arrow includes projection to the quotient.

This map is an isomorphism.

Indeed,

\[
Ef_{2j-1}=f_{2j-2}
+\text{terms of lower degree}.
\]

Modulo the odd jets, the matrix in the even-jet basis is triangular with diagonal entries one.

Therefore the spectral gap rank is also recovered exactly:

\[
\boxed{
\operatorname{rank}_S
\left(\operatorname{pr}_{H/W}\circ E|_W\right)
=g.
}
\]

---

## 18. Exact chain-ring holonomy laws at every iterate

### Theorem 15. Full iterate defect formula

For any positive integer \(u\), put

\[
a=\min(k,v_p(u)).
\]

Then

\[
\boxed{
\operatorname{im}(M^u-I)=p^aH_g.
}
\]

The exact cardinalities are

\[
\boxed{
|\operatorname{im}(M^u-I)|
=p^{2g(k-a)},
}
\]

and

\[
\boxed{
|\ker(M^u-I)|
=p^{k+2ga}.
}
\]

### Proof

For \(1\le j\le2g<p\),

\[
\binom uj=\frac uj\binom{u-1}{j-1}.
\]

Every \(j\) in this range is invertible modulo \(p^k\). Consequently,

\[
M^u-I
=
uN\left(
I+\sum_{j=2}^{2g}
j^{-1}\binom{u-1}{j-1}N^{j-1}
\right).
\]

The parenthesized factor is unipotent and invertible.

Hence the image is \(uH_g=p^aH_g\).

The module \(H_g\) is free of rank \(2g\). Its scaled image has cardinality \(p^{2g(k-a)}\). Dividing the cardinality of the full free module \(V_g\), namely \(p^{k(2g+1)}\), by the image cardinality proves the kernel formula. \(\square\)

This recovers the conductor colength directly from holonomy kernel growth whenever \(a<k\):

\[
\boxed{
2g=\frac{k(2g+1)-\log_p|\ker(M^u-I)|}{k-a}.
}
\]

The logarithm here denotes the integer exponent of a known power of \(p\). No numerical logarithm is needed.

---

## 19. The minimal lift-dependence obstruction

An essential distinction remains between the chosen translation lift and arbitrary lifts of the same residual Frobenius.

Take

\[
g=1,\qquad p=3,\qquad k=2.
\]

The translation lift is

\[
M=
\begin{pmatrix}
1&1&0\\
0&1&1\\
0&0&1
\end{pmatrix}
\pmod9.
\]

Direct expansion gives

\[
\boxed{
\frac{M^3-I}{3}=
\begin{pmatrix}
0&1&1\\
0&0&1\\
0&0&0
\end{pmatrix}
\pmod3.
}
\]

Its rank is two, exactly the conductor colength of \(y^2=x^3\).

Now take

\[
M'=
\begin{pmatrix}
-2&1&0\\
-3&1&1\\
0&0&1
\end{pmatrix}
\pmod9.
\]

Then

\[
M'\equiv M\pmod3.
\]

Nevertheless,

\[
\boxed{(M')^3=I,\qquad \frac{(M')^3-I}{3}=0.}
\]

To prove this, write \(N'=M'-I\). Its action on the cyclic basis satisfies

\[
(N')^3+3(N')^2+3N'=0.
\]

The relation is verified on the final basis vector, which generates the entire module under \(N'\). Expanding \((I+N')^3\) proves the result.

This is the smallest example in the constructed family since \(g\ge1\), \(p>2g\), and \(k\ge2\).

**Consequence.** No conductor theorem depending only on the residual matrix \(M\bmod p\) can hold for this normalized defect.

The translation lift is part of the bridge. In particular, a genuine finite-order unramified Frobenius lift can have vanishing normalized defect.

---

# Part VI. Closing the three-way bridge

## 20. From the singular spectral curve back to moving-leg geometry

The constructions fit into one explicit chain.

\[
\begin{aligned}
W_g
&\longrightarrow D_g\\
&\longrightarrow R[L,B]\cong R[z^2,z^{2g+1}]\\
&\longrightarrow \mathfrak c_R=(z^{2g})\\
&\longleftrightarrow \operatorname{im}E\\
&\longrightarrow \{\operatorname{im}E^j\}_{j\ge0}.
\end{aligned}
\]

Reduce the defect-power filtration modulo \(p\):

\[
P_g^j=\operatorname{im}(\overline E^j)
\subseteq \mathbb F_p^{2g+1}.
\]

By Theorem 14,

\[
\dim P_g^j=\max(2g+1-j,0).
\]

Therefore its depth vector is exactly

\[
\boxed{x_g=(2g,2g-1,\ldots,1,0).}
\]

This produces a two-leg shtuka with modification multisets

\[
\boxed{\lambda_1=x_g,\qquad\lambda_2=-x_g.}
\]

Its weight and support rank are

\[
\boxed{w(P_g)=g(2g+1),\qquad
\rho(\mathbf0,P_g)=2g.}
\]

Its depth bound is precisely the conductor colength.

Applying Theorem 6 yields the exact minimal number of legs in a closed excursion through the Frobenius defect filtration:

\[
\boxed{
2\max\left(
\left\lceil\frac{2g}{b}\right\rceil,\,
\left\lceil
\frac{\sum_{j=1}^{2g}\lceil j/b\rceil}{s}
\right\rceil
\right).
}
\]

For unit-amplitude rank-one modifications this becomes

\[
\boxed{2g(2g+1).}
\]

Finally, the very same matrix \(F=M=I+N\) belongs to the two Axiom 6 models of Parts III and V, with \(d=2g+1\).

The exact commutative algebra in that model is

\[
R[M]=R[N]\cong R[X]/X^{2g+1}.
\]

Thus the spectral singularity, integral Frobenius lift, height-bounded flags and moving-leg modifications are all defined using the same underlying jet module.

---

# Part VII. Executed exact verification

## 21. Cloud census

The program exhaustively enumerated depth-at-most-two filtrations over \(\mathbb F_2\).

| Rank | Filtrations | Distinct closed three-leg type sequences | Complete flags |
|---:|---:|---:|---:|
| 2 | 12 | 45 | 3 |
| 3 | 66 | 164 | 21 |
| 4 | 513 | 486 | 315 |

For every pair of enumerated filtrations, the relative position was computed directly from the intersection-dimension definition. The resulting set agreed exactly with Theorem 3.

Additional checks included:

- Every complete-flag Hecke coefficient in those three ranks over \(\mathbb F_2\).
- Both fusion counterexamples at \(q=2,3,5,7\).
- Minimal-leg formulas for ranks \(2,3,4\) and depths through three.
- Exact variation spectra for ranks through three and up to seven legs.
- Projective threshold searches in both algebra models.
- Algebra-order exponent enumerations through matrix size five and chain length four.
- Rational Darboux identities for \(g=1,2,3\).
- Frobenius defects for \(p=3,5,7,11,13\), every admissible \(g\), and \(k=2,3,4\).
- The two distinct lifts modulo nine.

The finite computations supplement the general mathematical proofs. They do not substitute finite sampling for universal proof.

## 22. Complete verification program

Save the following as **`verify_cloud2_shtuka_kdv_spectral.py`** and run with `python3 verify_cloud2_shtuka_kdv_spectral.py`.

The script uses Python 3.10 or later, with no external dependencies. The workspace was read-only, so I executed the complete source through Python's standard input and provide it here as requested.

```python
# verify_cloud2_shtuka_kdv_spectral.py
from itertools import product, permutations
from collections import Counter
from math import comb, factorial
from functools import lru_cache

def dec(v):
    return tuple(sorted(v, reverse=True))

def shapes(n, r):
    return [x for x in product(range(r+1), repeat=n) if x == dec(x)]

def successors(x, a, r):
    out = set()
    for b in set(permutations(a)):
        y = dec(i+j for i,j in zip(x,b))
        if 0 <= y[-1] and y[0] <= r:
            out.add(y)
    return out

def possible(legs, r):
    z = (0,)*len(legs[0])
    states = {z}
    for a in legs:
        states = {y for x in states for y in successors(x,a,r)}
    return z in states

# Subspaces of F_2^n encoded by masks of their member vectors.
# Intersection is bitwise AND.
def dim(mask):
    return mask.bit_count().bit_length()-1

def subspaces(n):
    S = {1}
    for d in range(n):
        for u in list(S):
            if dim(u) == d:
                for v in range(1,1 << n):
                    if not (u >> v)&1:
                        S.add(u | sum(1 << (v^i) for i in range(1 << n)
                                      if (u >> i)&1))
    return sorted(S)

# Direct intersection-dimension definition.
def pairs(P,Q):
    d = [[dim(a & b) for b in Q] for a in P]
    for i in range(len(P)-1):
        for j in range(len(Q)-1):
            for _ in range(d[i][j]+d[i+1][j+1]-d[i+1][j]-d[i][j+1]):
                yield i,j

def pos(P,Q):
    return dec(j-i for i,j in pairs(P,Q))

def rel(P,Q):
    return tuple(j for i,j in pairs(P,Q))

# Complete-flag Hecke products in path order.
def swap(u,i):
    return tuple(2*i+1-a if i <= a <= i+1 else a for a in u)

@lru_cache(None)
def word(v):
    for i in range(len(v)-1):
        if v.index(i) > v.index(i+1):
            return word(swap(v,i))+(i,)
    return ()

@lru_cache(None)
def hecke(u,v,q):
    c = Counter({u:1})
    for i in word(v):
        b = Counter()
        for a,t in c.items():
            z = swap(a,i)
            if a.index(i) < a.index(i+1):
                b[z] += t
            else:
                b[z] += q*t
                b[a] += (q-1)*t
        c = b
    return c

def dif(x,y,u):
    return dec(y[j]-x[i] for i,j in enumerate(u))

def fusion(x,z,w,a,b,r,q):
    perms = list(permutations(range(len(x))))
    ans = 0
    for y in shapes(len(x),r):
        U = [u for u in perms if dif(x,y,u)==a]
        V = [v for v in perms if dif(y,z,v)==b]
        count = sum(hecke(u,v,q)[w] for u in U for v in V)
        for m in Counter(y).values():
            for i in range(1,m+1):
                f = (q**i-1)//(q-1)
                assert count%f == 0
                count //= f
        ans += count
    return ans

def flags(n):
    S = subspaces(n)
    D = S[-1]
    F = [(D,a,b,1) for a in S for b in S if a & b == b]
    T = (D,1,1,1)
    X = shapes(n,2)
    shape = {P:pos(T,P) for P in F}
    direct = {(shape[P],pos(P,Q),shape[Q]) for P in F for Q in F}
    assert len(direct)=={2:45,3:164,4:486}[n]
    if n<=3:
        rank = {(P,Q):sum(i!=0 for i in pos(P,Q)) for P in F for Q in F}
        assert all(rank[P,R]<=rank[P,Q]+rank[Q,R]
                   for P,Q,R in product(F,repeat=3))
    A = [tuple(i-2 for i in t) for t in shapes(n,4)]
    test = {(x,a,y) for x in X for a in A for y in successors(x,a,2)}
    assert test == direct
    for x,a,y in test:
        for j in range(1,n+1):
            assert sum(y[:j]) <= sum(x[:j])+sum(a[:j])
    pad = (0,)*(n-2)
    assert not possible([(2,0)+pad,(1,-1)+pad,(-2,0)+pad],2)
    C = [(1,)]
    for d in range(1,n+1):
        C = [P+(a,) for P in C for a in S
             if dim(a)==d and P[-1]&a==P[-1]]
    P = C[0]
    reps = {rel(P,R):R for R in C}
    assert len(reps) == factorial(n)
    for w,R in reps.items():
        actual = Counter((rel(P,Q),rel(Q,R)) for Q in C)
        assert all(actual[u,v]==hecke(u,v,2)[w]
                   for u in reps for v in reps)
    print("n, flags(depth<=2), closed triples, full flags:",
          n,len(F),len(test),len(C))

for n in (2,3,4):
    flags(n)

# Fusion order and fusion-support counterexamples.
e,t = (0,1),(1,0)
for q in (2,3,5,7):
    a,b,c = (1,0),(2,0),(0,0)
    assert fusion(c,(2,1),e,a,b,2,q)==q
    assert fusion(c,(2,1),e,b,a,2,q)==1
    assert fusion((1,1),(4,2),e,b,b,4,q)==0
    assert fusion((2,1),(4,3),t,b,b,4,q)==q-1
    # Cyclic submodule in k[u]/u^3 + k[u]/u, generator (u,1).
    sub = {(0,i,j,i) for i in range(q) for j in range(q)}
    assert len(sub)==q*q
    assert (0,1,0,0) not in sub
    assert (0,0,1,0) in sub

def ceildiv(a,b):
    return (a+b-1)//b

# Minimum-leg theorem, independently computed by dynamic programming.
for n in (2,3,4):
    for r in (1,2,3):
        X = shapes(n,r)
        for s in range(1,n+1):
            for b in range(1,r+1):
                dist = {(0,)*n:0}
                moves = [a for a in shapes(n,b)
                         if 0<sum(i>0 for i in a)<=s]
                for x in sorted(X,key=sum):
                    h = [ceildiv(i,b) for i in x]
                    assert dist[x]==max(max(h),ceildiv(sum(h),s))
                    for a in moves:
                        for y in successors(x,a,r):
                            dist[y] = min(dist.get(y,n*r+1),dist[x]+1)

# Exhaustive positive-variation spectra.
for n in (1,2,3):
    for r in (1,2):
        z = (0,)*n
        X = list(product(range(r+1),repeat=n))
        for s in range(1,n+1):
            scores = {z:{0}}
            for m in range(1,8):
                nxt = {x:set() for x in X}
                for x,V in scores.items():
                    for y in X:
                        if sum(i!=j for i,j in zip(x,y))<=s:
                            gain = sum(max(0,j-i) for i,j in zip(x,y))
                            nxt[y].update(a+gain for a in V)
                scores = nxt
                assert scores[z]==set(range(1+r*min(n*(m//2),m*s//2)))

# Projective uniqueness.
def threshold(p,s):
    q = p**s
    return q//2+1 if q!=2 else 1

def projective(p,k,matrix):
    m = p**k
    F = (1,1,0,1) if matrix else (1,1)
    H = threshold(p,k-1)
    found = [False]*(k+1)
    for v in product(range(-H,H+1),repeat=len(F)):
        h = max(map(abs,v))
        if not any(x%p for x in v):
            continue
        if matrix:
            a,b,c,d = v
            # Ad(I+E12) applied to the matrix v.
            w = (a+c,b+d-a-c,c,d-c)
            j = next(i for i,x in enumerate(v) if x%p)
            if any((x*v[j]-y*w[j])%m for x,y in zip(w,v)):
                continue
        diff = [x-v[0]*f for x,f in zip(v,F)]
        if all(x%m==0 for x in diff):
            continue
        for s in range(k+1):
            if all(x%(p**s)==0 for x in diff):
                assert s<k and h>=threshold(p,s)
                if h==threshold(p,s):
                    found[s]=True
    assert found==[True]*k+[False]

for p,k in [(2,1),(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]:
    for matrix in (False,True):
        projective(p,k,matrix)

# Exponents of diagonal orders in the power basis.
for k in range(1,5):
    for d in range(2,6):
        for s in range(k+1):
            a = tuple(min(k,j*(k-s)) for j in range(d))
            orders = [(0,)+w for w in product(range(k+1),repeat=d-1)
                      if w[0]<=k-s and all(w[i+j+1]<=w[i]+w[j]
                      for i in range(d-1) for j in range(d-2-i))]
            H = sum(k-i for i in a)
            assert [v for v in orders if d*k-sum(v)<=H]==[a]
            if s<k:
                assert a[:-1]+(a[-1]-1,) in orders
print("height tests passed")

# Exact rational Darboux operator and difference-operator composition.
from fractions import Fraction as Q

def det(A):
    if not A:
        return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in A[1:]])
               for j,x in enumerate(A[0]))

@lru_cache(None)
def minors(g,t):
    rows = [[comb(t+i,2*j+1) for j in range(g)] for i in range(g+1)]
    return [(-1)**(g-i)*det(rows[:i]+rows[i+1:]) for i in range(g+1)]

def D(g,t):
    a = minors(g,t)
    return [Q(x,a[-1]) for x in a]

def conv(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j] += u*v
    return c

@lru_cache(None)
def dressed(g,m,t):
    # Right division of D Delta^m by the shifted monic D.
    a = conv(D(g,t),[(-1)**(m-i)*comb(m,i) for i in range(m+1)])
    b = [0]*(m+1)
    for j in reversed(range(m+1)):
        b[j] = a[g+j]
        for i,u in enumerate(D(g,t+j)):
            a[i+j] -= b[j]*u
    assert not any(a)
    return b

def compose(g,ms,t):
    # (a_i tau^i)(b_j tau^j) = a_i(t)b_j(t+i) tau^(i+j).
    a = [1]
    for m in ms:
        c = [0]*(len(a)+m)
        for i,u in enumerate(a):
            for j,v in enumerate(dressed(g,m,t+i)):
                c[i+j] += u*v
        a = c
    return a

for g in (1,2,3):
    m = 2*g+1
    h = g*(g+1)//2
    for t in range(m,m+(m+2)*h+1):
        L = dressed(g,2,t)
        assert L[1]+2==D(g,t)[-2]-D(g,t+2)[-2]!=0
        assert compose(g,[2,m],t)==compose(g,[m,2],t)
        assert compose(g,[m,m],t)==compose(g,[2]*m,t)
    for j in range(1,2*g,2):
        assert sum(x*comb(m+i,j) for i,x in enumerate(D(g,m)))==0
    assert sum(D(g,m))
print("Darboux tests passed")

# Finite-ring matrix operations.
def mul(A,B,m):
    return [[sum(x*y for x,y in zip(a,b))%m for b in zip(*B)] for a in A]

def power(A,j,m):
    d = len(A)
    C = [[int(i==l) for l in range(d)] for i in range(d)]
    for _ in range(j):
        C = mul(C,A,m)
    return C

def defect(M,p,k):
    A = power(M,p,p**k)
    for i,row in enumerate(A):
        row[i] -= 1
        assert all(x%p==0 for x in row)
    return [[x//p%(p**(k-1)) for x in row] for row in A]

for p in (3,5,7,11,13):
    for g in range(1,(p+1)//2):
        d = 2*g+1
        I = range(d)
        M = [[int(j==i or j==i+1) for j in I] for i in I]
        W = set(range(1,d,2))

        # Semigroup stabilizer and conductor tests.
        for a in range(d+2):
            preserves = all(j-a in W for j in W if j>=a)
            assert preserves == (a%2==0 or a>=2*g)
            assert (preserves and (a%2==1 or a+1>=2*g))==(a>=2*g)

        for k in (2,3,4):
            # All-iterate factorization on representative exponents.
            for u in (1,2,p,2*p,p*p):
                A = power(M,u,p**k)
                for i in I:
                    A[i][i] -= 1
                    for j in I:
                        b = j-i
                        v = u*comb(u-1,b-1)*pow(b,-1,p**k) if b>0 else 0
                        assert A[i][j]==v%(p**k)

            E = defect(M,p,k)
            m = p**(k-1)

            # Unit pivots of E^a prove the exact free image rank.
            for a in range(d+1):
                T = power(E,a,m)
                assert all(T[i][j]==int(j-i==a)
                           for i in I for j in I if j-i<=a)

            # The projected odd-to-even defect is unit triangular.
            assert all(E[2*i][2*j+1]==int(i==j)
                       for i in range(g) for j in range(i+1))

            # Minimal lift-dependence witness.
            if p==d==3 and k==2:
                assert E==[[0,1,1],[0,0,1],[0,0,0]]
                assert defect([[-2,1,0],[-3,1,1],[0,0,1]],3,2)==[[0]*3]*3

print("conductor and lift tests passed")

# Matrix order extension at full precision.
for d in (2,3,4,5):
    for k in (1,2,3):
        m = 2**k
        J = [[int(j==i+1) for j in range(d)] for i in range(d)]
        X = [[(m//2)*int(i==0 and j==d-2)
              for j in range(d)] for i in range(d)]
        assert not any(map(any,mul(J,X,m)))
        assert mul(X,J,m)==[[(m//2)*v for v in row]
                            for row in power(J,d-1,m)]
        assert mul(X,X,m)==[[(m//2)*int(d==2)*v%m
                             for v in row] for row in X]
print("all exact checks passed")
```

### Observed cloud output

```text
n, flags(depth<=2), closed triples, full flags: 2 12 45 3
n, flags(depth<=2), closed triples, full flags: 3 66 164 21
n, flags(depth<=2), closed triples, full flags: 4 513 486 315
height tests passed
Darboux tests passed
conductor and lift tests passed
all exact checks passed
```

---

## Final mathematical conclusion

The strongest identity obtained in this model is

\[
\boxed{
\begin{aligned}
\mathfrak c_S
&=\operatorname{Ann}_{S[z]}
\left(\operatorname{im}\frac{M^p-I}{p}\right)\\
&=(z^{2g}),\\[2mm]
\operatorname{rank}_S\frac{M^p-I}{p}
&=2g\\
&=\operatorname{rank}_S(\mathcal B_S/\mathfrak c_S)\\
&=\rho(\mathbf0,P_g)\\
&=\operatorname{depth}(P_g).
\end{aligned}
}
\]

The spectral conductor colength, Frobenius defect rank, moving-leg support rank and filtration depth coincide exactly.

The two counterexamples delimit the result. Relative-position multisets discard endpoint information needed for fusion, and residual Frobenius discards integral information needed for the conductor. Retaining those data gives a fully explicit, computable finite-ring spectral geometry.