# RECORD BROKEN — exact rational candidate

I obtained a strictly improved folded-seam construction, with a new choice of chart parameters and an independently generated rational spline certificate.

\[
\boxed{\rho_{\rm new}=\frac{580733}{1000000}=0.580733}
\]

The resulting bound is

\[
\boxed{
C_{4c}\le
\sqrt{8\log_2\!\left(\frac{1000000}{580733}\right)}
<2.50448090870<2.5045.
}
\]

This beats both the supplied rational benchmark and your requested \(2.5048\) threshold.

**Research status:** This is a computer-assisted mathematical result presented for independent review. I verified the arithmetic in the cloud environment and cross-checked the integral using two different exact integration methods. The geometric argument below is a mathematical proof in prose. I have not obtained external peer review or end-to-end formal verification.

## 1. Executive verdict

| Quantity | December 31 benchmark | New construction |
|---|---:|---:|
| Exact rate | \(3629/6250\) | **\(580733/10^6\)** |
| Decimal rate | 0.580640 | **0.580733** |
| Limiting binary coefficient | 2.5048499084… | **2.5044809086…** |
| Certified upper bound | 2.5049 | **2.504481** |
| Ordinary certificate intervals | 3,525 | 1,168 |
| Folded integration polygons | 26 | 22 |

The improvement in rate is exactly

\[
\frac{580733}{10^6}-\frac{3629}{6250}
=\boxed{\frac{93}{10^6}}.
\]

### Executed verification results

| Check | Result |
|---|---:|
| Ordinary integral inequality minimum certified slack | \(>1.79388\cdot10^{-7}\) |
| Enlarged-row integral inequality slack | \(>1.178009\cdot10^{-6}\) |
| Independent integration comparison | Exact equality |
| Integer exponent comparison | Passed |
| One-block exhaustive test | Passed |
| Two-block exhaustive test | Passed |
| Standalone verifier runtime in cloud | Approximately 2.4 seconds |

The runtime measurement is incidental. Every mathematical certificate uses integer or rational arithmetic.

---

# 2. Reconstruction of the original mechanism

I located the actual sources behind the benchmark.

- [Tao's optimization constant 4c](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md)
- [Donahue's folded-seam construction, release v1.0.1](https://github.com/0thernes/erdos142-folded-seam-25049/releases/tag/v1.0.1)
- [Original mathematical statement](https://github.com/0thernes/erdos142-folded-seam-25049/blob/v1.0.1/STATEMENT.md)
- [Original exact integration certificate](https://github.com/0thernes/erdos142-folded-seam-25049/tree/v1.0.1/exact)

I retrieved and inspected the accompanying mathematical preprint and discrete appendix, and reproduced the original rational certificate.

Two corrections to the premise are important.

### The original coefficient

Exact rational logarithm bounds give

\[
2.50484990840
<
\sqrt{8\log_2(6250/3629)}
<
2.50484990842.
\]

The quoted value \(2.504880\ldots\) is inaccurate.

### Why 6250 appears

The denominator does not encode a five-coordinate base-five construction. It comes from reducing the selected rational subsolution rate

\[
0.580640=\frac{580640}{10^6}=\frac{3629}{6250}.
\]

The underlying mechanism is a recursive construction on a torus, with signed affine transformations of unread coordinates, a two-sheet fold, and a positive integral-operator subsolution.

This distinction opens a productive search direction. The geometric parameters and the positive subsolution can be optimized together.

---

# 3. The improved construction

All terminating decimals in what follows denote exact rationals.

## 3.1 Parameter changes

I retained the basic folded-seam architecture and searched different slopes, seam widths, continuation intervals, and clipping functions.

| Parameter | Original | New |
|---|---:|---:|
| \(b\) | \(19/16\) | \(61/50\) |
| \(g\) | \(-1/6\) | \(-163/1000\) |
| \(j\) | .095 | .120 |
| \(H\) | .195 | .234 |
| \(d_1\) | .014 | .014 |
| \(d_2\) | .004 | .006 |
| \(a\) | −.293 | −.300 |
| \(a'\) | −.257 | −.250 |
| \(k\) | 2 | \(19/10\) |
| Activation \(p_*\) | \(1016/2375\) | \(128/305\) |
| Sheet cutoff \(P_*\) | \(253/360\) | \(347/500\) |
| Certified rate | .580640 | **.580733** |

The new cutoff has an additional simplifying property. It lies strictly below the upper angular boundary throughout the whole fold.

Define

\[
\begin{aligned}
A&=-g/6,& B&=1/2-b/6,\\
L_0&=1-2(B-A),& c_0&=3/2-2B,\\
x_0&=2/3-2(A+j)-L_0,\\
\kappa&=2/3-x_0-c_0,\\
\beta_1&=(1/2-\kappa)/2,&
\beta_{i+1}&=\kappa\beta_i.
\end{aligned}
\]

The resulting constants are

\[
A=\frac{163}{6000},\quad
B=\frac{89}{300},\quad
L_0=\frac{461}{1000},\quad
c_0=\frac{68}{75},
\]

\[
x_0=-\frac{133}{1500},\qquad
\kappa=-\frac{227}{1500},\qquad
\beta_1=\frac{977}{3000}.
\]

We work on \(\mathbb T=\mathbb R/\mathbb Z\), with normalized Haar measure.

All displayed phase intervals use their indicated real representatives. Branch boundaries may be discarded, since they have measure zero.

## 3.2 Ordinary rows

The state belongs to

\[
I=[-11/20,1].
\]

Define

\[
m(p)=\max\left\{\frac{gp}{2},
             \min\left(\frac{bp}{2}-\frac14,0\right)\right\},
\]

\[
C(p)=\min\left\{\frac12+\frac{bp}{2},\frac34\right\}.
\]

An ordinary row accepts a phase

\[
q\in(m(p),C(p)).
\]

It records \(q\). Its two branches have state updates

\[
Z_L(q)=2q-\frac13,\qquad
Z_H(q)=\frac83-4q.
\]

The branch is \(L\) below \(m(p)+1/2\) and \(H\) above it.

After consuming this coordinate, transform every unread coordinate \(W_i\) by

\[
W_i\longmapsto
\sigma W_i+\frac12\mathbf1_H+\beta_i Z(q)
\pmod1,
\tag{1}
\]

where \(\sigma_L=1\) and \(\sigma_H=-2\).

A forced ordinary row may have a prescribed common floor and a prescribed cap. Its threshold is the prescribed floor plus \(1/2\).

## 3.3 Timing and enlarged rows

Start a block with state \(p=1\).

- With one coordinate remaining, accept precisely \(q\in(.08,.12)\).
- With two or three coordinates remaining, use ordinary rows.
- With at least four remaining, enlarge precisely when \(p\ge p_*\), where

\[
p_*=\max\left\{\frac{1/2+2d_2}{b},-\frac{2d_1}{g}\right\}
=\frac{128}{305}.
\]

The enlarged row accepts

\[
q\in(-.014,.756).
\]

Its four pieces are as follows.

| Interval | Action |
|---|---|
| \((-.014,.486)\) | Direct \(L\) |
| \((.486,.526)\) | Folded seam |
| \((.526,.736)\) | Ordinary \(H\) |
| \((.736,.756)\) | Restricted \(H\) |

The direct and ordinary high pieces use (1).

For restricted \(H\), write \(q=.75+h'\). Apply the high update, then require a forced direct low row

\[
t\in(j-2gh',H-2bh').
\]

Apply (1) at that second row and resume normal selection.

## 3.4 The folded seam

Write \(q=.5+r\), where

\[
-.014<r<.026.
\]

Define

\[
L=L_0-2(b-g)r,\qquad
U=\frac{1+L}{2},\qquad
c_r=c_0-2br.
\]

The new sheet cutoff is

\[
P_*=2L_0-2(H-j)=\frac{347}{500}.
\]

Let \(w\) be the next unread phase and let \(W_i\) denote those after \(w\).

The two virtual updates are

\[
\theta=w+\beta_1(2/3+2r),
\]

\[
\phi=-2w+\frac12+\beta_1(2/3-4r).
\]

In particular,

\[
\phi\equiv\frac12-2\theta+2\beta_1\pmod1.
\]

Record

\[
u=(c_r-\phi)\bmod1,\qquad 0<u<U.
\]

There are two preimages, distinguished by \(e\in\{0,1\}\), satisfying

\[
\theta\equiv B-2A-j+br+\frac u2+\frac e2\pmod1.
\]

Keep sheet zero throughout and sheet one only for \(u<P_*\).

Define the two raw continuation states

\[
X=x_0+u+2br,\qquad
Y_v=2(c_r-u)-\frac13.
\]

### Low fold \(u<L\)

Set

\[
X_0=\min(a+ku,X),\qquad X_1=a'+ku.
\]

Use the common floor

\[
M=\max\{m(X_0),m(X_1)\}.
\]

On sheet \(e\), force an ordinary third row with floor \(M\) and cap \(C(X_e)\). Its input tail is

\[
W_i+\beta_{i+1}(2/3+2r)+\beta_iX.
\tag{2}
\]

### High fold \(L<u<U\)

Set

\[
Y=\min\{-a-a'-k(2u-1),Y_v\}.
\]

Force an ordinary third row with floor \(m(Y)\) and cap \(C(Y)\), using the tail

\[
-2W_i+\frac12+\beta_{i+1}(2/3-4r)+\beta_iY_v.
\tag{3}
\]

The third row uses its actual branch in (1), resets the state, and resumes normal selection.

The distinction between raw and clipped states is essential. Raw states determine the affine changes of later coordinates. Clipped states determine admissibility.

---

# 4. Proof of carry exclusion

## Lemma 1 — range and admissibility

All ordinary and forced states remain in \(I\). Ordinary row widths exceed \(1/10\).

Indeed, on \(I\),

\[
-.03<m(p)\le .044825,\qquad C(p)\ge .1645.
\]

The extrema follow by checking the linear pieces of \(m,C\). The resulting ranges of \(Z_L,Z_H\) lie in \(I\).

The enlarged row satisfies

\[
-d_1\ge gp/2,\qquad
.75+d_2\le .5+bp/2
\]

whenever \(p\ge p_*\).

On the fold,

\[
.389084\le L\le .499724,
\]

\[
.694542\le U\le .749862.
\]

Consequently,

\[
0<L<1/2<P_*<U<3/4.
\]

The clipped low states lie in \([-.30,.700)\), and the high states lie in \((-.400,.575)\).

For restricted rows,

\[
A-2gh'<j-2gh'<H-2bh'<B-2bh'<1/2.
\]

Thus they are legitimate direct low rows with the effective state \(-1/3-4h'\).

These assertions use only affine endpoint comparisons. The verifier also checks the fold-switch and continuation inequalities.

## Lemma 2 — signed obstruction

Suppose three accepted continuations of equal remaining length have effective states \(p_1,p_2,p_3\) satisfying

\[
p_1+p_2+p_3\le0.
\]

Suppose also that their corresponding unread inputs have ordinary sum \(1/2\) modulo one in every coordinate.

This is impossible.

**Proof.** Let the current floors and caps be \(M_i,C_i\). All permitted rows have

\[
M_i\ge gp_i/2,\qquad C_i\le1/2+bp_i/2.
\]

As \(g<0<b\),

\[
\sum M_i\ge0,\qquad \sum C_i\le3/2.
\]

The real sum of accepted phases therefore lies strictly between \(0\) and \(3/2\). Its congruence forces it to equal \(1/2\).

Each phase is below its own floor plus \(1/2\), because the other two exceed their floors.

Hence all three use direct low branches. Their new states have sum

\[
2\sum q_i-1=0.
\]

Equation (1) preserves the unread sum \(1/2\) modulo one.

Iterating reaches the terminal row, where three phases in \((.08,.12)\) have sum in \((.24,.36)\), a contradiction. \(\square\)

## Lemma 3 — ordinary negative carries are impossible

Denote the endpoint, midpoint, endpoint by subscripts \(1,2,3\).

Suppose the current input tails form a torus AP and the three rows have the same floor \(M\), with caps at most \(M+3/4\).

If

\[
q_1+q_3-2q_2=-1,
\]

then in coordinates measured from \(M\), the endpoints sum to less than \(1/2\), and the midpoint exceeds \(1/2\).

The branch pattern must be \(L,H,L\).

But

\[
Z_L(q_1)+Z_H(q_2)+Z_L(q_3)
=2(q_1+q_3-2q_2)+2=0.
\]

Equation (1) changes the unread AP into a triple whose ordinary sum is \(1/2\) modulo one.

Lemma 2 gives a contradiction.

This applies equally to a forced third row with unequal caps, since the low-fold floor is common and

\[
C(X_e)\le m(X_e)+3/4\le M+3/4.
\]

## Lemma 4 — enlarged-row negative carries are impossible

A negative carry requires

\[
q_1+q_3=2q_2-1.
\]

The enlarged intervals give the following exhaustive classification.

- A direct midpoint is impossible, since the endpoint sum exceeds \(-.028\).
- A seam midpoint forces two direct endpoints, since the endpoint sum is less than .052.
- An ordinary high midpoint forces two direct endpoints, since the endpoint sum is less than .472.
- A restricted midpoint permits two direct endpoints or one seam and one direct endpoint, since the endpoint sum is less than .512.

The two-direct cases with ordinary or restricted high midpoint follow from Lemma 3's state calculation and Lemma 2. The restricted continuation satisfies the necessary bounds.

Two mixed cases remain.

### Case A — seam midpoint

Let the direct endpoints be \(s_1,s_3\). Then

\[
s_1+s_3=2r,\qquad -.014<s_i<.066<1/6.
\]

Their next states are negative, so their next rows are ordinary and entirely low. Let their next phases be

\[
t_i\in(A+gs_i,B+bs_i).
\]

Applying virtual \(H\) to the seam midpoint gives

\[
t_1+t_3+\phi\equiv1/2\pmod1.
\]

Thus

\[
u\equiv c_r-1/2+t_1+t_3\pmod1.
\]

The endpoint inequalities give

\[
L<c_r-1/2+t_1+t_3<1.
\]

Therefore \(u>L\), and the actual fold is high.

Moreover,

\[
t_1+t_3+c_r-u=1/2,
\]

so

\[
Z_L(t_1)+Z_L(t_3)+Y_v=0.
\]

The clipped state satisfies \(Y\le Y_v\). The virtual parent raw states also sum to zero. Substituting into (1) and (3) produces ordinary sum \(1/2\) in every remaining coordinate.

Lemma 2 excludes the continuation.

### Case B — seam endpoint

Let the other endpoint be \(s\) and the midpoint be \(.75+h'\).

Then

\[
s+r=2h'.
\]

Their next phases obey

\[
t_s\in(A+gs,B+bs),
\quad
t_h\in(j-2gh',H-2bh').
\]

The virtual low seam phase satisfies

\[
\theta_e\equiv D_0=1/2-t_s-t_h\pmod1,
\]

where

\[
1/2-B-H+br<D_0<1/2-A-j+gr.
\]

Put

\[
\theta_0=B-2A-j+br+u/2.
\]

The parameter ranges give \(0<\theta_0<.6\) and \(-.1<D_0<.4\).

The only possible lifts are therefore

\[
D_0=\theta_0
\quad\text{or}\quad
D_0=\theta_0-1/2.
\]

The first requires \(u<L\). The second requires \(u>P_*\), which excludes sheet one.

Consequently the seam endpoint is low, on sheet zero, and

\[
X=Z_L(\theta_0).
\]

The second raw states sum to zero. Since \(X_0\le X\), equations (1) and (2) imply the signed obstruction of Lemma 2.

This completes the enlarged-row argument. \(\square\)

## Lemma 5 — negative angular carries are impossible

Suppose all earlier recorded phases agree. In particular, \(r\) is common.

If

\[
u_1+u_3-2u_2=-1,
\]

then

\[
u_1+u_3<2U-1=L,\qquad u_2>1/2.
\]

The endpoint folds are low and the middle fold is high.

Using the congruence for \(\theta_e\) and the AP relation, reduction modulo two gives

\[
e_1+e_3=1.
\]

Therefore the sum of effective states is at most

\[
a+a'+k(u_1+u_3)-a-a'-k(2u_2-1)=0.
\]

The raw states instead have sum

\[
2x_0+2c_0-\frac43=-2\kappa.
\]

The two low parent states and high parent state have sum \(2\). Consequently the entire shear contribution in every remaining coordinate cancels:

\[
2\beta_{i+1}-2\kappa\beta_i=0.
\]

The remaining input sum is \(1/2\) modulo one. Lemma 2 excludes the triple. \(\square\)

Together, Lemmas 3–5 exclude every possible negative first carry, including mixed seams.

---

# 5. Turning the carry restriction into a quantitative height

This step is necessary because agreement of folded outputs does not imply agreement of physical inputs.

Fix a finite block length \(s\). Partition its accepted region into finitely many affine pieces according to branch choices, integer wraps, and clipping choices.

Trim each piece to a compact subset, with arbitrarily small total loss of measure.

Write \(K\) for the resulting accepted subset of \(\mathbb T^s\), and

\[
q(x)=(q_1(x),\ldots,q_s(x))
\]

for the recorded phases.

On each piece,

\[
q(x)=Ax+t,
\]

where \(A\) is triangular and its diagonal entries are signed powers of two.

### Synchronization

For a torus AP with all earlier outputs equal, the current input tails remain in AP modulo one.

This follows inductively from the construction.

- Equal ordinary outputs have the same branch and state update.
- Equal enlarged outputs select the same interval.
- Equal seam outputs determine the same \(r\).
- Equal angular outputs may have different sheets, but (2) and (3) use sheet-independent raw translations.
- The next forced row has a common threshold even when the caps differ.
- Equal forced-row outputs reset to the same ordinary state.

Thus, whenever the preceding outputs agree, the current affine linear row is identical across the triple.

Choose

\[
\psi(q)=(q+1/8)^2.
\]

For a recorded phase defect

\[
e=q_1+q_3-2q_2,
\]

one has

\[
\Delta\psi
=\frac{(q_1-q_3)^2}{2}
+2e(q_2+1/8)+\frac{e^2}{2}.
\]

At a synchronized prefix, \(e\) is an integer in \(\{-1,0,1\}\). The preceding lemmas exclude \(-1\). Since \(q_2+1/8>0\), the defect is nonnegative and vanishes precisely at equality of the three phases.

### Compactness argument

Fix three affine pieces and the physical integer wrap vector \(v=x+z-2y\). The corresponding AP locus \(S\) is compact.

Let \(E_i\subseteq S\) be the subset on which the first \(i\) recorded phases agree across the triple.

If \(E_{i-1}\ne\varnothing\), synchronization at one point of this set proves that the three affine linear rows at coordinate \(i\) agree.

Hence the real defect at that coordinate is constant over the entire stratum \(S\). It is the same nonnegative integer obtained at the synchronized point.

If \(E_i\) is the first empty equality set, the sum of the first \(i\) defects of \(\psi\) has a strictly positive minimum on \(S\).

There are only finitely many strata. The remaining defects are bounded. We can therefore choose one sufficiently small \(\varepsilon>0\) such that

\[
F(x)=\sum_{i=1}^s\varepsilon^{i-1}\psi(q_i(x))
\]

has strictly positive defect on every stratum whose final equality set is empty.

On the remaining strata, every real phase defect vanishes identically, so

\[
\Delta F\ge
\frac{\varepsilon^{s-1}}2
\sum_{i=1}^s(q_i(x)-q_i(z))^2.
\tag{4}
\]

This proves the required uniform height property for each fixed block.

---

# 6. Exact volume certificate

For a function \(P:I\to[0,1]\), define

\[
\begin{aligned}
\mathcal D(M,C;P)
={}&\int_M^{\min(C,M+1/2)}P(Z_L(t))\,dt\\
&+\int_{M+1/2}^{C}P(Z_H(t))\,dt,
\end{aligned}
\]

where an empty interval contributes zero.

The ordinary operator is

\[
(\mathcal TP)(p)=\mathcal D(m(p),C(p);P).
\]

Let

\[
\lambda=\frac{580733}{10^6}.
\]

The enlarged return operator is

\[
\begin{aligned}
\mathcal M_\lambda P={}&
\int_{-.014}^{.486}P(Z_L(q))\,dq\\
&+\int_{.526}^{.736}P(Z_H(q))\,dq\\
&+\frac1\lambda\int_{-.014}^{.006}
\int_{j-2gh'}^{H-2bh'}P(Z_L(t))\,dt\,dh'\\
&+\frac1{2\lambda^2}\int_{-.014}^{.026}
\left[
\int_0^L\sum_{e=0}^1\mathcal D(M,C(X_e);P)\,du\right.\\
&\hspace{37mm}\left.
+\int_L^U(1+\mathbf1_{u<P_*})(\mathcal TP)(Y)\,du
\right]dr.
\end{aligned}
\tag{5}
\]

Every consumption of one additional coordinate introduces one factor of \(\lambda^{-1}\). Each angular sheet has Jacobian \(1/2\).

The transformations on the remaining torus coordinates preserve Haar measure, so (5) gives the correct recursive volume integral.

## 6.1 The rational spline

The verifier generates a nondecreasing, positive piecewise-linear function \(P\) with 1,168 ordinary intervals.

Its knots are

\[
\left\{\frac i{1200}:-.55\le\frac i{1200}\le p_*\right\}
\]

augmented with

\[
p_*,\quad
J=\frac1{2(b-g)},\quad D=\frac1{2b},
\quad\frac{p_*-2/3}{b},
\quad\frac{2/3-p_*}{2b}.
\]

It uses ordinates with denominator \(10^{13}\).

At the activation point, the spline jumps from its left limit to \(1\), remaining \(1\) thereafter.

The integer iteration only proposes the witness. Every required inequality is independently re-evaluated using exact fractions.

## 6.2 Ordinary inequality

Put

\[
\Phi(t)=\int_{-.55}^tP(v)\,dv.
\]

Define

\[
R(t)=
\begin{cases}
\Phi(2/3+bt)/2,&t<0,\\
[3\Phi(2/3)-\Phi(2/3-2bt)]/4,&0\le t\le D,\\
[3\Phi(2/3)-\Phi(-1/3)]/4,&t>D,
\end{cases}
\]

and

\[
W(t)=\Phi(2m(t)-1/3)/2.
\]

Then

\[
\mathcal TP=R-W.
\]

Indeed, on the strip between \(1/2\) and \(1/2+m(t)\), both the low and high integrands equal one because their arguments exceed \(p_*\). We may therefore move the switch to \(1/2\) without changing the integral.

As \(P\) is nondecreasing, \(\Phi\) is convex.

On negative intervals, \(R\) and \(W\) are convex. Bound \(R\) from below by its midpoint tangent and \(W\) from above by its chord.

On the nonnegative intervals split at \(J,D\), \(R\) is concave and \(W\) is convex. Endpoint verification suffices.

Subtracting the affine function \(\lambda P\) preserves these bounds on each interval.

The exact result is

\[
\boxed{\mathcal TP(p)-\lambda P(p)>10^{-7}
\qquad(-.55\le p<p_*).}
\]

## 6.3 Folded integral

The low-fold switch points are

\[
d(r)=\frac{x_0+2br-a}{k-1},
\]

\[
T(r)=\frac{1/2+g(x_0+2br)-ba'}{bk-g}.
\]

The high switch point is

\[
w(r)=\frac{k-a-a'-(2c_r-1/3)}{2k-2}.
\]

Exact endpoint comparisons give throughout the seam

\[
0<d<T<L<1/2<w<P_*<U<3/4.
\]

At the first switch, \(X_0\) changes from \(a+ku\) to \(X\).

At the second switch, the common floor changes from \(m(X_0)\) to \(m(X_1)\). Indeed,

\[
gX(r,T)=bX_1(T)-1/2,
\qquad X(r,T)<J<X_1(T)<D.
\]

On the high sheet, the clipped state changes from \(Y_v\) to \(k-a-a'-2ku\) at \(w\).

These affine switches reduce the integral to successive one-dimensional primitives. The precise implementation appears below.

The four contributions to (5), multiplied by \(10^{12}\) and rounded downward, are

| Contribution | Integer lower bound after scaling |
|---|---:|
| Direct low | 376599337096 |
| Ordinary high | 162621814743 |
| Restricted | 3010488597 |
| Folded | 38502537571 |

Their sum establishes

\[
\boxed{\mathcal M_\lambda P-\lambda>10^{-6}.}
\]

I additionally evaluated the same integral by partitioning the domain into 22 polygons and integrating affine arguments using second divided differences of the third primitive. All four rational contributions, including the separate low and high angular contributions, agreed exactly.

## 6.4 Volume induction

Let \(V_n(p)\) be the untrimmed acceptance volume with \(n\) coordinates remaining.

For \(n=1,2,3\), the terminal interval has length .04 and preceding rows have width greater than .1. Thus

\[
V_n(p)\ge\frac1{5000}\lambda^nP(p).
\]

Assume the inequality for all smaller depths.

For a normal row, substituting the inductive lower bound into its exact volume recursion gives

\[
V_n(p)\ge\frac1{5000}\lambda^{n-1}(\mathcal TP)(p)
\ge\frac1{5000}\lambda^nP(p).
\]

For an enlarged row, the corresponding expression is

\[
V_n(p)\ge\frac1{5000}\lambda^{n-1}\mathcal M_\lambda P
\ge\frac1{5000}\lambda^n.
\]

Since \(P=1\) on the enlarged regime, induction closes.

In particular,

\[
\boxed{V_s(1)\ge\lambda^s/5000.}
\]

The compact trimming used in Section 5 can retain at least half of this volume. Hence

\[
\mu=|K|\ge\lambda^s/10000.
\tag{6}
\]

---

# 7. Integer transfer and asymptotic exponent

Fix a block length \(s\) and use \(m\) copies of \(K\), with total dimension \(d=sm\).

Choose an **odd** integer \(Q\) satisfying \(Q^d\ge N\).

For \(0\le n<N\), define the physical input coordinates by

\[
x_i(n)=b_i+\frac{n}{Q^i}\pmod1,
\qquad 1\le i\le d.
\]

Averaging independently over the shifts \(b_i\) yields a choice accepting at least

\[
N\mu^m
\]

integers.

Every integer AP maps to a physical torus AP.

### Separation across block boundaries

For distinct endpoints \(n,n'\), let \(i\) be the first index for which

\[
Q^i\nmid n-n'.
\]

Such an index exists because \(0<|n-n'|<Q^d\).

All previous physical endpoint inputs agree. Deterministic processing therefore makes all their earlier choices identical.

At coordinate \(i\), their recorded values differ modulo one by

\[
\pm2^a\frac{n-n'}{Q^i}
\]

for some nonnegative integer \(a\).

Since \(Q\) is odd, this has torus distance at least \(1/Q\).

Equation (4) and the uniform positive defect on the other compact strata imply that some fixed \(\gamma>0\) gives

\[
\Delta\sum_{\text{blocks}}F\ge\frac{\gamma}{Q^2}
\]

for every nonconstant accepted AP.

This handles carries across arbitrary block boundaries without requiring an independent digitwise AP assumption.

If a block height is bounded by \(R\), partition the total height range into intervals of width

\[
\frac{\gamma}{3Q^2}.
\]

Three numbers in one interval have height defect strictly below \(\gamma/Q^2\). Consequently each bin is AP-free.

The largest bin has size at least

\[
r_3(N)\ge
\frac{N\mu^m}{1+3RmQ^2/\gamma}.
\tag{7}
\]

### Optimization

Let \(n_0=\log_2N\) and

\[
\alpha_s=\frac1s\log_2(1/\mu).
\]

Taking \(Q\) to be the least suitable odd integer, (7) yields

\[
\log_2\frac{N}{r_3(N)}
\le
\alpha_s d+\frac{2n_0}{d}
+O_s(\log n_0).
\]

Choose \(d\) to be a multiple of \(s\) nearest to

\[
\sqrt{\frac{2n_0}{\alpha_s}}.
\]

Then

\[
\log_2\frac{N}{r_3(N)}
\le
\sqrt{8\alpha_s}\sqrt{n_0}+o_s(\sqrt{n_0}).
\]

By (6),

\[
\alpha_s\le\log_2(1/\lambda)+\frac{\log_2 10000}{s}.
\]

First take the limit superior as \(N\to\infty\) at fixed \(s\). Then let \(s\to\infty\). This proves

\[
\boxed{C_{4c}\le\sqrt{8\log_2(1/\lambda)}.}
\]

In natural logarithms the corresponding coefficient is

\[
\boxed{C_{\rm nat}=\sqrt{8\ln(1/\lambda)}.}
\]

For \(\lambda=1/2\), these formulas recover \(\sqrt8\) and \(2\sqrt{2\ln2}\), respectively.

---

# 8. Exact numerical enclosure

For the new rate an especially simple integer certificate is

\[
\boxed{
1000000^{42654}
<
2^{33443}580733^{42654}.
}
\]

Also,

\[
8\cdot33443\cdot10^{12}
<
2504481^2\cdot42654.
\]

Therefore

\[
8\log_2(1000000/580733)
<
8\frac{33443}{42654}
<
(2.504481)^2.
\]

The sharper enclosure uses

\[
z=\frac{x-1}{x+1}
\]

and the rational bounds

\[
2\sum_{j=0}^{19}\frac{z^{2j+1}}{2j+1}
<
\ln x
<
2\sum_{j=0}^{19}\frac{z^{2j+1}}{2j+1}
+\frac{2z^{41}}{41(1-z^2)}.
\]

The upper tail bound follows by comparison with a geometric series.

The exact checked enclosure is

\[
\boxed{
2.50448090869
<
\sqrt{8\log_2(1000000/580733)}
<
2.50448090870.
}
\]

The lower endpoint concerns this construction's limiting coefficient. It does not give a lower bound on \(C_{4c}\).

---

# 9. Finite stress tests and alternative searches

## Exhaustive progression tests

The cloud verifier tested the actual recursive decoder.

| Ambient \(N\) | Radix | Blocks | Accepted inputs | Nonconstant accepted APs checked | APs with nonpositive height defect | Extended AP-free set |
|---:|---:|---:|---:|---:|---:|---:|
| 130,321 | 19 | 1 | 1,290 | 9,030 | 0 | 497 |
| 5,764,801 | 7 | 2 | 572 | 62 | 0 | 514 |

Every possible triple is covered by enumerating accepted \(x<y\) and checking membership of \(2y-x\).

Both tests exercised both sheets, both angular branches, the restricted branch, and ordinary signed updates.

The initial guaranteed height bins had sizes 1 and 5 respectively. The displayed larger finite sets were obtained by greedy extension followed by an additional exhaustive progression check. The asymptotic proof uses the height-bin argument alone.

The finite tests use \(\varepsilon=1/256\). This particular value is certified for the displayed finite samples only. The existence argument in Section 5 supplies a suitable weight for general fixed blocks.

### An important failed alternative

Additional exact tests over radices \(3,\ldots,12\) and dimensions \(2,\ldots,8\) demonstrated why the odd-radix condition matters.

For example, a radix-four, seven-coordinate test admitted the proper progression

\[
2090,\quad6186,\quad10282
\]

without positive height separation.

Even radices can lose endpoint separation through multiplication by powers of two. They are excluded from the claimed transfer theorem.

## Alternative quadratic forms and finite cores

I also ran integer shell-count dynamic programs for weighted diagonal forms and the Dynkin-tree quadratic forms of \(A_k,D_4,E_8\), across the indicated base and dimension ranges.

For example, on the six-symbol box in dimension eight, the maximum shell occupancies were

| Quadratic form | Largest shell |
|---|---:|
| Weighted diagonal | 5,421 |
| \(A_8\) | 62,136 |
| \(E_8\) | 54,730 |

Exact finite-core enumeration also gave the following modular maxima under the convention that only triples with distinct endpoints are prohibited.

| Modulus | Maximum in \(\mathbb Z/m\mathbb Z\) |
|---:|---:|
| 3 | 2 |
| 4 | 2 |
| 5 | 2 |
| 6 | 4 |
| 7 | 3 |
| 8 | 4 |
| 9 | 4 |
| 10 | 4 |
| 11 | 4 |
| 12 | 4 |

These approaches encounter a structural limitation when restricted to uniformly carry-free fillers.

### Sharp restricted barrier

Let \(D\subset[0,1)^k\) be measurable and satisfy

\[
u_x+u_z-2u_y\in\mathbb Z^k
\implies
u_x+u_z-2u_y=0.
\]

Taking \(u_x=u_z\) shows that the map

\[
u\longmapsto2u\bmod\mathbb Z^k
\]

is injective on \(D\).

Its Jacobian is \(2^k\), so

\[
|D|\le2^{-k}.
\]

Equality is attained by the half-open half-cube.

Thus the sharp per-coordinate rate for this uniformly carry-free filler class is exactly \(1/2\), irrespective of the positive-definite quadratic form used afterwards.

The folded construction escapes that restriction by allowing and controlling nonzero carries.

---

# 10. Complete standalone verifier

**`verify_cloud6_folded_seam.py`**

The following is the self-contained verifier I executed. It generates its own witness, checks the ordinary and folded integral inequalities, certifies both logarithm enclosures, and performs the two exhaustive finite tests.

Python 3.9 or later is sufficient. There are no external dependencies, input files, random seeds, or floating-point operations. The cloud filesystem was read-only, so I executed the script through Python's standard input and provide the complete runnable file contents here.

```python
# verify_cloud6_folded_seam.py  (Python 3.9+)
from fractions import Fraction as F
from bisect import bisect_right
from math import lcm

def check(test):
    if not test:
        raise ArithmeticError("certificate failed")

q, c = F(1,2), F(2,3)
b, g, j, H = F('1.22'), F('-.163'), F('.12'), F('.234')
a, ap, k = F('-.30'), F('-.25'), F('1.9')
l, h = F('-.014'), F('.006')
r, rate = 2*h-l, F(580733,1000000)
A, B = -g/6, q-b/6
L0, c0 = 1-2*(B-A), 3*q-2*B
cut, x0 = 2*(L0-H+j), c-2*(A+j)-L0
kap = c-x0-c0
beta = (q-kap)/2
lo, J, D, p = F('-.55'), q/(b-g), q/b, (q+2*h)/b

m = lambda x: max(g*x/2, min(b*x/2-q/2, 0))
C = lambda x: min(q+b*x/2, 3*q/2)
L = lambda t: L0-2*(b-g)*t
U = lambda t: (1+L(t))/2
X = lambda t,u: x0+2*b*t+u
E = lambda u: ap+k*u
Y = lambda t,u: 2*(c0-2*b*t-u)-c/2
Z = lambda u: k-a-ap-2*k*u
d = lambda t: (X(t,0)-a)/(k-1)
T = lambda t: (q+g*X(t,0)-b*ap)/(b*k-g)
w = lambda t: (Z(0)-Y(t,0))/(2*k-2)

# Affine geometry and switch ordering.
check(g*p/2 <= l and cut == F('.694') and a < ap)
for t in (l,r):
    check(0 < d(t) < T(t) < L(t) < q < w(t) < cut < U(t) < 3*q/2)
    check(X(t,T(t)) < J < E(T(t)) < D and E(L(t)) < 1)
    check(lo < Z(U(t)) < Y(t,L(t)) < 1)
    check(X(t,d(t)) == a+k*d(t) and Y(t,w(t)) == Z(w(t)))
    check(g*X(t,T(t)) == b*E(T(t))-q)
    check(2*(B-2*A-j+b*t) == -c0+2*b*t+q+2*beta)
    check(0 < B-2*A-j+b*t < B-2*A-j+b*t+U(t)/2 < F('.6'))
    check(-F('.1') < q-B-H+b*t < q-A-j+g*t < F('.4'))
for t in (l,h):
    check(A-2*g*t < j-2*g*t < H-2*b*t < B-2*b*t < q)

# Generate a proposed spline by rounded integer iteration.
# The separate rational verification below is authoritative.
N, V = 1200, 10**13
x = sorted({F(i,N) for i in range(int(lo*N),int(p*N)+1)}
           | {p,J,D,(p-c)/b,(c-p)/(2*b)})

def propose():
    y = [c+b*t if t<0 else max(-c/2,c-2*b*t) for t in x]
    z = [2*m(t)-c/2 for t in x]
    scale = lcm(*(t.denominator for t in x+y+z+[c]))
    Xs, ys, zs = [[int(scale*t) for t in row]
                  for row in (x,y,z)]
    v = [V]*len(x)

    def integ(t):
        i = bisect_right(Xs,t)-1
        s = t-Xs[i]
        if i == len(x)-1:
            return S[i]+2*s*V
        return (S[i]+2*s*v[i]
                +s*s*(v[i+1]-v[i])//(Xs[i+1]-Xs[i]))

    for _ in range(180):
        S = [0]
        for i in range(len(x)-1):
            S.append(S[-1]+(Xs[i+1]-Xs[i])*(v[i]+v[i+1]))
        top = 3*integ(int(scale*c))
        v = [((2*integ(u) if t<0 else top-integ(u))-2*integ(z0)
              -8*scale*2500000)*rate.denominator//(8*scale*rate.numerator)
             for t,u,z0 in zip(Xs,ys,zs)]
    return [F(t,V) for t in v]

v = propose()
check(0 < v[0] and v[-1] <= 1
      and all(i<=j for i,j in zip(v,v[1:])))

# Exact first, second and third primitives of the spline.
# There is an upward jump to 1 at the activation point p.
def advance(old,s,y,z):
    f,G,K = old
    return (f+s*(y+z)/2,
            G+s*f+s*s*(2*y+z)/6,
            K+s*G+s*s*f/2+s**3*(3*y+z)/24)

S = [(0,0,0)]
for i in range(len(x)-1):
    S.append(advance(S[-1],x[i+1]-x[i],v[i],v[i+1]))

def P(t,n=1):
    check(lo<=t<=1)
    i = bisect_right(x,t)-1
    s = t-x[i]
    y = v[i] if t<p else F(1)
    z = y+s*(v[i+1]-y)/(x[i+1]-x[i]) if t<p else y
    return z if n==0 else advance(S[i],s,y,z)[n-1]

def R0(t):
    return P(c+b*t)/2 if t<0 else (3*P(c)-P(max(-c/2,c-2*b*t)))/4

def W0(t):
    return P(2*m(t)-c/2)/2

# Negative intervals use tangent minus chord.
# Positive intervals use concavity and endpoint checks.
ordinary = 1
for i,(u,z) in enumerate(zip(x,x[1:])):
    mid = (u+z)/2
    for t,y in [(u,v[i]),(z,v[i+1])]:
        val = R0(mid)+b*P(c+b*mid,0)*(t-mid)/2 if u<0 else R0(t)
        ordinary = min(ordinary,val-W0(t)-rate*y)

check(ordinary > F(1,10**7))

# Each branch is (left,right,const,coefficient,slope,intercept).
R = [(lo,0,0,q,b,c),
     (0,D,3*P(c)/4,-q/2,-2*b,c),
     (D,1,R0(D),0,1,0)]
W = [(lo,J,0,q,g,-c/2),
     (J,D,0,q,b,-F(5,6)),
     (D,1,W0(D),0,1,0)]

# First and second primitives of R or W.
def prim(rows,t):
    check(lo <= t <= 1)
    I = G = F(0)
    for u,v0,f,h0,s,y in rows:
        if t<=u:
            break
        e = min(v0,t)-u
        G += I*e+f*e*e/2
        I += f*e
        if h0:
            i0,i1 = s*u+y,s*(u+e)+y
            G += h0*((P(i1,3)-P(i0,3))/s**2-e*P(i0,2)/s)
            I += h0*(P(i1,2)-P(i0,2))/s
    return I,G

# Mean of the first primitive along an affine argument.
def avg(rows,f):
    u,v0 = f(l),f(r)
    i,G = prim(rows,u)
    return i if u==v0 else (prim(rows,v0)[1]-G)/(v0-u)

def K(f):
    return avg(R,f)-avg(W,f)

xd, xt, xl = [lambda t,F0=F0: X(t,F0(t)) for F0 in (d,T,L)]
el, et = (lambda t:E(L(t))), (lambda t:E(T(t)))

def part(rows):
    return (avg(rows,xd)-avg(rows,lambda t:a))/k

# Integrated low-sheet contribution before the Jacobian factor.
low = (part(R)+avg(R,xl)-avg(R,xd)
       +(avg(R,el)-avg(R,lambda t:ap))/k
       -2*(part(W)+avg(W,xt)-avg(W,xd)
           +(avg(W,el)-avg(W,et))/k))

# The high cutoff lies strictly below U throughout the seam.
sw = K(lambda t:Z(w(t)))
high = (K(lambda t:Y(t,L(t)))-sw
        +(2*sw-K(lambda t:Z(U(t)))-K(lambda t:Z(cut)))/(2*k))

def restricted(v0,s):
    y,z = 2*v0-4*s*l-c/2,2*v0-4*s*h-c/2
    return (P(z,2)-P(y,2))/(2*(z-y))

terms = [
    (P(c+2*l)-P(-c/2+2*l))/2,
    (P(c-4*r)-P(-c/2-4*l))/4,
    (h-l)*(restricted(H,b)-restricted(j,g))/rate,
    (r-l)*(low+high)/(2*rate**2)
]

surplus = sum(terms)-rate
check(surplus > F(1,10**6))

print("rate, cells, residuals x10^12 floored",
      rate,len(x)-1,ordinary*10**12//1,surplus*10**12//1)
print("terms x10^12, floored", [s*10**12//1 for s in terms])

# Rational logarithms with rigorous geometric tail bounds.
def logbounds(x):
    z = (x-1)/(x+1)
    s = sum(2*z**i/i for i in range(1,40,2))
    return s,s+2*z**41/(41*(1-z*z))

def certify(t,lower,upper):
    a1,a2 = logbounds(1/t)
    b1,b2 = logbounds(F(2))
    check(F(lower)**2*b2 < 8*a1 and 8*a2 < F(upper)**2*b1)
    print(t,lower,upper)

check(rate>F(3629,6250))
certify(F(3629,6250),'2.50484990840','2.50484990842')
certify(rate,'2.50448090869','2.50448090870')

# Independent integer-only power comparison.
check(1000000**42654 < (580733**42654 << 33443))
check(8*33443*10**12 < 2504481**2*42654)

# Exact finite stress test. Read the low digits first.
def test(Q,size,copies,offset):
    scores = {}
    labels = set()

    def digits(n,M):
        for z in range(n,M*Q,M):
            yield z,F(z,M*Q)

    def sq(t):
        return (t+F(1,8))**2

    # Current unread input i is mul*raw + add + beta_i*memory.
    def visit(n,M,left,total,mul=1,add=0,memory=0,
              state=1,forced=None,path=()):
        wt = F(1,256**(size-left))
        big = left>=4 and state>=p and forced is None
        u0,u1 = forced or ((l,3*q/2+h) if big else (m(state),C(state)))

        for z,raw in digits(n,M):
            raw = mul*(raw+(offset if left==size else 0))+add+beta*memory

            if left==1:
                if F('.08') < raw%1 < F('.12'):
                    score = total+wt*sq(raw%1)
                    if M*Q==Q**(size*copies):
                        scores[z]=score
                        labels.update(path)
                    else:
                        visit(z,M*Q,size,score,path=path)
                continue

            t = u0+(raw-u0)%1
            if not u0<t<u1 or t==u0+q:
                continue
            value = total+wt*sq(t)

            if big and t in (q+r,3*q/2+l):
                continue

            if big and q+l<t<q+r:
                s = t-q
                for zz,raw2 in digits(z,M*Q):
                    v = mul*raw2+add+beta*kap*memory
                    u = (c0-2*b*s+2*v-q-beta*(c-4*s))%1
                    e = (2*(v+beta*(c+2*s)-B+2*A+j-b*s)-u)%2

                    check(e in (0,1))
                    if not 0<u<U(s) or u==L(s) or (e and u>=cut):
                        continue

                    if u<L(s):
                        xx = X(s,u)
                        states = (min(a+k*u,xx),E(u))
                        limits = (max(map(m,states)),C(states[int(e)]))
                        sig,off,parent = 1,0,c+2*s
                    else:
                        xx = Y(s,u)
                        y = min(Z(u),xx)
                        limits = (m(y),C(y))
                        sig,off,parent = -2,q,c-4*s

                    mem = sig*kap**2*memory+kap*parent+xx
                    visit(zz,M*Q*Q,left-2,value+wt*sq(u)/256,
                          sig*mul,sig*add+off,mem,1,limits,
                          path+((int(e),sig),))
                continue

            sig,off,y = ((1,0,2*t-c/2) if t<u0+q
                         else (-2,q,4*c-4*t))
            restrict = big and t>3*q/2+l
            s = t-3*q/2
            limits = (j-2*g*s,H-2*b*s) if restrict else None

            visit(z,M*Q,left-1,value,sig*mul,sig*add+off,
                  sig*kap*memory+y,y,limits,
                  path+(('restricted' if restrict else sig),))

    visit(0,1,size,0)

    # Exhaust all possible proper triples within the accepted set.
    triples = [(i,y,2*y-i) for i in scores for y in scores
               if i<y and 2*y-i in scores]

    check(all(scores[i]+scores[z]>2*scores[y]
              for i,y,z in triples))

    gap = min(scores[i]+scores[z]-2*scores[y]
              for i,y,z in triples)

    # Select a guaranteed AP-free height bin.
    bins = {}
    for i,f in scores.items():
        bins.setdefault((2*f)//gap,set()).add(i)

    G = max(bins.values(),key=len)
    start = len(G)
    check(all(2*y-i not in G for i in G for y in G if i<y))

    # Optional finite greedy extension, followed by a fresh AP check.
    for y in sorted(scores,key=scores.get):
        if all(2*y-i not in G and 2*i-y not in G for i in G):
            G.add(y)

    check(all(2*y-i not in G for i in G for y in G if i<y))
    check({'restricted',(0,1),(0,-2),(1,1),(1,-2)} <= labels)

    print(Q**(size*copies),len(scores),len(triples),start,len(G))

test(19,4,1,F(1,60))
test(7,4,2,F(1,16))
```

### Expected output

```text
rate, cells, residuals x10^12 floored 580733/1000000 1168 179388 1178009
terms x10^12, floored [376599337096, 162621814743, 3010488597, 38502537571]
3629/6250 2.50484990840 2.50484990842
580733/1000000 2.50448090869 2.50448090870
130321 1290 9030 1 497
5764801 572 62 5 514
```

---

## Final conclusion

The improved rate is

\[
\boxed{\rho=\frac{580733}{1000000}>\frac{3629}{6250}.}
\]

The corresponding computer-assisted upper bound is

\[
\boxed{C_{4c}<2.504481.}
\]

In particular, for every sufficiently large integer \(N\), the construction gives

\[
\boxed{
r_3(N)\ge
N\,2^{-2.504481\sqrt{\log_2N}}.
}
\]

The improvement comes from optimizing the signed continuation geometry and the two-sheet fold together with a newly generated rational subsolution. The certificate requires no external table or numerical solver.

**The result exceeds the supplied benchmark and remains an unrefereed candidate for the 4c record.**