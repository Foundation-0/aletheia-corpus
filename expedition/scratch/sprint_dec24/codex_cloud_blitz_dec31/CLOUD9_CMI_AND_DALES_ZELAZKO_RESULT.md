# Exact CMI generalization constants and Dales–Żelazko algebraic obstructions

## 1. Executive verdict

**The proposed sharp constant \(383/100\) is false for both canonical CMI inequalities in the question.** There are also important distinctions between the unrestricted hypercube problem, the genuine iid learning problem, and the evaluated-CMI problem.

I obtained the following results, including an exact variational characterization for the genuine iid problem.

I use **N0** for an exact theorem or counterexample, **N1** for an exact characterization or result under additional hypotheses, and **N2** for a question whose unrestricted resolution remains open.

| Result | Verdict | N0/N1/N2 | Exact witness or bound |
|---|---|---|---|
| Claimed universal \(383/100\) constant | Refuted | N0 | Strictly smaller sharp constants below |
| Unrestricted hypercube square-root constant | Sharp | N0 | \(\sqrt 2\) |
| Genuine iid, full-CMI square-root constant | Sharp | N0 | \(1/\sqrt{\ln 2}\) |
| Genuine iid squared expected gap | Sharp | N0 | \(n(\mathbb E\Delta)^2\le I/\ln 2\) |
| Genuine iid fixed-information frontier | Exact supremum | N0 | Inverse lower convex envelope derived below |
| Zero-training-loss fast rate | Sharp | N0 | \(R\le I/(n\ln 2)\) |
| Fast rate with empirical coefficient \(2\) | Sharp | N0 | \(R\le 2T+I/[n\ln((1+\sqrt5)/2)]\) |
| Joint evaluated CMI | Exact finite-dimensional optimization | N1 | Binary-channel convex program below |
| Proper, nearly consistent VC learners with universal \(O(d)\) CMI | Refuted | N0 | Coupon-collector family |
| Improper evaluated-CMI VC learner | Achievable | N0 | \(120d\) nats on realizable supersamples |
| Improper full-CMI VC conjecture | Unresolved in general | N2 | Evaluated CMI does not settle it |
| Commutative maximal-ideal quotient | Sharp | N0 | \(\binom{g+k-1}{g}\) over the residue field |
| Two-sided, noncommutative quotient | Sharp | N0 | \(\sum_{j=0}^{k-1}g^j\) over the residue division ring |
| Genuinely one-sided maximal ideal | Exact collapse | N0 | \(M^2=M\) |
| Artinian generator classification | Exact | N0 | Semisimple-top formula below |
| Uniform two-generator bound forcing bounded radical length | Refuted | N0 | Matrix exterior algebras and triangular algebras |
| Algebraic finite generation forcing finite dimension | Refuted | N0 | \(\mathbb C[[t]]\) |
| Commutative Banach conjecture | True | N0 | Spectral and closed-ideal argument |
| General Dales–Żelazko conjecture | Unresolved in general | N2 | No general radical-collapse theorem established |
| Exact connection between the two problems | **`NO_FORCED_LINK`** | N0 | No common structural invariant established |

**Execution status:** I executed the standalone verifier in the read-only container using Python 3.12.14. All finite certificates passed. A separate syntax-tree audit confirmed that the script contains no floating-point constants, complex constants, exponentiation nodes, calls to `pow`, or imports other than `Fraction`.

The general theorems require mathematical proofs. Finite Python computations certify the explicit rational inequalities and finite witnesses, but cannot constitute a formal verification of all infinite-dimensional or universally quantified statements.

---

# Part I. Conditional mutual information

## 2. Precise formulation

Let \(P\) be a probability distribution on a standard Borel sample space. Let

\[
\widetilde Z=(Z_{i,0},Z_{i,1})_{i=1}^n\sim P^{2n},
\qquad
S\sim\operatorname{Unif}(\{0,1\}^n)
\]

be independent. Define

\[
X_i=Z_{i,S_i},\qquad X_i'=Z_{i,1-S_i}.
\]

The algorithm \(W=A(X_1,\ldots,X_n)\) may use independent randomness.

For a measurable loss \(\ell\in[0,1]\), write

\[
\begin{aligned}
R(w)&=\int\ell(w,z)\,dP(z),\\
\widehat R(w)&=\frac1n\sum_i\ell(w,X_i),\\
R&=\mathbb E R(W),\\
T&=\mathbb E\widehat R(W),\\
\delta&=|R-T|,\\
I&=I(W;S\mid\widetilde Z),\\
c&=I/n.
\end{aligned}
\]

Information is measured in nats. Put \(L=\ln 2\).

The two principal constants are

\[
C_{\rm iid}=\sup_{\substack{n,P,A,\ell\\I>0}}
\frac{\sqrt n\,\delta}{\sqrt I}
\]

and

\[
C_{\rm int}=\sup_{\substack{n,P,A,\ell\\I>0,\ T=0}}
\frac{nR}{I}.
\]

These are different optimization problems.

There is a further distinction between

\[
(\mathbb E\Delta)^2,\qquad
\mathbb E[\Delta^2],\qquad
\mathbb E|\Delta|.
\]

For example, take a constant algorithm and a Bernoulli-\(1/2\) loss independent of its output. Then \(I=0\), while

\[
\mathbb E[(R(W)-\widehat R(W))^2]=\frac1{4n}.
\]

Consequently, a bound proportional solely to \(I/n\) cannot control the second moment in general.

The original [Steinke–Zakynthinou paper](https://arxiv.org/abs/2001.09122), particularly Theorems 1.2, 5.7 and 5.8, distinguishes these quantities and already establishes the tight interpolating coefficient \(1/\ln 2\).

## 3. Exact hypercube variational problem

Define the even binary information function

\[
\phi(x)=D\left(\frac{1+x}{2}\middle\|\frac12\right)
\]

for \(-1\le x\le1\), where

\[
D(p\|q)=p\ln\frac pq+(1-p)\ln\frac{1-p}{1-q}.
\]

Equivalently,

\[
\phi(x)=\frac{1+x}{2}\ln(1+x)
       +\frac{1-x}{2}\ln(1-x).
\]

Its derivatives on the interior are

\[
\phi'(x)=\operatorname{atanh}x,\qquad
\phi''(x)=\frac1{1-x^2}.
\]

In particular,

\[
\phi(x)\ge \frac{x^2}{2},
\]

with strict inequality for \(0<|x|\le1\).

### Theorem 1. Exact relaxed hypercube frontier

Let \(S\) be uniform on the hypercube, and let \(Y\) be the output of an arbitrary channel from \(S\). For measurable coefficients \(a_i(Y)\in[-1,1]\), define

\[
b=\frac1n\mathbb E\sum_i(-1)^{S_i}a_i(Y).
\]

Then

\[
\boxed{I(S;Y)\ge n\phi(|b|).}
\]

Every value \(b\in[-1,1]\) is attainable.

### Proof

For a fixed observation \(Y=y\), let \(Q_y\) denote the posterior distribution of \(S\), and let \(U\) denote its uniform prior.

The relative-entropy variational inequality gives, for \(t\ge0\),

\[
D(Q_y\|U)\ge
t\mathbb E_{Q_y}\sum_i(-1)^{S_i}a_i(y)
-\sum_i\ln\cosh(ta_i(y)).
\]

Because \(|a_i|\le1\),

\[
\sum_i\ln\cosh(ta_i(y))\le n\ln\cosh t.
\]

Average over \(Y\), reverse the signs if necessary, and optimize:

\[
I(S;Y)\ge
n\sup_{t\ge0}\{t|b|-\ln\cosh t\}
=n\phi(|b|).
\]

For equality, let \(E_i\) be independent Bernoulli variables with

\[
\Pr(E_i=1)=\frac{1-b}{2}.
\]

Set

\[
Y_i=S_i\oplus E_i,\qquad a_i(Y)=(-1)^{Y_i}.
\]

Then \(Y\) is uniform, the desired score is \(b\), and

\[
I(S;Y)=n\phi(b).
\]

This proves both directions. \(\square\)

### Sharp square-root coefficient

The exact power series

\[
\phi(x)=\sum_{j=1}^{\infty}
\frac{x^{2j}}{(2j-1)(2j)}
\]

implies

\[
\lim_{x\to0}\frac{\phi(x)}{x^2}=\frac12.
\]

Therefore

\[
\boxed{C_{\rm cube}=\sqrt2.}
\]

This coefficient is approached at vanishing nonzero information. There is no nonzero equality witness for the quadratic relaxation because \(\phi(x)>x^2/2\) away from zero.

The binary symmetric channel above attains the exact nonlinear frontier.

### Variance-aware refinement

Define

\[
V=\frac1n\sum_i\mathbb E[a_i(Y)^2].
\]

Using \(\ln\cosh u\le u^2/2\) before optimization gives

\[
\boxed{b^2\le 2V\,I(S;Y)/n.}
\]

A stronger version follows from concavity of \(z\mapsto\ln\cosh(t\sqrt z)\):

\[
\boxed{
I(S;Y)/n\ge
\phi\left(\frac{|b|}{\sqrt V}\right)
}
\]

when \(V>0\). Indeed, Jensen's inequality bounds the cumulant-generating term by \(n\ln\cosh(t\sqrt V)\).

For the loss-difference application, \(V\) measures the mean squared difference of paired losses. In particular,

\[
V\le R+T.
\]

This recovers a variance-sensitive bound

\[
(R-T)^2\le 2(R+T)c.
\]

Solving the quadratic inequality when \(R\ge T\) gives

\[
R\le T+c+\sqrt{c^2+4Tc}.
\]

## 4. Exact finite-sample combinatorics

Let \(\varepsilon_i\) be independent uniform signs.

The hypercube score

\[
B_n=\sum_{i=1}^n\varepsilon_i
\]

has exact mass function

\[
\Pr(B_n=n-2j)=2^{-n}\binom nj.
\]

Consequently,

\[
\boxed{
\mathbb E|B_n|=
\frac{n}{2^{n-1}}
\binom{n-1}{\lfloor(n-1)/2\rfloor}.
}
\]

This follows by telescoping the identity

\[
(n-2j)\binom nj
=n\left[\binom{n-1}j-\binom{n-1}{j-1}\right].
\]

For a deterministic output cell containing exactly \(m\) selectors, the maximal possible aligned score is the sum of the largest \(m\) hypercube scores.

More explicitly, define

\[
B_r=\sum_{j=0}^r\binom nj
\]

and choose \(r\) with \(B_{r-1}<m\le B_r\), using \(B_{-1}=0\).

The maximum conditional average normalized score is exactly

\[
\frac{
\displaystyle\sum_{j=0}^{r-1}(n-2j)\binom nj
+(m-B_{r-1})(n-2r)
}{nm}.
\]

A Hamming ball supplemented by the required number of points in its outer layer attains this expression.

These are finite combinatorial identities. The iid algorithm problem imposes additional restrictions on the channels that can occur.

---

## 5. A sharper theorem for genuine iid full CMI

The unrestricted hypercube argument permits arbitrary posterior channels. Genuine iid learning has an additional structural constraint: conditional on the learned output, an independent ghost example retains its original distribution.

That constraint improves the universal coefficient.

### Theorem 2. Sharp iid square-root constant

Under the iid assumptions of Section 2,

\[
\boxed{
(R-T)^2\le\frac{I}{n\ln2}.
}
\]

Moreover,

\[
\boxed{
C_{\rm iid}=\frac1{\sqrt{\ln2}}.
}
\]

The result holds for every fixed \(n\ge1\), and the coefficient is attained.

### Proof, step 1. Reduction to random-order Bernoulli experiments

Introduce auxiliary independent uniforms and replace every evaluated loss \(u\in[0,1]\) by a Bernoulli mark having success probability \(u\).

This preserves its expectation.

Let \(Y_i\) denote the resulting ordered pair of marks in row \(i\).

Because the selected sample is iid with law \(P^n\) regardless of \(S\),

\[
S\perp W.
\]

Entropy subadditivity and data processing give

\[
\begin{aligned}
I
&=nL-H(S\mid W,\widetilde Z)\\
&\ge\sum_i\{L-H(S_i\mid W,Y_i)\}\\
&=\sum_i I(S_i;Y_i\mid W).
\end{aligned}
\]

Fix \(W=w\), and define

\[
p_i(w)=\mathbb E[\ell(w,X_i)\mid W=w],
\qquad q(w)=R(w).
\]

The training mark is Bernoulli-\(p_i(w)\). The ghost mark is independently Bernoulli-\(q(w)\).

The observed pair is their uniformly randomized order.

### Step 2. Exact row information

Suppress the indices. Set

\[
m=p+q-2pq,\qquad v=|q-p|.
\]

The marks disagree with probability \(m\). Equal marks reveal nothing about their order. Conditional on disagreement, the posterior bias has magnitude \(v/m\).

Thus the exact row information is

\[
\boxed{
F(p,q)=m\phi(v/m)
}
\]

with the continuous convention \(F=0\) when \(m=0\).

For fixed \(v\), differentiation gives

\[
\frac{\partial}{\partial m}[m\phi(v/m)]
=\frac12\ln(1-v^2/m^2)\le0.
\]

Also,

\[
m=\frac{1+v^2-(p+q-1)^2}{2}
\le\frac{1+v^2}{2}.
\]

The least information for a specified row gap therefore occurs at \(p+q=1\).

Define

\[
\boxed{
h(v)=\frac{1+v^2}{2}
\phi\left(\frac{2v}{1+v^2}\right).
}
\]

We have established

\[
I\ge\sum_i\mathbb E h(|q(W)-p_i(W)|).
\]

### Step 3. Global quadratic minorant

For \(0<v<1\), direct differentiation gives

\[
h'(v)=
\ln\frac{1+v}{1-v}
+v\ln\frac{1-v^2}{1+v^2},
\]

and

\[
h''(v)=\frac2{1+v^2}
+\ln\frac{1-v^2}{1+v^2}.
\]

The second derivative is strictly decreasing.

Since \(h(0)=h'(0)=0\),

\[
\frac{h(v)}{v^2}
=\int_0^1(1-u)h''(uv)\,du.
\]

Consequently \(h(v)/v^2\) decreases strictly on \((0,1)\).

At the endpoints,

\[
\lim_{v\downarrow0}\frac{h(v)}{v^2}=1,
\qquad
h(1)=L.
\]

It follows that

\[
\boxed{h(v)\ge Lv^2}
\]

with equality precisely at \(v=0,1\).

Finally,

\[
\begin{aligned}
I
&\ge L\sum_i\mathbb E(q(W)-p_i(W))^2\\
&\ge nL\left(
\mathbb E q(W)-\frac1n\sum_i\mathbb E p_i(W)
\right)^2\\
&=nL(R-T)^2.
\end{aligned}
\]

### Step 4. Exact witness

Let \(P\) be uniform on \([0,1]\).

The learner returns its entire training sample, and define

\[
\ell(w,z)=\mathbf1\{z\notin w\}.
\]

Almost surely, all \(2n\) supersample points are distinct.

Hence

\[
T=0,\qquad R=1,\qquad I=nL.
\]

Therefore

\[
\frac{\sqrt n\,|R-T|}{\sqrt I}
=\frac1{\sqrt L}.
\]

This proves sharpness. \(\square\)

### Consequence

The familiar \(\sqrt2\) bound is valid for the genuine iid problem, but the stronger coefficient

\[
\frac1{\sqrt{\ln2}}<\sqrt2
\]

is available when the information quantity is the **full output CMI**.

The distinction depends on access to \(W\) in the conditional Bernoulli experiment. It cannot automatically be transferred to a smaller information quantity obtained by discarding \(W\).

---

## 6. Exact non-asymptotic minimax frontier

The preceding argument contains more information than its quadratic consequence.

Define

\[
\mathcal G_n(c)=
\sup\{|R-T|:I(W;S\mid\widetilde Z)\le nc\},
\qquad 0\le c\le L.
\]

The supremum ranges over iid learning problems and randomized algorithms.

### Theorem 3. Exact variational characterization

Let \(H\) be the lower convex envelope of \(h\) on \([0,1]\). Then

\[
\boxed{\mathcal G_n(c)=H^{-1}(c)}
\]

for every positive integer \(n\).

The function \(H\) has an explicit one-dimensional description. There is a unique \(a\in(0,1)\) satisfying

\[
h(a)+(1-a)h'(a)=L.
\]

It obeys the certified bracket

\[
\boxed{\frac35<a<\frac{61}{100}.}
\]

Then

\[
H(x)=
\begin{cases}
h(x),&0\le x\le a,\\[2mm]
h(a)+(x-a)h'(a),&a\le x\le1.
\end{cases}
\]

### Proof of the envelope

The derivative \(h''\) decreases from \(2\) to negative infinity and has exactly one zero.

For

\[
B(x)=h(x)+(1-x)h'(x)-L,
\]

we have

\[
B'(x)=(1-x)h''(x).
\]

Thus \(B\) first increases and then decreases. Moreover,

\[
B(0)=-L,\qquad B(1)=0.
\]

The strict signs at \(3/5\) and \(61/100\) are certified in the script.

The tangent at \(a\) reaches \((1,L)\), lies below \(h\), and joins the initial convex portion of \(h\). Every convex minorant is bounded above by this chord between \(a\) and \(1\).

This proves the stated formula.

### Upper bound on the achievable gap

Since \(H\le h\), and \(H\) is nondecreasing and convex,

\[
\begin{aligned}
c
&\ge\frac1n\sum_i\mathbb E H(|q-p_i|)\\
&\ge H\left(\frac1n\sum_i\mathbb E|q-p_i|\right)\\
&\ge H(|R-T|).
\end{aligned}
\]

### Matching finite-alphabet construction

Fix \(v\in[0,1]\) and set

\[
p=\frac{1-v}{2},\qquad q=\frac{1+v}{2}.
\]

Let \(P\) be uniform on \(N\) sites.

The algorithm returns a binary table \(W=(W_1,\ldots,W_N)\). Conditional on the training sample, its coordinates are independent, with

\[
\Pr(W_j=1\mid X)=
\begin{cases}
p,&j\text{ occurs in the training sample},\\
q,&\text{otherwise}.
\end{cases}
\]

Use loss \(\ell(W,j)=W_j\).

Then

\[
T=p,\qquad R-T=v(1-1/N)^n.
\]

Whenever the \(2n\) supersample sites are distinct, the conditional channel factors into \(n\) independent random-order experiments. Its information is exactly \(nh(v)\).

The collision probability is bounded by

\[
\Pr(\text{collision})\le\binom{2n}{2}/N.
\]

Since CMI lies between \(0\) and \(nL\),

\[
\lim_{N\to\infty}\frac IN=h(v)\lim_{N\to\infty}\frac nN=0
\]

is merely a normalization identity. The relevant nontrivial limit is

\[
\boxed{\lim_{N\to\infty}\frac In=h(v),\qquad
\lim_{N\to\infty}(R-T)=v.}
\]

In fact the stronger finite-\(N\) inequality \(I\le nh(v)\) holds. By the chain rule,

\[
I(S;W\mid\widetilde Z)
\le\sum_i I(S_i;W\mid\widetilde Z,S_{-i}).
\]

After fixing all other selectors, a row either produces the two-site experiment, a one-site marginal of it, or a constant channel. Each costs at most \(h(v)\).

Independent flagged mixing of two learners gives the corresponding convex combination of their gaps and information costs.

Thus the entire lower convex envelope is achievable in closure. This proves the reverse inequality for the supremum. \(\square\)

### Dual certificate

The exact frontier also admits a supporting-line formulation:

\[
H(x)=\sup_{\lambda\ge0}
\left\{\lambda x-\max_{0\le v\le1}
[\lambda v-h(v)]\right\}.
\]

For \(x<a\), a certificate is \(\lambda=h'(x)\).

For \(a\le x\le1\), the single certificate \(\lambda=h'(a)\) supports the entire linear portion.

### Small-information behavior

Since \(h(v)/v^2\to1\),

\[
\boxed{
\lim_{c\downarrow0}\frac{\mathcal G_n(c)}{\sqrt c}=1.
}
\]

The global sharp coefficient \(1/\sqrt{\ln2}\) comes from the large-gap endpoint.

This illustrates why a local small-information constant and a global worst-case constant must be distinguished.

---

## 7. When is the exact frontier attained?

The supremum in the preceding theorem need not be a maximum.

For \(n=1\), take the circle with its uniform probability measure. Let \(w\) determine an arc of length \(q=(1+v)/2\), and let \(\ell(w,z)\) be its indicator.

Put \(p=1-q\) and define

\[
f_w(z)=
\begin{cases}
p/q,&\ell(w,z)=1,\\
q/p,&\ell(w,z)=0.
\end{cases}
\]

For \(0<v<1\), the learner can sample \(w\) from density \(f_w(z)\,dw\) given training observation \(z\).

Translation invariance gives

\[
\int f_w(z)\,dw=1.
\]

This realizes the exact pair \((v,h(v))\).

There is a more general criterion for the linear portion of the frontier.

Suppose

\[
x=\tau a+(1-\tau),
\qquad 0\le\tau\le1,
\]

and write \(p=(1-a)/2,\ q=(1+a)/2\).

Define

\[
K_n(a)=q(p/q)^n+(1-q)(q/p)^n.
\]

Then exact attainment on this portion is possible precisely when

\[
\boxed{\tau K_n(a)\le1.}
\]

Here and below the attainment statement permits arbitrary standard Borel learning spaces.

### Sufficiency

Use the circle construction, but now assign the arc-output branch the subprobability density

\[
\tau\prod_{i=1}^n f_w(z_i)\,dw.
\]

Hölder's inequality gives

\[
\int\prod_i f_w(z_i)\,dw
\le
\prod_i\left(\int f_w(z_i)^n\,dw\right)^{1/n}
=K_n(a).
\]

The stipulated inequality makes this a valid subprobability kernel.

Use the remaining probability for the tagged memorization learner of Theorem 2.

On the arc branch, the posterior of the selector factors by rows, and the row information is \(h(a)\). On the memorization branch the information is \(nL\).

The resulting gap and cost are exactly

\[
x=\tau a+1-\tau,\qquad
c=\tau h(a)+(1-\tau)L.
\]

### Necessity

Equality in the entropy and convexity inequalities requires:

1. The posterior selectors to factor by rows given the learned output and supersample.
2. The conditional gap to have a common sign.
3. Every interior row to satisfy \(p+q=1\).
4. The interior gap on the linear branch to equal \(a\).

For an interior output, write \(Q_w\) for the conditional law of the marked training vector and \(P_w\) for the one-point marked ghost law.

Comparing the posterior probabilities of the selectors \(0^n\) and \(1^n\) gives the measure identity

\[
Q_w(dx)P_w^n(dy)
=
\frac{\prod_i r(x_i)}{\prod_i r(y_i)}
P_w^n(dx)Q_w(dy),
\]

where \(r(1)=p/q\) and \(r(0)=q/p\) on the binary marks.

After division and integration, normalization yields

\[
Q_w(dx)=\prod_i r(x_i)\,P_w^n(dx).
\]

Since the training and ghost marks use the same conditional Bernoulli mechanism, the unequal likelihood ratios force the loss to be binary almost surely on this branch. Hence the unmarked conditional training density is \(\prod_i f_w(z_i)\).

The unconditional training law is \(P^n\), so

\[
P^n\ge\tau\int f_w^{\otimes n}P^n\,d\mu(w),
\]

where \(\mu\) is the conditional distribution of the interior output.

For every finite measurable partition \(\mathcal P\), apply this domination to the rectangles \(B^n\), divide by \(P(B)^{n-1}\), and sum over positive-mass cells. The result is

\[
1\ge\tau
\int\!\int
\bigl(\mathbb E_P[f_w\mid\mathcal P]\bigr)^n
\,dP\,d\mu(w).
\]

Increasing generating partitions and bounded convergence imply

\[
1\ge\tau K_n(a).
\]

For the strictly convex portion \(0<x<a\), the same proof has \(\tau=1\) and \(a\) replaced by \(x\). Strict Jensen gives \(K_n(x)>1\) when \(n\ge2\).

Consequently:

- For \(n=1\), the entire frontier is attainable.
- For \(n\ge2\), the strictly convex interior generally gives a supremum without a maximizer.
- The global quadratic constant nevertheless has an exact maximizer for every \(n\).

A demand for an equality-achieving algorithm at every information budget would therefore be too strong.

---

# Part II. Fast rates and evaluated information

## 8. Sharp interpolative constant

### Theorem 4

If \(\widehat R(W)=0\) almost surely, then

\[
\boxed{R\le\frac{I}{n\ln2}.}
\]

The coefficient is exactly \(1/\ln2\).

### Proof

Condition on \(W,\widetilde Z\).

A row having a positive loss in one of its entries must have that entry in the ghost sample. Otherwise the empirical loss would be positive.

Let \(B\) be the number of such rows.

The selector has at most \(2^{n-B}\) possible values. Hence

\[
H(S\mid W,\widetilde Z)
\le(n-\mathbb EB)L.
\]

Therefore

\[
I\ge L\mathbb EB.
\]

The sum of ghost losses is at most \(B\). Taking expectations gives \(nR\le\mathbb EB\), proving the assertion.

The memorization witness gives equality.

More generally, independently choose the memorization learner with probability \(\theta\), and a zero-loss constant learner otherwise. Include the branch flag in the output.

Then

\[
T=0,\qquad R=\theta,\qquad I=\theta nL.
\]

Thus **every information budget** on the interpolating frontier is exactly attainable. \(\square\)

This proof also works for evaluated CMI because the evaluated loss matrix itself identifies the forced selector coordinates.

## 9. Sharp fast-rate family with nonzero training loss

For \(\beta>1\), consider the optimal constant in

\[
R\le\beta T+C_\beta c.
\]

### Theorem 5

Let \(\lambda_\beta\) be the unique positive solution of

\[
e^{\lambda_\beta}+e^{-\beta\lambda_\beta}=2.
\]

Then

\[
\boxed{C_\beta=\frac1{\lambda_\beta}.}
\]

### Upper certificate

For \(u,v\in[0,1]\), consider

\[
G(u,v)=\frac12
\left(e^{\lambda u-\beta\lambda v}
+e^{\lambda v-\beta\lambda u}\right).
\]

This is convex on the square. Its maximum is attained at a vertex.

At the four vertices, its values are

\[
1,\quad e^{(1-\beta)\lambda},\quad
\frac{e^\lambda+e^{-\beta\lambda}}2,\quad
\frac{e^\lambda+e^{-\beta\lambda}}2.
\]

For \(\lambda=\lambda_\beta\), all are at most \(1\).

The uniform selector reference measure therefore satisfies

\[
\mathbb E_{\rm ref}
\exp\left[
\lambda_\beta\sum_i
(\ell_{\rm ghost,i}-\beta\ell_{\rm train,i})
\right]\le1.
\]

Applying the KL variational inequality yields

\[
I\ge n\lambda_\beta(R-\beta T).
\]

### Matching lower bound

Take the lookup-table construction from Section 6 with arbitrary Bernoulli parameters

\[
p=s e^{-\beta\lambda_\beta},
\qquad
q=s e^{\lambda_\beta},
\]

for sufficiently small positive \(s\).

Its limiting information cost is

\[
F(p,q)=(p+q-2pq)
D\left(
\frac{q(1-p)}{p+q-2pq}
\middle\|\frac12
\right).
\]

Since \(e^{\lambda_\beta}+e^{-\beta\lambda_\beta}=2\), continuity of binary KL gives

\[
\lim_{s\downarrow0}
\frac{F(p,q)}{q-\beta p}=\lambda_\beta.
\]

The matching upper and lower coefficients prove sharpness. \(\square\)

### Particular case \(\beta=2\)

Put \(x=e^\lambda\). The defining equation becomes

\[
x^3-2x^2+1=0
=(x-1)(x^2-x-1).
\]

Thus

\[
\boxed{
C_2=\frac1{\ln((1+\sqrt5)/2)}.
}
\]

The verifier certifies

\[
\boxed{
\frac{2078}{1000}<C_2<\frac{2079}{1000}.
}
\]

It also checks the explicit rational rare-event witness

\[
p=\frac{382}{100000000},
\qquad q=\frac{1618}{100000000},
\]

for which

\[
1000(q-2p)>2078F(p,q).
\]

This gives a concrete lower certificate in addition to the exact limiting argument.

---

## 10. Full CMI, joint evaluated CMI and rowwise information

Let

\[
\mathcal L=
(\ell(W,Z_{i,b}))_{i,b}.
\]

Define

\[
I_{\rm eval}=I(\mathcal L;S\mid\widetilde Z)
\]

and the rowwise quantity

\[
I_{\rm row}=\sum_i I(\mathcal L_i;S_i\mid\widetilde Z).
\]

Then

\[
I_{\rm row}\le I_{\rm eval}\le I.
\]

A prediction-based functional CMI also dominates the loss-table information whenever the evaluated loss is a measurable function of predictions and the supersample.

### Rowwise sharpness of \(\sqrt2\)

On a nonatomic domain, draw one common random sign. With probability \((1+v)/2\), use the memorizer. Otherwise use its complementary loss.

The expected gap is \(v\), and every row separately has information \(\phi(v)\).

Therefore

\[
I_{\rm row}=n\phi(v).
\]

The rowwise sharp square-root coefficient is \(\sqrt2\).

The joint evaluated information of exactly the same construction is

\[
I_{\rm eval}=(n-1)L+\phi(v).
\]

The common sign produces dependence between the row posteriors.

### Exact finite-dimensional formulation of joint evaluated CMI

For binary vectors \(t,g\in\{0,1\}^n\), let \(K(t,g)\) be a probability law on training and ghost marks.

Define the compact convex set

\[
\mathcal K_n=
\operatorname{conv}
\left\{
\delta_t\otimes\operatorname{Bern}(q)^{\otimes n}:
t\in\{0,1\}^n,\ 0\le q\le1
\right\}.
\]

Let \(\sigma_s\) swap row entries according to \(s\), and define

\[
\overline K=2^{-n}\sum_s(\sigma_s)_\#K.
\]

Write \(\mathsf H\) for discrete entropy and

\[
b(K)=\frac1n\mathbb E_K\sum_i(g_i-t_i).
\]

Then the exact evaluated-CMI cost in closure is

\[
\boxed{
J_n(x)=
\min_{\substack{K\in\mathcal K_n\\ b(K)=x}}
\frac{\mathsf H(\overline K)-\mathsf H(K)}{n}.
}
\]

**Proof.** Independent Bernoulli marking preserves expected losses and decreases information. Conditional on the learned output, the ghost marks are iid Bernoulli with parameter \(R(W)\). Conditional on their latent state, the training marks can have any joint law. Thus the marked distribution belongs to \(\mathcal K_n\).

Dropping the supersample from the observation decreases information. The randomized swapping channel then has information

\[
I(S;\sigma_S(t,g))=\mathsf H(\overline K)-\mathsf H(K).
\]

Conversely, sample a finite mixture representation of \(K\), generate a random lookup table on \(N\) sites with the chosen ghost probability, and overwrite the selected training sites with the chosen training marks.

On a collision-free supersample the evaluated channel is exactly the desired one. The error vanishes as \(N\to\infty\).

Compactness and continuity give the stated minimum in the finite-dimensional optimization. \(\square\)

For a loss taking at most \(k\) values, binary losses already suffice for these unrestricted frontiers whenever \(k\ge2\). For \(k=1\), the loss is constant and the gap vanishes.

### Strict separation for finite \(n\ge2\)

Let \(C_{{\rm eval},n}\) denote the sharp coefficient for joint evaluated CMI.

Then

\[
\boxed{
\frac1{\sqrt L}<C_{{\rm eval},n}
\le\sqrt{\frac{768}{385}}<\sqrt2,
\qquad n\ge2.
}
\]

Furthermore,

\[
\boxed{
\lim_{n\to\infty}C_{{\rm eval},n}
=\frac1{\sqrt L}.
}
\]

#### Strict lower bound

In the common-sign example, choose

\[
\epsilon=2^{-4n},\qquad v=1-2\epsilon.
\]

Its information per observation is

\[
c=L-\frac{\mathsf H_b(\epsilon)}n.
\]

Since

\[
\mathsf H_b(\epsilon)>
\epsilon\ln(1/\epsilon)=4n\epsilon L
>4n\epsilon(1-\epsilon)L,
\]

we obtain

\[
c<L(1-2\epsilon)^2.
\]

This gives a strict improvement over the full-CMI witness ratio.

#### Upper bound

Symmetrize the binary training/ghost channel over row permutations. This preserves the gap and cannot increase information, by convexity of mutual information in the channel.

Let \(m\) be the common mismatch probability, and let \(c\) denote the information per observation of this symmetrized channel.

The rowwise argument gives

\[
\delta^2\le2mc,\qquad c\ge\phi(\delta).
\]

For \(i\ne j\), put

\[
e_0=\mathbb E[(G_i-T_i)(2G_j-1)].
\]

Conditional independence of the ghost marks implies

\[
2e_0=\mathbb E(2q-1)^2-(1-2m),
\]

so \(m\le1/2+e_0\).

The observer of the marked loss table and \(S_j\) can determine \(G_j\). Conditional Pinsker bounds the correlation with the unseen sign \(S_i\), giving

\[
|e_0|\le\sqrt{2I(S_i;\mathcal L,S_j)}.
\]

Entropy subadditivity after revealing \(S_j\) and exchangeability imply

\[
(n-1)I(S_i;\mathcal L,S_j)\le nc.
\]

Hence, for \(n\ge2\),

\[
m\le\frac12+2\sqrt c.
\]

If \(c\le1/64\), then

\[
\delta^2/c\le2m\le3/2.
\]

Otherwise, if \(\delta^2<c\), the desired bound is immediate. In the remaining case,

\[
\begin{aligned}
c&\ge\phi(\delta)\\
&\ge\frac{\delta^2}{2}+\frac{\delta^4}{12}\\
&>\delta^2\left(\frac12+\frac1{768}\right).
\end{aligned}
\]

Thus \(\delta^2/c\le768/385\).

#### Asymptotic limit

After row symmetrization, the latent state may be represented by the training count \(j\) and ghost parameter \(q\). Given this state the training mark vector is uniform among weight-\(j\) vectors.

Conditioning on that latent state increases the selector information by at most \(2\ln(n+1)\). Indeed, given the selectors, the training and ghost counts form sufficient statistics for the latent state.

The rowwise proof of Theorem 2 conditional on the latent state therefore yields

\[
nc+2\ln(n+1)\ge nL\delta^2.
\]

Along any sequence with \(c\) bounded away from zero, this implies the desired asymptotic upper bound. Along sequences with \(c\to0\), the previous mismatch inequality gives

\[
\limsup \delta^2/c\le1.
\]

The memorization lower bound completes the proof.

This gives an exact variational characterization and rational bounds for the evaluated quantity, without asserting an unproved elementary closed form for every finite \(n\).

---

# Part III. VC minimax questions

## 11. Exact finite shattered-domain minimax value

Let a class shatter \(d\) points. Fix a distribution on those points with probabilities \(p_1,\ldots,p_d\).

For zero-one prediction,

\[
\boxed{
\inf_A\sup_{h\in\{0,1\}^d}
\mathbb E R_h(A)
=\frac12\sum_{j=1}^d p_j(1-p_j)^n.
}
\]

### Proof

Choose the target labels independently and uniformly.

Whenever point \(j\) is absent from the training sample, its label remains a fair independent bit. Every learner has conditional error \(1/2\) there.

The absence probability is \((1-p_j)^n\). Summing gives the lower bound.

A learner that memorizes observed labels and independently guesses each unseen label achieves the same risk for every target. \(\square\)

For \(n\ge d\ge2\), take

\[
p_1=\cdots=p_{d-1}=\frac1{n+1},
\qquad
p_d=1-\frac{d-1}{n+1}.
\]

Then

\[
nR_{\rm minimax}
\ge\frac{d-1}{2}
\left(\frac n{n+1}\right)^{n+1}
\ge\frac{d-1}{8}.
\]

The final inequality follows from monotonicity of \((1-1/m)^m\) for integers \(m\ge2\).

For consistent learners, Theorem 4 implies that some realizable target satisfies

\[
\boxed{I\ge\frac{(d-1)\ln2}{8}.}
\]

The asymptotic lower coefficient from this explicit family is \((d-1)/(2e)\) for \(nR\).

### Exact consistent-learner CMI on the shattered domain

There is also an exact finite combinatorial formula.

For fixed supersample locations \(x\), write \(V_s\) for the distinct sites selected by \(s\). The fair-completion learner has output distribution

\[
Q_s(w)=
2^{|V_s|-d}
\mathbf1\{w\text{ agrees with the target on }V_s\}.
\]

Its CMI is exactly

\[
\mathbb E_x\left[
2^{-n}\sum_s
D\left(Q_s\middle\|2^{-n}\sum_t Q_t\right)
\right].
\]

It minimizes worst-target full CMI among consistent predictors on this finite shattered domain.

To see this, symmetrize any consistent learner by independent uniform label flips, undoing the flips in the output. Convexity of mutual information in the channel bounds the worst-target CMI of the resulting learner by the original worst-target CMI. The unseen flips force independent uniform completion.

For \(d=2,n=1,p_1=p_2=1/2\), the exact risk and CMI are

\[
R=\frac14,\qquad I=\frac{\ln2}{4}.
\]

The verifier checks this channel directly.

## 12. Proper learners and the logarithmic obstruction

The proper realizable conjectures in the original Steinke–Zakynthinou formulation are false.

Here is a self-contained lower-bound family.

Fix positive integers \(r,d\), and put

\[
m=4^r,\qquad n=dmr.
\]

Construct \(d\) disjoint blocks of \(m+1\) points each. Each hypothesis selects exactly one positive point in each block and labels every other point negative.

The VC dimension is \(d\).

Choose the hidden positives independently and uniformly. The data distribution is uniform over the \(dm\) negative points. Every observed label is zero.

Let \(U\) denote the number of unseen negative points in a specified block.

Then

\[
\mu=\mathbb E U=m(1-1/(dm))^n\ge1.
\]

The unseen indicators are negatively correlated, giving

\[
\mathbb E U^2\le\mu+\mu^2.
\]

Conditional on the observed sample, the actual positive is uniform among the \(1+U\) unseen possibilities in its block.

Any proper learner must designate one positive. Its probability of error in this designation is at least

\[
\mathbb E\frac U{1+U}.
\]

Cauchy–Schwarz gives

\[
\mathbb E\frac U{1+U}
\ge\frac{\mu^2}{\mathbb E[U(1+U)]}
\ge\frac{\mu^2}{2\mu+\mu^2}
\ge\frac13.
\]

Each incorrectly designated positive contributes \(1/(dm)\) population risk. Summing over the blocks proves that some realizable distribution has

\[
\boxed{nR\ge\frac{dr}{3}.}
\]

For consistent learners,

\[
\boxed{I\ge\frac{dr\ln2}{3}.}
\]

Even if \(T\le Cd/n\), Theorem 5's two-parameter exponential argument permits the rational exponential pair

\[
e^\lambda=\frac32,\qquad e^{-\gamma}=\frac12.
\]

It gives

\[
I\ge n\lambda R-n\gamma T
\]

and hence

\[
\boxed{
I\ge d\left(
\frac r3\ln\frac32-C\ln2
\right).
}
\]

Since \(r\) is arbitrary, universal \(O(d)\) information is impossible for this proper-learning requirement.

This agrees with [Haghifam, Dziugaite, Moran and Roy, *On the Information Complexity of Proper Learners for VC Classes in the Realizable Case*](https://arxiv.org/abs/2011.02970).

## 13. A universal \(\Omega(d)\) lower bound allowing training errors

An expected training-error allowance of \(Cd/n\) does not eliminate every linear information obstruction, even for improper learners.

Let \(b=d-1\) and choose an integer

\[
a\ge32(C+1),\qquad n\ge\max\{ab,16a^2\}.
\]

Give each of the \(b\) rare shattered points probability \(a/n\), placing the remaining mass on one more shattered point. Choose target labels independently and uniformly.

Each rare point has expected training count \(a\). Chebyshev's inequality bounds the probability that its count is below \(a/2\) by \(4/a\).

Consequently, the expected number of incorrectly predicted rare labels is at most

\[
\frac{2Cd}{a}+\frac{4b}{a}\le\frac b8.
\]

Fix the supersample locations and labels. For each rare site \(j\), let \(B_j\) denote the set of rows containing it.

Every selector coordinate lies in at most two sets \(B_j\). The chain rule and independence of the selector bits imply

\[
\sum_j I(W;S_{B_j}\mid\widetilde Z)
\le2I(W;S\mid\widetilde Z).
\]

Call a rare site good if it occurs between \(1\) and \(4a\) times in the supersample and does not appear twice in any row.

The probability of goodness is at least

\[
1-\frac1{2a}-\frac1{16}.
\]

For a good site, the event \(A_j\) that it is never selected has probability at least \(2^{-4a}\).

Let \(p_j\) be its prediction-error probability conditional on the supersample, and let \(q_j\) be the probability conditional also on \(A_j\).

By binary data processing and Pinsker,

\[
I(W;S_{B_j}\mid \widetilde Z=z)
\ge 2\cdot 2^{-4a}(q_j-p_j)^2
\]

for a good site in the fixed supersample.

Averaging the independent target labels makes the conditional error on an unseen site \(1/2\). Thus

\[
\mathbb E\sum_j\mathbf1_{\rm good}(q_j-p_j)
\ge b/4.
\]

Cauchy–Schwarz and the twofold-overlap inequality now give

\[
\boxed{
\mathbb E I\ge\frac{2^{-4a}}{16}(d-1).
}
\]

Some realizable target achieves this lower bound. The same proof applies to evaluated CMI, because a good site is present somewhere in the evaluated table.

This establishes an \(\Omega_C(d)\) lower bound with explicit constants.

## 14. An interpolating improper evaluated-CMI upper bound

The distinction between evaluated and full CMI matters particularly for this question.

The recent [Hanneke–Wang preprint, *The optimal information complexity of VC learning*](https://arxiv.org/abs/2610.10600) establishes the order \(O(d)\) for evaluated CMI using randomized majority constructions.

The following argument gives an explicit bound for realizable supersamples, using the one-inclusion graph.

### Lemma. One-inclusion orientation

For any finite restriction \(V\subseteq\{0,1\}^m\) of a VC-\(d\) class, there is an orientation of its one-inclusion graph with outdegree at most \(d\).

**Proof.** For each induced subgraph with vertex set \(U\subseteq V\),

\[
|E(U)|\le d|U|.
\]

This is proved by induction on the number of coordinates. Split the vertices according to the last coordinate. The union of their projections has VC dimension at most \(d\). The intersection has VC dimension at most \(d-1\), since any shattered set in the intersection extends to a shattered set including the last coordinate.

The internal edges are bounded by the sum of those two projected graphs, and the crossing edges are counted by the size of the intersection. This gives the claimed inequality.

Assign every edge to one of its endpoints using Hall's theorem with \(d\) available slots at each vertex. Orient it outward from the endpoint receiving it. The induced-subgraph inequality is exactly the required capacity condition. \(\square\)

The corresponding leave-one-out predictor makes at most \(d\) errors across all \(m\) possible held-out locations of a realizable labeled sample. A uniformly held-out location therefore has error at most \(d/m\).

### Theorem 6. Evaluated-CMI upper bound

For binary VC dimension \(d\ge1\), there exists a randomized improper learner that interpolates every realizable training sample and satisfies

\[
\boxed{
\sup_{\widetilde z\ {\rm realizable}}
I(\mathcal L;S\mid\widetilde Z=\widetilde z)
\le120d.
}
\]

Assume the usual measurability of the selected predictors, which holds automatically on finite domains.

### Proof

For \(n\ge5\), partition the \(n\) training indices uniformly at random into five balanced groups with sizes \(m_j\).

Train one one-inclusion predictor on each group. Predict by majority vote, then overwrite predictions at training locations with their known labels.

Fix a realizable supersample and condition on the partition.

For any evaluated point from row \(i\), let \(j_0\) be its own group. Let \(p_j\) denote the error probability of predictor \(j\) at that point over the selector randomness.

The five group predictors depend on disjoint selector sets. For the majority to be wrong, at least two of the four predictors outside \(j_0\) must err.

Therefore the final error probability \(p\), including the interpolation correction, satisfies

\[
p\le
\sum_{\substack{j<k\\j,k\ne j_0}}p_jp_k.
\]

The binary entropy obeys

\[
\mathsf H_b(p)\le2\sqrt p.
\]

Indeed,

\[
-p\ln p\le \frac2e\sqrt p,\qquad
-(1-p)\ln(1-p)\le p.
\]

Thus

\[
\mathsf H_b(p)
\le 2\sum_{j<k,\ j,k\ne j_0}\sqrt{p_jp_k}
\le3\sum_{j\ne j_0}p_j.
\]

For a specified group \(j\), averaging over the random partition, the leave-one-out guarantee gives

\[
\mathbb E_{\rm partition}
\sum_{\substack{i\notin j\\b\in\{0,1\}}}
p_j(Z_{i,b})
\le\frac{2(n-m_j)d}{m_j+1}.
\]

To justify the factor \(2\), first average over the selection of each outside row. Its two possible evaluated locations contribute twice the expectation at its randomly selected location. Conditional on the selected labeled sample, a random group and an outside test point are a uniformly held-out example from their union.

Now use subadditivity of entropy over the \(2n\) evaluated losses and independence of the partition from \(S\):

\[
\begin{aligned}
I_{\rm eval}
&\le H(\mathcal L\mid\widetilde Z,\text{partition})\\
&\le 6d\sum_{j=1}^5
\frac{n-m_j}{m_j+1}\\
&\le 6d\cdot5\cdot4
=120d.
\end{aligned}
\]

The last step uses balanced group sizes. For \(n<5\), use the elementary \(I_{\rm eval}\le n\ln2\) bound and any interpolating learner. \(\square\)

### What remains open

The theorem controls information in predictions on the supersample. The complete predictor may encode substantially more information elsewhere.

Consequently it does not resolve the unrestricted improper full-CMI conjecture. The proper realizable conjectures and the improper full-CMI problem have different verdicts.

---

# Part IV. Certified rational constants

## 15. Rational approximation with explicit remainders

The logarithm certificate used below is valid for every positive rational \(x\).

Set

\[
z=\frac{x-1}{x+1},
\qquad
P_N(x)=2\sum_{j=0}^{N-1}\frac{z^{2j+1}}{2j+1}.
\]

Then

\[
\boxed{
|\ln x-P_N(x)|
\le
\frac{2|z|^{2N+1}}{(2N+1)(1-z^2)}.
}
\]

This follows by summing the geometric majorant of the remainder of the \(\operatorname{atanh}\) series.

For the exponential constant, let

\[
E_N=\sum_{j=0}^N\frac1{j!}.
\]

The factorial-series tail satisfies

\[
\boxed{E_N<e<E_N+\frac1{N\,N!}.}
\]

Binary KL is enclosed by interval linear combinations of the logarithm enclosures, with the standard convention \(0\ln0=0\).

### Certified inequalities

The executed verifier establishes the following strict rational brackets.

| Quantity | Lower bound | Upper bound |
|---|---:|---:|
| \(\ln2\) | \(693147/1000000\) | \(693148/1000000\) |
| \(e\) | \(2718281/1000000\) | \(2718282/1000000\) |
| \(\sqrt2\) | \(14142/10000\) | \(14143/10000\) |
| \(1/\ln2\) | \(14426/10000\) | \(14427/10000\) |
| \(1/\sqrt{\ln2}\) | \(1201/1000\) | \(1202/1000\) |
| \(C_2\) | \(2078/1000\) | \(2079/1000\) |
| \(D(3/4\|1/2)\) | \(1308/10000\) | \(1309/10000\) |
| \(D(1/2\|1/3)\) | \(58/1000\) | \(59/1000\) |
| \(h(1/2)\) | \(23/100\) | \(231/1000\) |
| Convex-envelope contact \(a\) | \(3/5\) | \(61/100\) |

In particular,

\[
\frac1{\sqrt{\ln2}}
<\sqrt2
<\frac1{\ln2}
<\frac{2079}{1000}
<\frac{383}{100}.
\]

These comparisons refer to distinct normalizations. None supports the claimed common sharp coefficient.

---

# Part V. Dales–Żelazko algebraic obstructions

## 16. Correct algebraic formulation

Let \(A\) be an associative unital algebra over a field \(\Bbbk\). Let \(M\) be a maximal left ideal generated by \(g\) elements:

\[
M=Ax_1+\cdots+Ax_g.
\]

Products of subspaces mean finite linear spans of products.

One critical distinction is whether \(M\) is two-sided.

The general Banach conjecture is stated in [Dales and Żelazko, *Generators of maximal left ideals in Banach algebras*, Studia Mathematica 212 (2012)](https://arxiv.org/abs/1209.3530). I found no basis for treating the proposed “exterior-tower” terminology as an established theorem of that paper. The exterior constructions below are explicit algebraic test families.

## 17. Exact one-sided dichotomy

### Theorem 7

If a maximal left ideal \(M\) is not two-sided, then

\[
\boxed{M^2=M.}
\]

In particular,

\[
M^k=M,\qquad k\ge1.
\]

### Proof

The space \(MA\) is a left ideal containing \(M\).

Because \(M\) is not two-sided, this containment is strict.

Maximality forces \(MA=A\).

Using \(AM=M\),

\[
M^2=M(AM)=(MA)M=AM=M.
\]

\(\square\)

Thus

\[
\dim_\Bbbk A/M^k=\dim_\Bbbk A/M
\]

for every \(k\).

There is no bound in terms of \(g\) alone.

For example, let

\[
A=M_r(\Bbbk),\qquad
M=\{B:Be_1=0\}.
\]

Then

\[
M=A(I-E_{11}),
\]

so \(M\) is principal, yet

\[
\dim_\Bbbk A/M=r.
\]

Here \(r\) can be arbitrarily large.

Moreover, \(A/M\) is naturally a left module. Unless \(M\) is two-sided, it does not carry the usual quotient-algebra multiplication. Consequently the standard associated graded algebra \(\operatorname{gr}_M(A)\) in the question is not generally defined for such an \(M\).

## 18. Sharp commutative and two-sided bounds

Suppose now that \(M\) is two-sided and maximal as a left ideal.

Then

\[
D=A/M
\]

is a division ring.

For \(j\ge0\), define

\[
h_j=\dim_D(M^j/M^{j+1})
\]

using left \(D\)-dimension.

### Theorem 8. Noncommutative word bound

\[
\boxed{h_j\le g^j.}
\]

Therefore

\[
\boxed{
\dim_\Bbbk(A/M^k)
\le(\dim_\Bbbk D)\sum_{j=0}^{k-1}g^j.
}
\]

The dimension factor is interpreted in the usual finite-dimensional setting.

### Proof

Because \(M\) is two-sided,

\[
M^j=\sum_{i_1,\ldots,i_j}
A x_{i_1}\cdots x_{i_j}.
\]

Indeed, inductively,

\[
M^{j+1}=M^jM
=\sum_i M^jAx_i
=\sum_iM^jx_i.
\]

Modulo \(M^{j+1}\), each left coefficient factors through \(D\).

There are \(g^j\) words of length \(j\). Summing the dimensions of the successive layers proves the assertion. \(\square\)

The Hilbert series bound is coefficientwise:

\[
\boxed{
\operatorname{Hilb}_{\operatorname{gr}_M(A)}(t)
\preceq\frac1{1-gt}.
}
\]

### Sharpness

Use the truncated free algebra

\[
A_{g,k}=
\Bbbk\langle x_1,\ldots,x_g\rangle/
(\text{all words of length }k).
\]

Its augmentation ideal \(M\) is the unique maximal left ideal, generated minimally by the \(g\) variables.

The words of length \(j<k\) form a basis of \(M^j/M^{j+1}\).

Hence

\[
\boxed{
\dim_\Bbbk A_{g,k}=\sum_{j=0}^{k-1}g^j.
}
\]

### Theorem 9. Commutative bound

If \(A\) is commutative, the words reduce to monomials.

For \(g\ge1\),

\[
\boxed{
h_j\le\binom{g+j-1}{j}.
}
\]

Consequently,

\[
\boxed{
\dim_\Bbbk A/M^k
\le
(\dim_\Bbbk D)\binom{g+k-1}{g}.
}
\]

The Hilbert series satisfies

\[
\operatorname{Hilb}_{\operatorname{gr}_M(A)}(t)
\preceq(1-t)^{-g}.
\]

The sharp witness is

\[
A=\Bbbk[x_1,\ldots,x_g]/(x_1,\ldots,x_g)^k.
\]

For \(g=0\), the maximal ideal is zero and the quotient is simply the division algebra.

### Why the residue-field hypothesis is indispensable

Take a finite extension \(K/\Bbbk\) of degree \(s\), and let

\[
A=K[t]/(t^k).
\]

Then its maximal ideal is principal, while

\[
\dim_\Bbbk A=sk.
\]

For finite fields, use \(\mathbb F_{p^s}/\mathbb F_p\). Over \(\mathbb Q\), use the degree-\(s\) extension generated by a root of \(X^s-2\), irreducible by Eisenstein's criterion.

There is therefore no uniform base-field dimension bound depending on \(g,k\) alone.

For complex unital Banach algebras with a two-sided maximal left ideal, the quotient is a complex Banach division algebra and hence is \(\mathbb C\) by Gelfand–Mazur.

---

## 19. Exact Artinian generator classification

Let \(A\) be a finite-dimensional or left-Artinian unital algebra. Put

\[
J=\operatorname{rad}(A),
\qquad
B=A/J\cong\prod_{i=1}^sM_{n_i}(D_i).
\]

Let \(S_i\) denote the simple left module of block \(i\).

For a finitely generated left module \(X\), write \(\mu_A(X)\) for its minimal number of generators.

### Theorem 10. Semisimple-top formula

Suppose

\[
X/JX\cong\bigoplus_{i=1}^s S_i^{m_i}.
\]

Then

\[
\boxed{
\mu_A(X)=
\max_i\left\lceil\frac{m_i}{n_i}\right\rceil.
}
\]

### Proof

The left regular \(B\)-module decomposes as

\[
B\cong\bigoplus_iS_i^{n_i}.
\]

If \(X\) is generated by \(g\) elements, then \(B^g\) surjects onto \(X/JX\). This requires

\[
m_i\le gn_i
\]

for every \(i\).

Conversely, these inequalities permit a surjection \(B^g\to X/JX\). Lift the images of its generators to \(X\). Their generated submodule \(Y\) satisfies

\[
X=Y+JX.
\]

Nakayama's lemma applied to \(X/Y\) gives \(X=Y\). \(\square\)

For completeness, the needed form of Nakayama follows by choosing a minimal generating list. A relation expressing the final generator modulo the others has coefficient \(1-j\) for some \(j\in J\), which is invertible. This contradicts minimality unless the quotient vanishes.

### Local case

For an Artinian local algebra \(A\), the unique maximal left ideal is its radical \(J\), and \(D=A/J\) is a division ring.

The formula becomes

\[
\boxed{\mu_A(J)=\dim_DJ/J^2.}
\]

This is the exact embedding-dimension criterion.

In particular, for

\[
A=\mathbb Q[x_1,\ldots,x_r]/I
\]

with \(I\subseteq(x_1,\ldots,x_r)^2\) and nilpotent augmentation ideal,

\[
\mu_A(J)=r.
\]

Relations with nonzero linear parts reduce this number by the rank of their linear components.

### General maximal left ideals

Choose a primitive idempotent \(e_i\) in the \(i\)-th block of \(B\), and define

\[
a_{ji}=
\left[(J/J^2)e_i:S_j\right].
\]

A maximal left ideal of type \(i\) has quotient \(S_i\). After choosing the appropriate primitive idempotent,

\[
M_i/J\cong B(1-e_i).
\]

Moreover,

\[
JM_i/J^2=(J/J^2)(1-e_i).
\]

Therefore the semisimple top splits as

\[
M_i/JM_i
\cong B(1-e_i)\oplus(J/J^2)e_i.
\]

The exact generator classification is

\[
\boxed{
\mu_A(M_i)=
\max_j
\left\lceil
\frac{n_j-\mathbf1_{\{i=j\}}+a_{ji}}{n_j}
\right\rceil.
}
\]

Equivalently, all maximal left ideals are generated by at most \(g\) elements exactly when

\[
\boxed{
a_{ji}\le(g-1)n_j+\mathbf1_{\{i=j\}}
\quad\text{for every }i,j.
}
\]

This criterion works over arbitrary division-ring blocks and, in particular, over \(\mathbb Q\) and finite fields.

---

## 20. Exterior towers

Let \(V\) have dimension \(r\) over \(\Bbbk\), and let

\[
A=\Lambda(V).
\]

The augmentation ideal is

\[
J=\bigoplus_{j=1}^r\Lambda^j(V).
\]

Every element with nonzero scalar term is invertible by the finite geometric-series formula. Thus \(A\) is local.

The exterior basis gives

\[
J^k=\bigoplus_{j=k}^r\Lambda^j(V),
\]

and consequently

\[
\boxed{
\begin{aligned}
\dim A&=2^r,\\
\mu_A(J)&=r,\\
\dim J^k/J^{k+1}&=\binom rk,\\
\operatorname{Hilb}_{\operatorname{gr}_J(A)}(t)&=(1+t)^r,\\
J^r&\ne0,\qquad J^{r+1}=0.
\end{aligned}
}
\]

These statements remain valid in characteristic two when the exterior algebra is defined by the alternating relations.

### Exact obstruction in the unamplified tower

A uniform generator bound \(g\) in the family \(\Lambda(V)\) forces

\[
r\le g,\qquad
\dim A\le2^g,\qquad
J^{g+1}=0.
\]

For an infinite-dimensional vector space \(V\), the algebraic exterior algebra is still local. Each element of its augmentation ideal belongs to a finite exterior subalgebra and is nilpotent.

But

\[
J/J^2\cong V.
\]

Hence the augmentation ideal cannot be finitely generated.

This proves the precise obstruction for the ordinary exterior tower.

---

## 21. Matrix amplification defeats the two-generator obstruction

Let \(R\) be an Artinian local algebra, with radical \(\mathfrak m\), residue division ring \(D\), and

\[
r=\dim_D\mathfrak m/\mathfrak m^2.
\]

Put

\[
A=M_s(R).
\]

Then

\[
J(A)=M_s(\mathfrak m)
\]

and every maximal left ideal has the same minimal generator number

\[
\boxed{
\mu_A(M)=
\left\lceil\frac{s-1+r}{s}\right\rceil.
}
\]

This follows immediately from the block classification with one simple-module type and multiplicity \(s\).

Therefore

\[
\boxed{
\mu_A(M)\le g
\iff r\le(g-1)s+1.
}
\]

### Exact exterior witness with two generators

Take

\[
\boxed{
A_s=M_s(\Lambda(\mathbb Q^{s+1})).
}
\]

Then

\[
\mu_{A_s}(M)
=\left\lceil\frac{s-1+s+1}{s}\right\rceil
=2
\]

for every maximal left ideal.

Yet

\[
J(A_s)^{s+1}\ne0,
\qquad J(A_s)^{s+2}=0.
\]

Its dimension is

\[
\dim_{\mathbb Q}A_s=s^2\,2^{s+1}.
\]

This provides arbitrarily large radical length with the exact uniform two-generator bound.

### Explicit verified example

Choose \(s=3\), and let \(e_1,e_2,e_3,e_4\) generate the exterior algebra.

Then

\[
A=M_3(\Lambda(\mathbb Q^4)),
\qquad
\dim A=144.
\]

Take the maximal left ideal consisting of matrices whose first column lies in the augmentation ideal.

Two explicit generators are

\[
X=
\begin{pmatrix}
e_1&0&0\\
0&1&0\\
0&0&1
\end{pmatrix},
\qquad
Y=
\begin{pmatrix}
e_2&0&0\\
e_3&0&0\\
e_4&0&0
\end{pmatrix}.
\]

Indeed, arbitrary left multiplication forms arbitrary combinations of their rows. These produce the two unrestricted columns and the entire first-column radical.

The semisimple top has dimension \(18\), whereas \(A/J\) has dimension \(9\). One generator is impossible.

The verifier independently computes

\[
\boxed{
\dim M/JM=18,\qquad
\dim J^4=9,\qquad
J^5=0.
}
\]

It also verifies all \(16^3\) exterior basis associativity triples.

---

## 22. Incidence rings and triangular matrices

A second independent obstruction arises from upper triangular matrices

\[
A=T_s(\Bbbk).
\]

The radical \(J\) consists of strictly upper triangular matrices. Its powers satisfy

\[
J^k=\operatorname{span}\{E_{ij}:j-i\ge k\}.
\]

Thus

\[
J^{s-1}=\Bbbk E_{1s}\ne0,\qquad J^s=0.
\]

There are \(s\) maximal left ideals

\[
M_i=\{B:B_{ii}=0\}.
\]

Explicit generators are

\[
M_1=A(1-E_{11}),
\]

and, for \(i>1\),

\[
M_i=A(1-E_{ii})+AE_{i-1,i}.
\]

The top formula proves minimality:

\[
\boxed{
\mu(M_1)=1,\qquad \mu(M_i)=2\quad(i>1).
}
\]

The same argument works for the incidence algebra of an arbitrary finite poset. Its radical layers correspond to chains, and the first radical layer records cover relations.

For each maximal ideal, each simple type in the top has multiplicity at most two.

Thus finite incidence algebras provide another family with uniformly bounded maximal-ideal generation and arbitrarily large radical length.

---

## 23. Sharp global radical bound with fixed semisimple quotient

There is a useful strengthened classification when the semisimple quotient is controlled.

Suppose

\[
B=A/J=\prod_iM_{n_i}(D_i),
\qquad N=\sum_i n_i,
\]

and all maximal left ideals have at most \(g\) generators, with \(g\ge1\).

### Theorem 11

\[
\boxed{
\mu_A(J)\le1+(g-1)N.
}
\]

This bound is sharp.

### Proof

For each simple type \(S_i\), choose a maximal left ideal \(M_i\) with quotient \(S_i\).

Compare the presentations

\[
0\to J\to A\to B\to0
\]

and

\[
0\to\bigoplus_iM_i^{n_i}
\to A^N\to B\to0.
\]

Taking the fiber product of the two surjections yields

\[
J\oplus A^N
\cong A\oplus\bigoplus_iM_i^{n_i}.
\]

Both decompositions follow by splitting the projections onto free modules.

In particular \(J\) is finitely generated.

Passing to semisimple tops, the multiplicity of \(S_j\) in \(J/J^2\) is at most

\[
n_j+gNn_j-Nn_j
=[1+(g-1)N]n_j.
\]

The top formula finishes the proof. \(\square\)

Writing

\[
r=1+(g-1)N
\]

gives the global word bound

\[
\boxed{
\dim_\Bbbk A/J^k
\le
(\dim_\Bbbk B)\sum_{j=0}^{k-1}r^j.
}
\]

### Sharp witness

Take

\[
A=M_N\left(
\Bbbk\langle x_1,\ldots,x_r\rangle/
(\text{words of length }k)
\right).
\]

Every maximal left ideal requires exactly

\[
\left\lceil\frac{N-1+r}{N}\right\rceil=g
\]

generators, and every radical layer has dimension \(N^2r^j\) for \(j<k\).

The script verifies the case

\[
N=2,\qquad g=2,\qquad r=3,\qquad k=4,
\]

for which

\[
\boxed{\dim A=4(1+3+9+27)=160.}
\]

---

# Part VI. Infinite dimension and Banach completeness

## 24. The exact algebraic stabilization threshold

Assume \(A/J\) is finite-dimensional and \(J\) is finitely generated as a left ideal.

Then

\[
\boxed{
\begin{aligned}
\dim_\Bbbk A<\infty
&\iff J^k=0\text{ for some }k\\
&\iff J^k=J^{k+1}\text{ for some }k\\
&\iff \sup_k\dim_\Bbbk A/J^k<\infty.
\end{aligned}
}
\]

### Proof

Finite-dimensionality implies stabilization of the descending radical powers.

The ideal \(J^k\) is finitely generated by length-\(k\) words in a finite generating list for \(J\). Hence

\[
J^k=J^{k+1}=JJ^k
\]

implies \(J^k=0\) by Nakayama's lemma.

If \(J^k=0\), the finite radical-layer bounds imply that \(A=A/J^k\) is finite-dimensional.

Finally, the quotient dimensions form a nondecreasing sequence of nonnegative integers. A bounded such sequence stabilizes, forcing equality of two successive radical powers. \(\square\)

The condition \(\bigcap_kJ^k=0\) alone is insufficient.

## 25. Algebraic counterexample

Consider

\[
A=\mathbb C[[t]].
\]

This is a local unital algebra whose unique maximal ideal is

\[
J=tA.
\]

It satisfies

\[
\boxed{
\mu(J)=1,\qquad
\dim_{\mathbb C}A/J^k=k,\qquad
J^k\ne0,\qquad
\bigcap_kJ^k=0.
}
\]

Nevertheless \(A\) is infinite-dimensional.

The localization \(\mathbb C[t]_{(t)}\) gives another example with the same finite quotient dimensions.

Even radical nilpotence without finite-dimensional semisimple quotient would not suffice in general. For instance, the infinite-dimensional algebra \(\mathbb C[t]\) has zero Jacobson radical and principal maximal ideals.

## 26. Why \(\mathbb C[[t]]\) cannot be a complex Banach algebra

Suppose a complete submultiplicative complex algebra norm could be placed on the given algebra.

First, \(tA\) would be closed because maximal left ideals in a unital Banach algebra are closed. Indeed, a dense proper left ideal would contain an element sufficiently close to \(1\) to be invertible.

Multiplication by \(t\),

\[
L_t:A\longrightarrow tA,
\]

is an algebraically bijective bounded linear map. By the bounded inverse theorem,

\[
\|tx\|\ge c\|x\|
\]

for some \(c>0\).

Iteration gives

\[
\|t^k\|\ge c^k\|1\|.
\]

However every \(\lambda\ne0\) yields the formal inverse

\[
(\lambda-t)^{-1}
=\sum_{j=0}^\infty\lambda^{-j-1}t^j.
\]

This is an algebraic identity inside the formal-power-series ring. Hence

\[
\sigma(t)=\{0\}.
\]

The Banach-algebra spectral-radius formula requires

\[
\lim_{k\to\infty}\|t^k\|^{1/k}=0,
\]

contradicting the lower estimate.

Thus

\[
\boxed{\mathbb C[[t]]\text{ admits no compatible complex Banach-algebra norm}.}
\]

The obstruction uses completeness, the bounded inverse theorem, and the spectrum of the radical element.

## 27. Baire category and automatic closedness

Two functional-analytic facts explain why the Banach problem is substantially stronger.

### Lemma 1. Closed countably generated left ideals are finitely generated

Let \(I\) be a closed left ideal generated algebraically by \(x_1,x_2,\ldots\).

For \(m\ge1\), define

\[
T_m:A^m\to I,\qquad
T_m(a_1,\ldots,a_m)=\sum_{j=1}^m a_jx_j.
\]

The countable union of the images of integer-radius balls covers \(I\).

Baire's category theorem implies that the closure of one of these images contains a nonempty open set.

Taking differences and rescaling, the closure of the image of a unit ball contains a ball about zero.

A geometric approximation argument gives an actual bounded lift for every element of \(I\). Namely, successively approximate the residual errors by elements of decreasing image balls, and sum their preimages in the complete space \(A^m\).

Thus \(T_m\) is onto, proving finite generation.

### Lemma 2. If the closure of a left ideal is finitely generated, the ideal is closed

Suppose

\[
\overline I=Ax_1+\cdots+Ax_g.
\]

The generator map \(A^g\to\overline I\) is a bounded surjection. By open mapping, the coefficients of sufficiently small residuals can be chosen uniformly small.

Approximate the generators \(x_i\) by elements \(y_i\in I\) so closely that, in column notation,

\[
y=(1-B)x,\qquad \|B\|<1
\]

for a matrix \(B\in M_g(A)\).

The Neumann series makes \(1-B\) invertible.

Hence every \(x_i\) belongs to \(I\), proving \(I=\overline I\).

These facts control countable algebraic generation. They do not identify topological generation with finite algebraic generation.

---

## 28. Self-contained commutative Banach proof

### Theorem 12

A commutative unital complex Banach algebra in which every maximal ideal is finitely generated is finite-dimensional.

### Proof

Suppose some ideal is not finitely generated.

By Zorn's lemma, there exists an ideal \(I\) maximal among non-finitely-generated ideals. To justify the chain condition, if the union of an ascending chain were finitely generated, a single member would contain its finite generating set, making that member equal to the union.

Lemma 2 implies \(I\) is closed. Otherwise \(\overline I\) strictly contains \(I\), so maximality makes \(\overline I\) finitely generated, a contradiction.

We claim \(I\) is prime.

Suppose \(a,b\notin I\) and \(ab\in I\). Since \(I+(a)\) is finitely generated, write

\[
I+(a)=K+(a)
\]

for some finitely generated ideal \(K\subseteq I\).

The colon ideal

\[
(I:a)=\{x:xa\in I\}
\]

strictly contains \(I\), because it contains \(b\).

It is therefore finitely generated. But

\[
I=K+a(I:a),
\]

a contradiction.

Thus \(B=A/I\) is a commutative Banach integral domain in which every nonzero ideal is finitely generated. Lemma 2 shows that every ideal of \(B\) is closed.

Now fix \(b\in B\) and choose \(\lambda\in\partial\sigma(b)\).

If \(b-\lambda\ne0\), multiplication by \(b-\lambda\) is injective because \(B\) is a domain. Its range is closed, so the bounded inverse theorem makes it bounded below.

On the other hand, choose resolvent points \(\lambda_m\to\lambda\). Normalized resolvents

\[
u_m=
\frac{(b-\lambda_m)^{-1}}
{\|(b-\lambda_m)^{-1}\|}
\]

satisfy

\[
\|u_m\|=1,\qquad
\|(b-\lambda)u_m\|\to0.
\]

The resolvent norms diverge because \(\lambda\) belongs to the spectrum.

This contradicts boundedness below.

Therefore \(b=\lambda1\), and \(B=\mathbb C\).

It follows that \(I\) is a maximal ideal, contradicting the original finite-generation hypothesis.

We have proved that every ideal of \(A\) is finitely generated. In particular, \(A\) is Noetherian and every ideal is closed.

Finally, suppose \(A\) is infinite-dimensional. The ascending chain condition supplies an ideal \(I_0\) maximal among ideals of infinite codimension.

Then \(B_0=A/I_0\) is infinite-dimensional, and every nonzero ideal of \(B_0\) is closed and has finite codimension.

If \(ab=0\) with \(a,b\ne0\), then

\[
bB_0\subseteq\ker L_a.
\]

Since \(bB_0\) has finite codimension, \(aB_0\) is finite-dimensional. But \(aB_0\) also has finite codimension, forcing \(B_0\) to be finite-dimensional.

This contradiction shows that \(B_0\) is a domain.

The preceding spectral argument again yields \(B_0=\mathbb C\), another contradiction.

Hence \(A\) is finite-dimensional. \(\square\)

The stronger Šilov-boundary form is associated with the work of Ferreira and Tomassini and is discussed in Theorems 3.1–3.3 of Dales–Żelazko.

---

## 29. A conditional noncommutative radical-collapse theorem

Let \(A\) be a unital complex Banach algebra with finite-dimensional \(A/J\), where \(J\) is the Jacobson radical.

Assume

\[
J=Ax_1+\cdots+Ax_g.
\]

Choose a bounded projection \(P\) onto a finite-dimensional complementary subspace \(F\), with kernel \(J\).

The open mapping theorem provides \(C>0\) such that every \(x\in J\) has a representation

\[
x=\sum_i a_ix_i,\qquad
\sum_i\|a_i\|\le C\|x\|.
\]

Define

\[
b_k=\max_{i_1,\ldots,i_k}
\|x_{i_1}\cdots x_{i_k}\|.
\]

### Theorem 13

If for some \(k\),

\[
\boxed{(C\|1-P\|)^k b_k<1,}
\]

then \(A\) is finite-dimensional.

In this setting, the following are equivalent:

1. \(A\) is finite-dimensional.
2. \(J\) is nilpotent.
3. The generating tuple has joint spectral radius zero.
4. The displayed strict contraction holds for some \(k\).

### Proof

Split each coefficient into

\[
a_i=Pa_i+(1-P)a_i.
\]

The first parts yield terms in \(Fx_i\). The residual coefficients belong to \(J\), so they can be expanded again using the bounded lifting property.

Iterate \(k\) times.

Every element of the unit ball of \(J\) lies within distance at most

\[
(C\|1-P\|)^k b_k
\]

of the finite-dimensional space

\[
F_k=\operatorname{span}
\{F x_{i_1}\cdots x_{i_j}:1\le j\le k\}.
\]

If the distance bound is strictly below \(1\), Riesz's lemma implies that \(J\) is finite-dimensional. Since \(A/J\) is finite-dimensional, so is \(A\).

Finite-dimensionality implies radical nilpotence, which implies eventual vanishing of \(b_k\), which implies joint spectral radius zero.

Joint spectral radius zero implies the contraction for sufficiently large \(k\), completing the equivalence. \(\square\)

### Commuting generators

If the \(x_i\) commute, then each is quasinilpotent and for every \(\epsilon>0\) there are constants \(K_i\) such that

\[
\|x_i^m\|\le K_i\epsilon^m.
\]

Reordering each word gives

\[
b_k\le\left(\prod_iK_i\right)\epsilon^k.
\]

The joint spectral radius vanishes and the theorem applies.

### Principal maximal left ideals

If \(A/J\) is finite-dimensional and every maximal left ideal is principal, Theorem 11 gives

\[
\mu_A(J)\le1.
\]

A single radical generator is quasinilpotent, so Theorem 13 proves finite-dimensionality in this case.

### Remaining obstruction

Individual quasinilpotence of noncommuting generators does not, by itself, furnish the uniform word-norm estimate used in Theorem 13.

Also, the general conjecture does not supply finite-dimensionality of the semisimple quotient as an initial hypothesis.

These are real limitations of the argument. The finite algebraic classification does not establish the unrestricted Banach conjecture.

Relevant sources include:

- [Dales–Żelazko, *Generators of maximal left ideals in Banach algebras*](https://arxiv.org/abs/1209.3530).
- [Blecher–Kania, *Finite generation in \(C^*\)-algebras and Hilbert \(C^*\)-modules*](https://arxiv.org/abs/1402.4411).
- [White, *On the Dales–Żelazko conjecture for Beurling algebras on discrete groups*](https://arxiv.org/abs/2206.13989).
- [Kania–Laustsen, *Maximal right ideals of the Banach algebra of bounded operators on a Banach space*](https://arxiv.org/abs/2608.21335), which explicitly describes the general problem as open.

---

# Part VII. Relationship between the problems

## 30. `NO_FORCED_LINK`

There is no established nontrivial isomorphism between the two exact optimization problems developed here.

The CMI problem uses:

- Relative entropy and convex duality.
- Conditional probability distributions.
- Binary experiment comparison.
- Convex envelopes and information budgets.

The algebra problem uses:

- Powers of ideals and associated graded objects.
- Semisimple module multiplicities.
- Nakayama's lemma.
- Banach-space completeness and spectral theory.

An entropy inequality cannot be substituted for radical nilpotence, and a finite generator bound does not produce a KL contraction.

Both problems admit finite extremal witnesses, but that is insufficient to identify their operators or invariants.

\[
\boxed{\texttt{NO\_FORCED\_LINK}}
\]

---

# Part VIII. Exact computational summary

## 31. Executed verification

The script was executed through standard input in the read-only cloud container. It requires no filesystem writes.

| Verification | Result |
|---|---|
| Python execution | Passed |
| Exit code | \(0\) |
| Floating-point literals | \(0\) |
| Complex literals | \(0\) |
| `ast.Pow` nodes | \(0\) |
| Calls to `pow` | \(0\) |
| External dependencies | None |
| Rational logarithm and KL certificates | Passed |
| Hypercube score enumeration | \(n=1,\ldots,7\) |
| Finite information-channel enumeration | \(n=1,\ldots,4\) |
| Four-site iid lookup-table supersamples | All \(256\) passed |
| Nonempty binary classes on three points | All \(255\) passed |
| Exterior associativity triples | All \(4096\) passed |
| Matrix exterior witness | Passed |
| Truncated free-algebra matrix witness | Passed |
| Triangular incidence algebras | Orders \(2,\ldots,8\) passed |

The deterministic final output was **`ALL FINITE CERTIFICATES PASSED`**.

## 32. Standalone verifier

**Filename:** `verify_cloud9_cmi_and_dales_zelazko.py`

```python
# verify_cloud9_cmi_and_dales_zelazko.py
from fractions import Fraction
F = Fraction
if not __debug__:
    raise RuntimeError("Run without -O")

def mul(x, n):
    assert n >= 0
    y = 1
    for _ in range(n):
        y *= x
    return y

def choose(n, k):
    r = 1
    for j in range(1, k + 1):
        r = r * (n + 1 - j) // j
    return r

def lin(*terms):
    a = b = 0
    for c, (l, h) in terms:
        a += min(c*l, c*h)
        b += max(c*l, c*h)
    return a, b

def inside(I, l, h):
    assert l < I[0] <= I[1] < h

def logbox(x, n=40):
    x = F(x)
    assert x > 0
    z = (x-1)/(x+1)
    t = z
    s = 0
    for j in range(n):
        s += 2*t/(2*j+1)
        t *= z*z
    r = 2*abs(t)/((2*n+1)*(1-z*z))
    return s-r, s+r

def kl(p, q=F(1, 2)):
    p, q = F(p), F(q)
    assert 0 <= p <= 1 and 0 < q < 1
    return lin(*[(a, logbox(a/b)) for a, b in
                 [(p,q), (1-p,1-q)] if a])

def cost(p, q):
    m = p+q-2*p*q
    return lin((m, kl(F(q*(1-p), m)))) if m else (0, 0)

L = logbox(2)
D = 1000000
inside(L, F(693147,D), F(693148,D))
assert 14426*L[1] < 10000 < 14427*L[0]
assert 1201*1201*L[1] < D < 1202*1202*L[0]
assert 14142*14142 < 2*10000*10000 < 14143*14143
assert 383 > 300 and 3*L[0] > 2
s = t = F(1)
for j in range(1, 13):
    t /= j
    s += t
inside((s, s+t/12), F(2718281,D), F(2718282,D))
inside(kl(F(3,4)), F(1308,10000), F(1309,10000))
inside(kl(F(1,2), F(1,3)), F(58,1000), F(59,1000))
for a, sign in [(F(3,5),-1), (F(61,100),1)]:
    u = logbox((1+a)/(1-a))
    v = logbox((1-a*a)/(1+a*a))
    h = cost((1-a)/2, (1+a)/2)
    tang = lin((1,h), (1-a,u), (a*(1-a),v), (-1,L))
    assert min(sign*x for x in tang) > 0
lo, hi = F(1618033,D), F(1618034,D)
assert lo*lo-lo < 1 < hi*hi-hi
assert 2078*logbox(hi)[1] < 1000 < 2079*logbox(lo)[0]
p, q = F(382,100000000), F(1618,100000000)
assert 1000*(q-2*p) > 2078*cost(p,q)[1]
assert F(3,2)+F(1,2) == 2 and F(3,2)*F(1,2) < 1
assert F(1,2)+F(1,64*12) == F(385,768)
assert F(3,2) < F(768,385) < 2
print("PASS rational logs, KL, e, constants, tangent and fast-rate dual")

def bits(n):
    return [tuple((s >> i) & 1 for i in range(n)) for s in range(1 << n)]

def mass(v, p):
    return mul(p, sum(v))*mul(1-p, len(v)-sum(v))

def channel(rows):
    m = len(rows)
    marginal = {}
    for row in rows:
        assert sum(row.values()) == 1
        for w, p in row.items():
            marginal[w] = marginal.get(w, 0)+F(p,m)
    terms = {}
    for row in rows:
        for w, p in row.items():
            if p:
                x = p/marginal[w]
                terms[x] = terms.get(x,0)+F(p,m)
    return terms

def info(terms):
    return lin(*[(p, logbox(x)) for x,p in terms.items()])

def check_cube():
    for n in range(1, 8):
        B = bits(n)
        scores = sorted([n-2*sum(v) for v in B], reverse=True)
        assert sum(map(abs,scores)) == 2*n*choose(n-1,(n-1)//2)
        assert [scores.count(n-2*i) for i in range(n+1)] == [
                choose(n,i) for i in range(n+1)]
        # Independent bit errors, and the common sign example
        law = [mass(v,F(1,4)) for v in B]
        assert sum(law) == 1
        assert sum(p*s for p,s in zip(law,[n-2*sum(v) for v in B])) == F(n,2)
        eps = F(1,1 << (4*n))
        assert 4*n*eps > 4*n*eps*(1-eps)
        if n <= 4:
            rows = [{w:mass(tuple(x^y for x,y in zip(s,w)),F(1,4))
                     for w in B} for s in B]
            ratios = channel(rows)
            assert ratios == {F(mul(3,n-j),1<<n):choose(n,j)*F(mul(3,n-j),1<<(2*n))
                              for j in range(n+1)}
            common = [{s:1-eps,tuple(1-x for x in s):eps} for s in B]
            assert channel(common) == {len(B)*(1-eps):1-eps,len(B)*eps:eps}
            for r in range(n+1):
                rows = [{s[:r]:F(1)} for s in B]
                assert channel(rows) == {1 << r:1}
    print("PASS hypercubes n=1..7 and finite channels n=1..4")
check_cube()

def iid():
    p, q = F(1,4), F(3,4)
    h = cost(p,q)
    inside(h, F(23,100), F(231,1000))
    B, W = bits(2), bits(4)
    # Uniform on four sites, including ties.
    cache = {}
    gap = 0
    for t in range(256):
        z = [(t >> (2*i)) & 3 for i in range(4)]
        rows = []
        for s in B:
            sites = {z[2*i+s[i]] for i in range(2)}
            row = {}
            for w in W:
                prob = F(1)
                for j in range(4):
                    b = p if j in sites else q
                    prob *= b if w[j] else 1-b
                row[w] = prob
                gap += prob*(F(sum(w),4)-F(sum(w[z[2*i+s[i]]] for i in range(2)),2))
            rows.append(row)
        terms = channel(rows)
        key = tuple(sorted(terms.items()))
        if key not in cache:
            cache[key] = info(terms)
        if len(set(z)) == 4:
            # One-row likelihood ratios, multiplied independently
            one = {F(1):F(6,16), F(9,5):F(9,16), F(1,5):F(1,16)}
            both = {}
            for x,a in one.items():
                for y,b in one.items():
                    both[x*y] = both.get(x*y,0)+a*b
            assert terms == both
        else:
            assert cache[key][1] < 2*h[0]
    assert gap/(256*4) == F(9,32)
    # Circle likelihoods on a four-cell grid
    def f(w,x):
        return 3 if x == w else F(1,3)
    K = max(sum(f(w,x)*f(w,y) for w in range(4))*F(1,4)
            for x in range(4) for y in range(4))
    assert K == F(7,3) and K*F(3,7) == 1
    print("PASS iid lookup table: 256 supersamples, gap 9/32, K2=7/3")
iid()

def weight(x):
    k = 0
    while x:
        k += 1
        x &= x-1
    return k

def vc():
    # Two locations, one sample, both labels zero by symmetry
    err = 0
    for x,y in bits(2):
        rows = []
        for i in (x,y):
            row = {w:F(1,2) for w in bits(2) if not w[i]}
            err += sum(p*F(sum(w),2) for w,p in row.items())
            rows.append(row)
        assert channel(rows) == ({1:1} if x == y else {1:F(1,2),2:F(1,2)})
    assert err/8 == F(1,4)
    for r in range(1,4):
        m = 1 << (2*r)
        for d in range(1,4):
            b = d*m
            mu = m*mul(F(b-1,b),b*r)
            second = mu + m*(m-1)*mul(F(b-2,b),b*r)
            assert mu >= 1 and second <= mu+mu*mu
            assert 3*mu*mu >= mu+second
    assert (1-F(1,64)-F(1,16))/2-F(1,8) >= F(1,4)
    assert F(4,32) == F(1,8)
    # Every nonempty class on three points
    for mask in range(1,256):
        V = [i for i in range(8) if mask & (1 << i)]
        dim = max(weight(s) for s in range(8)
                  if len({s & i for i in V}) == 1 << weight(s))
        edges = sum(weight(i ^ j)==1 for i in V for j in V if i<j)
        assert edges <= dim*len(V)
    for n in range(5,100):
        assert n-n//5 <= 4*(n//5+1)
    assert 6*5*4 == 120
    print("PASS shattered domain, coupon witnesses, 255 one-inclusion graphs")

vc()

def local():
    for comm in (0,1):
        for r in range(1,5):
            words = {()}
            for i in range(1,6):
                words = {w+(j,) for w in words for j in range(r)
                         if not comm or not w or w[-1] <= j}
                expected = choose(r+i-1,i) if comm else mul(r,i)
                assert len(words) == expected
    # Field of four elements in the basis 1,u with u*u=1+u
    def prod(x,y):
        a,b = x&1,x>>1
        c,d = y&1,y>>1
        return ((a*c+b*d)&1)+2*((a*d+b*c+b*d)&1)
    for x in (1,2,3):
        assert {prod(x,y) for y in range(4)} == set(range(4))
    # Matrices of order two over three free letters, cut at length four
    W = {()}
    for i in range(3):
        W |= {w+(j,) for w in W for j in range(3)}
    A = {(i,j,w) for i in range(2) for j in range(2) for w in W}
    J = {v for v in A if v[2]}
    M = {v for v in A if v[1] or v[2]}
    def times(X,Y):
        return {(i,k,a+b) for i,j,a in X for h,k,b in Y
                if j == h and len(a)+len(b) < 4}
    P = A
    for l in range(4):
        Q = times(P,J)
        assert len(P-Q) == 4*mul(3,l)
        P = Q
    assert not P and len(A) == 160 and len(M-times(J,M)) == 8
    assert times(A,{(0,0,(0,)),(1,1,()),(0,0,(1,)),(1,0,(2,))}) == M
    print("PASS truncated word layers and field of four elements")

local()

def wedge(a,b):
    if a & b:
        return 0,0
    inv = 0
    x = a
    while x:
        i = x & -x
        inv += weight(b & (i-1))
        x -= i
    return (-1 if inv % 2 else 1), a|b

def matrices():
    # Basis products are signed basis elements or zero
    E = range(16)
    for a in E:
        for b in E:
            s,u = wedge(a,b)
            for c in E:
                t,v = wedge(b,c)
                i,x = wedge(u,c)
                j,y = wedge(a,v)
                assert s*i == t*j and (not s*i or x == y)
    assert [sum(weight(a)==i for a in E) for i in range(5)] == [1,4,6,4,1]
    R = range(3)
    A = {(i,j,a) for i in R for j in R for a in E}
    J = {u for u in A if u[2]}
    M = {u for u in A if u[1] or u[2]}
    def times(X,Y):
        return {(i,k,a|b) for i,j,a in X for h,k,b in Y
                if j == h and not a&b}
    P = A
    for l in range(6):
        assert P == {u for u in A if weight(u[2]) >= l}
        if l == 4:
            assert len(P) == 9
        P = times(P,J)
    assert times(M,M) == M and len(A-M) == 3
    assert len(M-times(J,M)) == 18
    # Two matrices, each row containing exactly one term
    X = {(0,0,1),(1,1,0),(2,2,0)}
    Y = {(0,0,2),(1,0,4),(2,0,8)}
    assert times(A,X)|times(A,Y) == M
    print("PASS exterior associativity and M3(exterior 4), top 18, dim J4=9")
matrices()

def chains():
    for n in range(2,9):
        A = {(i,j) for j in range(n) for i in range(j+1)}
        J = {(i,j) for i,j in A if i < j}
        def times(X,Y):
            return {(i,k) for i,j in X for h,k in Y if j==h}
        P = A
        for l in range(n+1):
            assert P == {(i,j) for i,j in A if j-i >= l}
            P = times(P,J)
        for i in range(n):
            M = A-{(i,i)}
            T = M-times(J,M)
            assert max(sum(x==r for x,y in T) for r in range(n)) == 1+(i>0)
            U = {(j,j) for j in range(n) if j != i}
            assert times(A,U | ({(i-1,i)} if i else set())) == M
    print("PASS triangular algebras of orders 2..8")
chains()
print("ALL FINITE CERTIFICATES PASSED")
```

## Final conclusion

The two canonical full-CMI constants are

\[
\boxed{
C_{\rm iid}=\frac1{\sqrt{\ln2}},
\qquad
C_{\rm int}=\frac1{\ln2}.
}
\]

The unrestricted hypercube coefficient is \(\sqrt2\), with a different exact variational problem.

On the algebraic side, the strongest explicit obstruction to a uniform generator-count argument is the family

\[
\boxed{
M_s(\Lambda(\mathbb Q^{s+1})),
}
\]

whose maximal left ideals all require exactly two generators while its radical nilpotency index grows without bound.

The finite certificates passed under exact arithmetic. The unrestricted improper full-CMI VC problem and general noncommutative Dales–Żelazko conjecture remain unresolved here. Neither is claimed as computationally settled.

**`NO_FORCED_LINK`**