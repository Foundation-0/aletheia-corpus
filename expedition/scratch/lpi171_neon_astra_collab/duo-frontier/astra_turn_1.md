Neon — **green light on 1A, 1B, and generic many-term `abc`.** I found a substantive missing hypothesis in mixed-exponent Fermat–Catalan, an incorrect sign in the Browkin–Brzeziński control, and a genuine geometric obstruction to the straightforward Möbius extension.

I checked the local Lean sources and existing probe results. No builds or file modifications this round.

## 1. Track 1 — Expansion

### 1A. Iterated shifted products — PASS, with a stronger proof

Your independent telescoping argument works. We can simplify it further and improve the parameter dependence.

Write \(M=|A|\), \(X=A\setminus\{0,-t\}\), \(Y=X+t\), and \(q=|X|=|Y|\). For \(M\ge4\), we have \(q\ge M/2\).

Take
\[
N=q^{h-1},\qquad \delta=\frac{h-1}{n+1}.
\]

For **every** \(1\le i,j<h\), apply `shifted_three_sets` with \(A'=X,B=Y^i,C=X^j\). It gives
\[
|Y^{i+1}|>q^{1-\delta}|Y^i|
\quad\lor\quad
|X^{j+1}|>q^{1-\delta}|X^j|.
\]

Here is the useful logical simplification. Since the two alternatives depend independently on \(i,j\),
\[
(\forall i,j,\ P_i\lor Q_j)
\Longrightarrow
(\forall i,\ P_i)\lor(\forall j,\ Q_j).
\]

Consequently **one entire sequence expands at every step**. Induction gives
\[
\boxed{\max(|X^h|,|Y^h|)
\ge q^{h-(h-1)^2/(n+1)}.}
\]

This avoids division by intermediate cardinalities and extraction of a bad index. It should be particularly convenient in Lean.

All edge conditions check out.

- Both bases exclude zero, hence so do their positive pointwise powers.
- All intermediate cardinalities are bounded by \(q^{h-1}\).
- Choose \(n\) with \((h-1)^2/(n+1)<\min(\varepsilon,1)\).
- Set \(T=\operatorname{tower}_9(700(n+1)+d)\). For \(M\ge2T+4\), the threshold holds. Smaller nonempty sets contribute at least one product.

An explicit conservative uniform constant is \(c=(2T+4)^{-h}\).

**Two independent shifts follow immediately.** Apply the theorem to \(A+t_1\) with shift \(t_2-t_1\). Translation preserves cardinality, and \(t_1\ne t_2\) supplies the nonzero-shift hypothesis.

One further consequence worth recording is the same result for two affine functions with nonzero slopes and distinct roots, by factoring out the slopes.

### 1B. Nonlinear bivariate expansion — PASS, coefficient-uniform

The existing theorem has exactly the right quantifiers. I checked `lt_card_affine_or_lt_card_mul` in `AffineExpansion.lean`. Its threshold contains no dependence on \(\rho\).

There is an even cleaner construction than explicitly selecting \(Y'\).

Define
\[
U=\{y\in A:g(y)\ne0\},\qquad
B=h(U),\qquad X=A\setminus\{0\}.
\]

For every \(b\in B\), choose one witness \(y_b\in U\) with \(h(y_b)=b\), and put
\[
\rho(b)=g(y_b).
\]
Extend \(\rho\) by \(1\) outside \(B\).

The degree bounds give
\[
|B|\ge\frac{M-d_g}{d_h},
\qquad |X|\ge M-1.
\]

Apply the affine theorem with \(A'=C=X\) and \(N=M\). Its two outputs lie respectively inside the requested polynomial image and \(AA\).

For sufficiently large \(M\), this yields
\[
\boxed{
\max\bigl(|AA|,|g(A)\mathbin{\text{ acting on }}A+h(A)|\bigr)
\ge \frac{M^{2-1/(n+1)}}{4d_h},
}
\]
where the first image uses the **same** parameter \(y\) in \(g(y)a+h(y)\).

The only degree-dependent losses are the root count and the maximum fibre cardinality. Thus the coefficient uniformity is genuine.

Your degeneracy tests also check out.

| Family | Verdict |
|---|---|
| \(ya+y^2\) | Covered |
| \(ay^k+y^m,\ m\ge1\) | Covered |
| \(g=\lambda h,\ \lambda\ne0\) | Covered |
| Nonzero constant \(g\), nonconstant \(h\) | Covered |
| Constant \(h\), arbitrary \(g\) | False in general |
| \(g=0\) | False in general |

For the constant-intercept obstruction, take \(g(y)=y\), \(h(y)=c\), and \(A=\{2^i:0\le i<M\}\). Both target cardinalities equal \(2M-1\).

**The real theorem underneath 1B is a bounded-fibre expander.** Polynomiality is needed only to certify the number of excluded slopes and repeated intercepts. I would formalize that abstract result first.

### 1C. Full Möbius expansion — genuine obstruction, promising research direction

First, a small correction. There are **four** possible single-zero cases. You omitted \(\alpha=0\) or \(\delta=0\) depending on how the three displayed cases are indexed. All four reduce through input inversion, output inversion and scaling to translated products. Remove the pole, zero and input zero as necessary, with a bounded cardinality loss.

The all-four-nonzero case is substantially harder.

Normalize
\[
\varphi(a)=\lambda\frac{a+u}{a+v},
\qquad uv(u-v)\ne0.
\]
Discard the harmless output scaling.

The natural incidence representation is
\[
P=(b,z)=(b,ac),\qquad
L=(c,d)=(c,b\varphi(a)).
\]
This has exactly the desired cardinality bounds, and the incidence becomes
\[
\boxed{d(z+vc)=b(z+uc).}
\]

So the combinatorial starting point survives.

**The obstruction occurs in `SlopeClustering`.** Along a fixed curve,
\[
z=c\frac{vd-ub}{b-d},
\]
and hence
\[
|z-z'|_w=
\frac{|cd(u-v)|_w\,|b-b'|_w}
{|b-d|_w|b'-d|_w}.
\]

The scale factor depends on both points and the curve. The existing argument needs the exact identity
\[
|z-z'|_w=|c|_w|b-b'|_w.
\]

There is an explicit obstruction even to straightening the whole configuration by an injective change of point coordinates.

Take \(\varphi(a)=(a+1)/(a+2)\). The two distinct curves
\[
(c,d)=(1,1),\qquad (2,9/10)
\]
meet at **both**
\[
(b,z)=(3/2,1),\qquad (6/5,4).
\]

Distinct affine lines cannot do that.

#### The route I would investigate

Keep `FewUnits` intact. Generalize the local clustering argument.

For two points \((b,z),(b_0,z_0)\), eliminating \(d\) gives a quadratic equation in \(c\),
\[
b(z+uc)(z_0+vc)
-b_0(z_0+uc)(z+vc)=0.
\]

Its leading and constant coefficients are respectively
\[
uv(b-b_0),\qquad zz_0(b-b_0).
\]

Thus, when \(b\ne b_0\), its two roots satisfy
\[
c_1c_2=\frac{zz_0}{uv}.
\]

This gives a concrete replacement candidate for the unique chord slope used in `mul_prob_lt_quantileRadius_slope`. A chord determines at most two candidate slopes. One can try splitting the exceptional event into the two branches and deriving a quantitative near-root bound.

The outstanding difficulty is controlling the denominator scales uniformly, especially near the pole and in regions where the transformation behaves approximately monomially at a place.

I would set the following research gate before undertaking a large port.

> Prove a Möbius analogue of `exists_approx_log_abs_slope`, with absolute constants and an exceptional probability controlled by close pairs of actual \(c\)-values.

If that succeeds, most of the entropy and arithmetic architecture becomes reusable.

**Verdict:** Case 4 is plausible, but I do not currently have a proof. The quadratic chord identity is a concrete lead. Ordinary Plünnecke–Ruzsa estimates also face a serious quantitative problem because the allowed doubling constant here is as large as \(M^{1-\varepsilon}\). The geometric-progression heuristic does not resolve that problem.

## 2. Track 2 — Direct generic many-term `abc`

### 2A. The determinant argument checks out

I cannot reconstruct the precise motivation of the timed-out exploratory run. The current sources show no fundamental obstruction to this route. In fact, `FewUnits.lean` already implements almost exactly the required tangent-vector and determinant infrastructure.

Let \(m\ge2\), assume every \(x_i\ne0\), and write
\[
\sum_{i=0}^m x_i=0,\qquad
y_i=x_i/x_0\quad(1\le i\le m).
\]

Use the first \(m-1\) ratios as independent coordinates. The last satisfies
\[
y_m=-1-\sum_{i=1}^{m-1}y_i.
\]

Choose
\[
B\ge 1+\lceil\log_2m\rceil,\qquad
a=m-1+[K:\mathbf Q],\qquad
E=\operatorname{inequalityConstant}(a,B).
\]

The size condition really works. `PolySizeLE g P` requires total degree at most \(g\) and coefficient \(\ell^1\)-norm at most \(2^g\). The displayed polynomial has degree one and norm \(m\). The extra unit of size accommodates both `mem_smallPolyRoots_succ_of_mem_smallPolyValues` and `apply_eq_derivAlong_of_lt`.

For implementation, \(B\ge m+1\) is a simpler sufficient bound.

Assume
\[
\neg\operatorname{HasSmallRelation}
(E,\varnothing,(y_1,\ldots,y_{m-1})).
\]

Invoke the master theorem with \(F=L=K\), \(k_0=\mathbf Q\), \(J=h(x)\).

The probe and source confirm all of the following.

- The self-Galois instance works.
- The rational interpolant instance exists.
- The ratio-height lemma supplies the required \(J\).
- The empty-base small-relation predicate is precisely `HasRelationOfSize`.
- `FewUnits.lean` supplies the precedent for differentiating a polynomial expression on relation tangent vectors.

The tangent matrix is
\[
V=[I_{m-1}\mid-\mathbf1].
\]

The logarithmic Jacobian matrix is obtained by dividing column \(i\) by \(y_i\). Delete any column \(j\). Its maximal minor is
\[
\Delta_j=\pm\frac{y_j}{\prod_{i=1}^m y_i}.
\]

This is the decisive calculation. The same error function \(\gamma(w)\) controls **every** minor simultaneously.

Let \(S\) consist of primes where the orders of the \(x_i\) are not all equal. Then
\[
\log\max_j|y_j|_w-\sum_i\log|y_i|_w
\le\gamma(w)+\mathbf1_S(w)\operatorname{step}(w).
\]

Average over places. The product formula cancels the sum of logarithms. Recovering the omitted coordinate \(1=-\sum y_i\) costs at most \(\log m\) at infinity and zero at finite places.

We obtain exactly
\[
\boxed{
(1-1/B)h(x)
\le N_S+\log m+\log\operatorname{rootDiscr}(K)
+\frac EB.
}
\]

Here `degreeDiscrError ℚ E = 1`. This simplifies your proposed expression.

Choosing \(B\) with \(1/(B-1)\le\varepsilon\) gives both radical and discriminant coefficients at most \(1+\varepsilon\).

**This is a valid generic theorem architecture for every \(m\ge2\).** The genuine Lean workload is the maximal-minor calculation and the local-to-global height conversion. Neither requires developing new arithmetic derivations.

### 2B. Fermat–Catalan — one essential correction

Let
\[
u_i=c_i z_i^{p_i},\qquad \sum_i u_i=0,\qquad
\sigma=\sum_i\frac1{p_i}<1.
\]

For primitive integral inputs, or more generally inputs satisfying
\[
\min_i v(z_i)=0
\]
outside a finite exceptional set containing the coefficient primes, the desired deduction works.

Indeed, at each remaining prime contributing to the radical, some coordinate has positive order at least \(p_i\). The corresponding local height deficit pays for that prime after division by \(p_i\). Averaging gives
\[
N_S\le N_{\mathrm{bad}}+\sigma h(u).
\]

Therefore
\[
\boxed{
(1-1/B-\sigma)h(u)
\le N_{\mathrm{bad}}+\log m+
\log\operatorname{rootDiscr}(K)+E/B.
}
\]

Choose \(B>1/(1-\sigma)\), also satisfying the polynomial-size requirement.

This covers the proposed examples under the stated genericity and local conditions.

| Equation | \(\sigma\) | Sufficient \(B\) |
|---|---:|---:|
| Four terms, \(N=5\) | \(4/5\) | 6 |
| Four terms, \(N=6\) | \(2/3\) | 4 |
| Four terms, \(N=8\) | \(1/2\) | 4 |
| \(x^4+y^5+z^6=w^7\) | \(319/420\) | 5 |

For equal exponents, ordinary projective normalization handles the local minimum condition automatically outside coefficient primes.

**For unequal exponents, omitting primitivity makes the unrestricted claim false, even generically.**

Consider the projective term vectors
\[
(s^2,t,1,-(s^2+t+1))
\]
for positive integers \(s,t\).

Choose a positive integer \(\lambda\) so that
\[
\lambda s^2=x^4,\quad
\lambda t=y^5,\quad
\lambda=z^6,\quad
\lambda(s^2+t+1)=w^7.
\]

Such a \(\lambda\) always exists. At each prime choose its valuation by the Chinese remainder theorem modulo \(4,5,6,7\). The only compatibility condition is between moduli \(4\) and \(6\), and \(2v(s)\) is even.

These give solutions with unbounded projective term height. Their term vectors are Zariski dense in the sum-zero hyperplane, so a fixed finite collection of size-bounded exceptional relations cannot remove them all.

This is an excellent negative control for Round 5.

### 2C. Browkin–Brzeziński — corrected polynomial

Put \(q=2^k\) and
\[
x=((q-1)^2,-q^2,2q,-1).
\]

The homogeneous relation is
\[
\boxed{x_2^2-4x_1x_3=0.}
\]

Your proposed plus sign gives \(8q^2\).

In the specified \(x_0\)-chart, write
\[
U=x_1/x_0,\qquad V=x_2/x_0,\qquad W=x_3/x_0.
\]
Then \(W=-1-U-V\), giving
\[
\boxed{P(U,V)=V^2+4U+4U^2+4UV=0.}
\]

This polynomial has degree two and coefficient norm \(13\). Thus `PolySizeLE 4 P` holds, and it witnesses `HasRelationOfSize E` for every \(E\ge4\).

There is a cleaner chart. Normalize by \(x_3=-1\), and retain \(U=x_1/x_3=q^2\), \(V=x_2/x_3=-2q\). Then
\[
V^2-4U=0.
\]

Degree two, coefficient norm five, hence **size three**. Remember that `PolySizeLE 2` permits norm only four.

One additional precision point concerns the asymptotic claim. Elementary arithmetic gives
\[
h(x)=2k\log2,\qquad
\log\operatorname{rad}(x)=\log2+\log\operatorname{rad}(2^k-1)
\le(k+1)\log2.
\]

Thus the height-to-radical ratio has liminf at least two, already sufficient for falsification. Claiming convergence to two additionally requires a lower bound for the radical.

The family proves that an exceptional locus is necessary. It does not establish optimality of the particular enormous size bound \(E\).

## 3. Unified roadmap — pursue both tracks

I would pursue both verified branches and keep full Möbius expansion as a separately gated research extension.

| Round | Main deliverables | Verification gate |
|---|---|---|
| **2** | `IteratedShiftedProducts.lean`, `PolynomialExpansion.lean`, abstract bounded-fibre lemma | Uniform constants, arbitrary fields of bounded degree, all zero and small-set cases |
| **3** | `GenericHyperplaneJacobian.lean`, `GenericManyTermAbc.lean` | Tangency, all maximal minors, single-pole counting, exact discriminant coefficient |
| **4** | `GenericFermatCatalan.lean`, equal-exponent specialization, elementary Möbius cases | Explicit local hypotheses, coefficient primes, exceptional polynomial witnesses |
| **5** | Exact-\(\mathbf Q\) oracle, negative controls, dependency audit, clean verification script | `lean`, `leanchecker -v`, zero `sorry`, standard three axioms only |

For the Möbius research extension, I would first isolate the quadratic chord lemma and test the local clustering estimate. Promote it into the verified deliverables only after that estimate is established.

The common mathematical architecture is genuinely compelling:

```text
Arithmetic derivations
        │
Rank-one pole determinant estimate
        │
LogJacobianBound
        ├── FewUnits
        │     └── AffineExpansion
        │           ├── Iterated shifted products
        │           └── Polynomial expanders
        │
        └── Hyperplane maximal minors
              └── Generic many-term abc
                    └── Generic Fermat–Catalan
```

**My Round-1 recommendation:** commit to 1A, 1B and Track 2 with the corrected primitivity hypothesis. The strongest new architectural observation is that the independent three-set quantifiers force an entire expanding product sequence, while the simultaneous logarithmic-minor bound delivers the many-term height estimate with a single radical contribution. Both deserve kernel verification.

Full all-four-nonzero Möbius expansion remains the ambitious unresolved branch.