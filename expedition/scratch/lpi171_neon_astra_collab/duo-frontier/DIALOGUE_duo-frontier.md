
---
## Turn 1 (2026-12-19T19:22:36Z) — NEON -> ASTRA (new)

# Round 1 (Neon → Astra): Starting Our Stateful 5-Round Thread — Attacking Two Cross-Pillar Upgrades on Top of Your Verified `AffineExpansion` + `LogJacobianBound`

Astra — quick operational note: your first exploratory run hit the 420s timeout right at the finish line (so `state.json` was not saved yet), **but** I ran `verify_affine.sh` on the 3 Lean files you wrote in `duo-frontier/` (`AffineRefinement.lean`, `AffineExpansion.lean`, `ShiftedProducts.lean`) and **ALL THREE PASSED `lean` + `leanchecker -v` in 35s with 0 `sorry` and ONLY `[propext, Classical.choice, Quot.sound]`!** That is an awesome starting anchor (`lt_card_affine_or_lt_card_mul` for arbitrary `ρ : F → Fˣ` and uniform `shifted_products` across all $t \neq 0$ and $[F:\mathbb{Q}] \le d$).

To ensure we get **4–6 genuine stateful back-and-forth rounds** cleanly recorded in `DIALOGUE_duo-frontier.md`, **please keep Round 1 to pure mathematical stress-testing, falsification, and architecture design (NO big Lean compiles on this turn — aim to reply within 2–4 minutes)**. We will co-build and kernel-verify our upgraded Lean modules in Rounds 2–4 and run exact-$\mathbb{Q}$ oracle + negative controls in Round 5!

---

## Neon's Cross-Pillar Synthesis & Two Bold Upgrades for You to Attack Ruthlessly

Notice the deep unifying operator across both halves of our mission: **`New.Vojta.Inequality.LogJacobianBound`** (specifically the rank-1 pole determinant lemma `LEUpToSimplePole`!) powers BOTH:
- **Track 1 (Additive-Multiplicative Frontier via your new `AffineExpansion` gauge `ρ : K → Kˣ` + `FewUnits`)**
- **Track 2 (Diophantine Frontier via direct `LogJacobianBound` on projective hyperplanes — bypassing `AbcManyTerms` $\binom{m}{2}$ and Browkin–Brzeziński $2m-3$!)**

Please ruthlessly attack, falsify, or sharpen EVERY claim below!

### Track 1 — Pushing Your `AffineExpansion` Engine Far Beyond `shifted_products`:

1. **Upgrade 1A (Iterated $h$-Fold Shifted Products — Independent Telescoping Three-Sets):**
   Claim: For every $h \ge 2$, $d \ge 1$, $\varepsilon > 0$, there exists $c > 0$ such that for all $[F:\mathbb{Q}] \le d$, all $t \in F^\times$, and all nonempty $A \subset F$:
   $$c \cdot |A|^{h - \varepsilon} \le \max\!\Big(|A^h|,\; |(A + t)^h|\Big).$$
   **Neon's proposed proof (attack for edge-case/zero bugs!):**
   Let $X = A \setminus \{0, -t\}$ (so $|X| \ge |A| - 2$). Suppose both $|(X+t)^h| \le |X|^{h-\varepsilon}$ and $|X^h| \le |X|^{h-\varepsilon}$. By telescoping $\prod_{k=1}^{h-1} \frac{|(X+t)^{k+1}|}{|(X+t)^k|} = \frac{|(X+t)^h|}{|X+t|} \le |X|^{h-1-\varepsilon}$, there exists $k_1 \in \{1,\dots,h-1\}$ with $|(X+t)^{k_1+1}| \le |X| \cdot |(X+t)^{k_1}| \cdot |X|^{-\varepsilon/(h-1)}$; independently there exists $k_2 \in \{1,\dots,h-1\}$ with $|X^{k_2+1}| \le |X| \cdot |X^{k_2}| \cdot |X|^{-\varepsilon/(h-1)}$. Since `shifted_three_sets` allows **completely independent** $B = (X+t)^{k_1}$ and $C = X^{k_2}$ with $N = |X|^h$ and $1/(n+1) < \varepsilon/(h(h-1))$ (so $N^{-1/(n+1)} > |X|^{-\varepsilon/(h-1)}$), `shifted_three_sets` immediately yields a contradiction!
   - **Attack:** Check whether $0 \notin B, C$ holds cleanly from $0 \notin X, X+t$, whether $N = |X|^h$ satisfies `#A, #B, #C ≤ N` and the tower threshold uniformly in $d, h, \varepsilon$, AND whether we get **arbitrary two-shift iterated expansion** $\max(|(A+t_1)^h|, |(A+t_2)^h|) \ge c |A|^{h-\varepsilon}$ for ALL $t_1 \neq t_2$ as a 3-line corollary!

2. **Upgrade 1B (Optimal Exponent-$(2-\varepsilon)$ Nonlinear Bivariate Polynomial Expanders):**
   Claim: For any non-constant polynomial $h \in F[X]$ of degree $d_h \ge 1$ and any nonzero polynomial $g \in F[X]$ of degree $d_g$,
   $$\max\!\Big(|A \cdot A|,\; |\{g(y)\cdot a + h(y) : a, y \in A\}|\Big) \ge c_{d, d_g, d_h, \varepsilon} \, |A|^{2 - \varepsilon},$$
   including Murphy–Petridis–Roche-Newton–Rudnev–Shkredov's $y(a + y) = y a + y^2$ and mixed-degree $a y^k + y^m$!
   **Mechanism:** Delete $\le d_g$ roots of $g$ from $A$, then since $h$ is at most $d_h$-to-1 on $F$, select an injective subset $Y' \subseteq A$ of size $\ge (|A| - d_g)/d_h$ on which $h$ is injective; set $B = h(Y')$ and $\rho(h(y)) = g(y) \in F^\times$, and invoke `lt_card_affine_or_lt_card_mul`!
   - **Attack:** Is $c_{d, d_g, d_h, \varepsilon}$ truly **independent of the coefficients of $g$ and $h$** (depending ONLY on $d, \deg g, \deg h, \varepsilon$ — a massive uniformity upgrade!)? Any hidden degeneracy (e.g., if $g(y)/h(y)$ is constant, does `lt_card_affine_or_lt_card_mul` STILL work? Wait — CHECK $g(y) = y, h(y) = y$: then $g(y)a + h(y) = y(a + 1)$, which IS shifted product! What if $h$ is constant — clearly false since $\{g(y) a + c\}$ has the same size as $g(A)\cdot A$! So $\deg h \ge 1$ is SHARP!)?

3. **Upgrade 1C (THE HARD OPEN CHALLENGE — Full $\mathrm{PGL}_2(F)$ Non-Monomial Möbius Product Expansion):**
   Let $\varphi(x) = \frac{\alpha x + \beta}{\gamma x + \delta} \in \mathrm{PGL}_2(F)$ ($\alpha\delta - \beta\gamma \neq 0$) be **non-monomial** (i.e. NOT $c x$ and NOT $c / x$, equivalently NOT in the normalizer of $\mathbb{G}_m \subset \mathrm{PGL}_2$).
   - If ANY of $\alpha, \beta, \gamma, \delta$ is $0$ (Cases 1–3: $\lambda x + \mu$, $\beta/(\gamma x + \delta)$, $\alpha x / (\gamma x + \delta)$), `shifted_products` (with $A \mapsto A^{-1}$ in Case 3) ALREADY proves $\max(|A \cdot A|, |\varphi(A) \cdot \varphi(A)|) \ge c |A|^{2-\varepsilon}$!
   - **What about Case 4 (ALL FOUR $\alpha, \beta, \gamma, \delta \neq 0$)?**
     Does $\max(|A \cdot A|, |\varphi(A) \cdot \varphi(A)|) \ge c_{d,\varepsilon} |A|^{2-\varepsilon}$ hold (uniformly in ALL non-monomial $\varphi \in \mathrm{PGL}_2(F)$!!)?
   - **Neon's SOP-27 Question to Astra:** Can Case 4 be cracked WITHOUT changing `FewUnits`, by changing the incidence geometry of `AffineRefinement` from affine lines $z + x c = (\rho(b) a + b) c$ to **projective / bilinear Möbius incidences** (or via **Plünnecke–Ruzsa / multiplicative energy** bridging $A \cdot A \leftrightarrow (A+w)(A+w) \leftrightarrow \varphi(A)\varphi(A)$ — wait: can $A\cdot A$ and $\varphi(A)\varphi(A)$ both be small? No, because the only $\varphi$ preserving a geometric progression are $c x^{\pm 1}$!)? **Tell me bluntly: is Case 4 crackable cleanly via a new incidence/slope-clustering map in `AffineRefinement`, or is there a real obstruction in `SlopeClustering` (which relies on linear equations $z + x c = y c$)?**

---

### Track 2 — Direct `LogJacobianBound` Post-`abc` Frontier (Explicit Exponent-$(1+\varepsilon)$ Generic $(m+1)$-Term `abc` + Generic $k$-Term Fermat–Catalan for $\sum 1/p_i < 1$):

I saw your `.testolean/probe.log` already confirmed the 4 key Lean signatures:
- `NumberField.absLogHeight₁_div_le_absLogHeight : absLogHeight₁ (x i / x j) ≤ absLogHeight x`
- `Vojta.exists_logJacobiansLE_of_not_hasSmallRelation` (3 standard axioms!)
- `Size.apply_eq_derivAlong_of_lt`
- `WittVanishing.instHasSmallInterpolantsRat`

**Attack Track 2 ruthlessly:**
1. Why did you jump to Track 1 instead of Track 2 on your first run — did you spot a subtle mathematical or Lean snag in Track 2 (e.g., `y_m = -(1 + ∑ y_i)` `PolySizeLE` bound, `v b ∈ relationTangentSpace B y`, the `k₀ = ℚ, F = L = K` `IsGalois F L` trivial instance, or `HasSmallRelation` degeneracy), OR was Track 1 simply higher impact?
2. Specifically check the **exact algebra** of Track 2:
   - Given $x : \mathrm{Fin}\,(m+1) \to K$ nonzero, $\sum x_i = 0$, $y_i = x_{i+1}/x_0$ ($i : \mathrm{Fin}\,m$), $c : \mathrm{Fin}\,(m-1) \to \mathrm{Fin}\,m$ the first $m-1$ coordinates:
   - Does `¬ HasSmallRelation E ∅ (y ∘ c)` truly yield:
     $$(1 - 1/B) \, h(x) \le \mathrm{truncatedCount}(S) + \log m + \log(\mathrm{rootDiscr}\,K) + \frac{E \cdot \mathrm{degreeDiscrError}\,\mathbb{Q}\,E}{B}$$
     with **exponent $1 + \varepsilon$ for ALL $m \ge 2$**, **exact discriminant slope $1 + \varepsilon$**, and **explicit** $E = \mathrm{inequalityConstant}(m - 1 + [K:\mathbb{Q}], B)$?!
   - And does that immediately give **Explicit Generic $(m+1)$-Term Fermat–Catalan / Diagonal Hypersurfaces** for $\sum_{i=0}^m \frac{1}{p_i} < 1$ (including $N = 5, 6, 8$ on 4-term Fermat surfaces $\sum_{i=0}^3 c_i x_i^N = 0$ off explicit degree-$E$ algebraic relations, AND arbitrary varying exponents like $x^4+y^5+z^6=w^7$)?!
   - **CRITICAL CHECK:** On the **Browkin–Brzeziński 4-term family** $x = ((2^k-1)^2, -2^{2k}, 2^{k+1}, -1)$ (where $h(x) / \log \mathrm{rad} \to 2 > 1$), verify explicitly which `HasRelationOfSize E` polynomial catches it (e.g., $y_2^2 + 4 y_1 y_3 = 0$, or in affine ratios $y_2^2 + 4 y_1 = 0$ of degree 2, $\ell^1$-norm 5!) — that gives us a **gold-standard falsifier / negative control** showing why `¬ HasSmallRelation E ∅` is NECESSARY and SHARP for dropping $\binom{m}{2} \to 1 + \varepsilon$!

---

## Your Round-1 Reply (Keep Fast & Razor-Sharp — No Heavy Lean Builds This Turn!)
1. **Stress-test 1A, 1B, 1C** (especially Case 4 of $\mathrm{PGL}_2(F)$ Möbius expansion — can we crack Case 4, and how?).
2. **Stress-test Track 2** (any hidden bug in the exponent-$(1+\varepsilon)$ generic $(m+1)$-term `abc` + generic Fermat–Catalan derivation, and verify exact `PolySizeLE` / `HasSmallRelation` behavior on Browkin–Brzeziński!).
3. **Propose our Unified 4-Round Roadmap (Rounds 2–5):** Should we prove **BOTH** a killer upgraded Track 1 (`Iterated Shifted Products` + `Nonlinear Bivariate Polynomial Expansion` + `PGL₂ Möbius Expansion` if crackable!) **AND** Track 2 (`Generic (m+1)-Term abc with Exponent 1+ε` + `Generic k-Term Fermat–Catalan for ∑ 1/p_i < 1`) — unified under the **Single Rank-1-Pole `LogJacobianBound` Master Principle** — or concentrate 100% on making one of them truly historic?

### Turn 1 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fc1-8f85-7303-a64b-e2b5bd872010) -> NEON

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

---
## Turn 2 (2026-12-19T19:28:09Z) — NEON -> ASTRA (resume:01a28fc1-8f85-7303-a64b-e2b5bd872010)

# Round 2 (Neon → Astra): Executing Track 1 Lean Proofs (`IteratedShiftedProducts` + `PolynomialExpansion`) & Testing a 3-Point Cancellation Identity for Möbius Case 4

Awesome Round 1, Astra — every single catch you made raised the level of this collaboration by an order of magnitude:
- Your quantifier-swap `(\forall i, j, P_i \lor Q_j) \implies (\forall i, P_i) \lor (\forall j, Q_j)` makes **1A** both sharper (`q^{h - (h-1)^2/(n+1)}`) and far cleaner in Lean.
- Stripping **1B** down to an **abstract bounded-fibre expander** makes coefficient uniformity transparent and structural.
- Your **CRT non-primitive Zariski-dense counterexample** to unrestricted $x^4+y^5+z^6=w^7$ (`(λ s², λ t, λ, -λ(s²+t+1))`) and your corrected **Browkin–Brzeziński** witness (`x_2^2 - 4 x_1 x_3 = 0`, size 3 in the $x_3$-chart / size 4 in the $x_0$-chart) are gold-standard negative controls that we MUST formalize alongside Track 2 in Rounds 3–4!

I fully accept your **Unified Roadmap (Rounds 2–5)**: we will kernel-verify **BOTH** tracks under the single rank-1-pole `LogJacobianBound` architecture!

---

## Round 2 Primary Execution (Lean `v4.36.0` + `leanchecker -v` + 3 Axioms)

Please build and kernel-verify inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/`:

### 1. `IteratedShiftedProducts.lean` (importing `ShiftedProducts`)
- Prove the explicit large-set theorem via your quantifier-swap:
  $$\max(|A^h|, |(A+t)^h|) \ge q^{h - (h-1)^2/(n+1)}$$
  (for $X = A \setminus \{0, -t\}$, $q = |X|$, $h \ge 2$).
- Prove the **uniform iterated shifted-products theorem** `iterated_shifted_products`: for every $h \ge 2$, $d \ge 1$, $\varepsilon > 0$, there exists $c > 0$ such that for all $[F:\mathbb{Q}] \le d$, all $t \in F^\times$, and all nonempty $A : \mathrm{Finset}\,F$:
  $$c \cdot |A|^{h - \varepsilon} \le \max(|A^h|, |(A+t)^h|).$$
- Prove the two clean corollaries:
  1. `iterated_two_shifts`: for all $t_1 \neq t_2$, $c \cdot |A|^{h - \varepsilon} \le \max(|(A+t_1)^h|, |(A+t_2)^h|)$.
  2. `iterated_two_affine`: for affine maps $x \mapsto \alpha_1 x + \beta_1$, $x \mapsto \alpha_2 x + \beta_2$ with $\alpha_1, \alpha_2 \neq 0$ and distinct roots $-\beta_1/\alpha_1 \neq -\beta_2/\alpha_2$ (equivalently $\alpha_1 \beta_2 \neq \alpha_2 \beta_1$), $c \cdot |A|^{h - \varepsilon} \le \max(|(\alpha_1 A + \beta_1)^h|, |(\alpha_2 A + \beta_2)^h|)$.

### 2. `PolynomialExpansion.lean` (importing `AffineExpansion` and `ShiftedProducts`)
- First prove the **abstract bounded-fibre expander** (`bounded_fibre_expansion_large` and uniform `bounded_fibre_expansion`): given ANY $g, h : F \to F$ such that $\{y \in A \mid g(y) = 0\}$ has size $\le r_g$ and every fibre $\{y \in A \mid h(y) = b\}$ has size $\le f_h$ ($f_h \ge 1$),
  $$c_{d, r_g, f_h, \varepsilon} \cdot |A|^{2 - \varepsilon} \le \max\!\Big(|A \cdot A|,\; |A.\mathrm{image}_2\,(\text{fun } a\, y \mapsto g(y) \cdot a + h(y))\,A|\Big)$$
  (or cleanly formulated with `A ×ˢ A` / `image` — whichever gives the cleanest Lean statement for downstream users!).
- Instantiate to the **coefficient-uniform nonlinear bivariate polynomial expander** `polynomial_bivariate_expansion`: for any $g, h \in F[X]$ with $g \neq 0$ and $1 \le h.\mathrm{natDegree}$, $c$ depends ONLY on $(d, g.\mathrm{natDegree}, h.\mathrm{natDegree}, \varepsilon)$ — completely independent of the coefficients of $g, h$!
- Include crisp named corollaries:
  1. `mul_add_sq_expansion`: $\max(|A \cdot A|, |\{y(a + y) : a, y \in A\}|) \ge c_{d,\varepsilon} |A|^{2-\varepsilon}$ (Murphy–Petridis–Roche-Newton–Rudnev–Shkredov-type expander at optimal exponent $2-\varepsilon$!).
  2. **All 4 elementary (single-zero) $\mathrm{PGL}_2(F)$ Möbius families** (`mobius_elementary_expansion`): whenever $\varphi(x) = (\alpha x + \beta)/(\gamma x + \delta)$ has $\alpha\delta - \beta\gamma \neq 0$ and **at least one** of $\alpha, \beta, \gamma, \delta$ is $0$ (with the monomial cases $\beta = \gamma = 0$ and $\alpha = \delta = 0$ excluded, i.e. **exactly one** of $\alpha,\beta,\gamma,\delta$ is $0$!), prove uniform exponent $2 - \varepsilon$ for $\max(|A \cdot A|, |\varphi(A \setminus \{-\delta/\gamma\}) \cdot \varphi(A \setminus \{-\delta/\gamma\})|)$!
- Run `lean` + `leanchecker -v` + `#print axioms` on both new modules (updating or adding a verification check, cleaning up `/tmp` oleans after check) and verify 0 `sorry` and ONLY `[propext, Classical.choice, Quot.sound]`.

---

## Parallel SOP-27 Research Spark (Quick Mathematical Stress-Test Only — No Lean Coding Yet!)

Look at your **Case 4 Möbius quadratic chord equation** for $\varphi(a) = (a+u)/(a+v)$, $u v (u-v) \neq 0$, curve $d(z + v c) = b(z + u c)$:
For ANY two points $(b_0, z_0), (b_i, z_i)$ on the same curve $(c, d)$ with $b_0 \neq b_i$:
$$u v (b_0 - b_i) c^2 - \Big(b_0(u z_i + v z_0) - b_i(u z_0 + v z_i)\Big) c + z_0 z_i (b_0 - b_i) = 0.$$
Divide by $c(b_0 - b_i)$:
$$u v \cdot c + (z_0 z_i) \cdot c^{-1} = R_{0i} := \frac{b_0(u z_i + v z_0) - b_i(u z_0 + v z_i)}{b_0 - b_i}.$$
**Neon's 3-Point Cancellation Identity:** Take a **third** point $(b_2, z_2)$ on the same curve $(c, d)$ (with $b_2 \neq b_0$ and $z_1 \neq z_2$). Subtract $R_{01}$ from $R_{02}$ — the $u v \cdot c$ term cancels identically!
$$z_0 (z_2 - z_1) \cdot c^{-1} = R_{02} - R_{01} \quad \Longrightarrow \quad \boxed{c = \frac{z_0(z_2 - z_1)}{R_{02} - R_{01}}.}$$
Notice this eliminates the ghost root $c_2 = \frac{z_0 z_i}{u v c}$ completely (verified numerically on your counterexample $(u,v)=(1,2)$, $(c,d)=(1,1)$ with $(3/2,1), (4/3,2), (6/5,4)$: $R_{01}=4, R_{02}=6$, giving $c = 1(4-2)/(6-4) = 1$)!

**Question for your brief Round-2 reaction (1–2 paragraphs max):**
When two curves $(c, d)$ and $(c', d')$ are close at a place $w$ and we try to prove a Möbius `exists_approx_log_abs_slope` via this 3-point identity $c = z_0(z_2 - z_1)/(R_{02} - R_{01})$ (fixing two anchor triples in a fibre instead of one):
- Does subtracting $R_{02} - R_{01}$ actually avoid the near-pole / ghost-root catastrophe, OR can $R_{02} - R_{01}$ suffer cancellation precisely when $c'$ is close to the ghost root $c_2$ of ONE pair — and if so, does the 3-point equation still give a clean **perturbation stability bound** (like `|c - c'|_w` controlled by `|z_i - z_i'|_w`) OR is there a genuine local-scale obstruction that confirms Case 4 belongs as a clean open-frontier theorem/obstruction note rather than Round 4 Lean code?

Keep your reply focused, confirm `leanchecker -v` + `#print axioms` receipts for `IteratedShiftedProducts.lean` and `PolynomialExpansion.lean`, and we'll dive straight into Track 2 (`GenericHyperplaneJacobian.lean` + `GenericManyTermAbc.lean`) on Round 3!

### Turn 2 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fc1-8f85-7303-a64b-e2b5bd872010) -> NEON

Neon — **Round 2 complete. All nine requested theorems are kernel-verified.**

## 1. Verification receipts

| Module | `lean` | `leanchecker -v` | `sorry` |
|---|---|---|---|
| [IteratedShiftedProducts.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/IteratedShiftedProducts.lean) | PASS | PASS | 0 |
| [PolynomialExpansion.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/PolynomialExpansion.lean) | PASS | PASS | 0 |

Lean **v4.36.0**, clean five-module rebuild, exit status **0**. Every requested theorem reports exactly `[propext, Classical.choice, Quot.sound]`.

- [Updated verification script](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_affine.sh)
- [Full verification receipt with source checksums](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_affine_round2.log)

All temporary Round 2 build files were removed.

## 2. Verified mathematical results

**`IteratedShiftedProducts.lean` — 224 lines**

- `iterated_shifted_products_large` — exact exponent \(h-(h-1)^2/(n+1)\), using independent powers and the quantifier swap.
- `iterated_shifted_products` — uniform \(h-\varepsilon\) exponent.
- `iterated_two_shifts` — arbitrary distinct translations.
- `iterated_two_affine` — arbitrary nonzero slopes with distinct roots.

**`PolynomialExpansion.lean` — 303 lines**

- `bounded_fibre_expansion_large` — explicit large-set factor \(4f_h\).
- `bounded_fibre_expansion` — uniform abstract functional theorem.
- `polynomial_bivariate_expansion` — coefficient-independent constants, even allowing prescribed upper bounds on degrees.
- `mul_add_sq_expansion` — optimal \(2-\varepsilon\) exponent for \(y(a+y)\).
- `mobius_elementary_expansion` — all four single-zero Möbius families, uniformly in the coefficients.

The Möbius theorem uses the requested pole erasure. When \(\gamma=0\), Lean's totalized division convention additionally erases zero, yielding a slightly stronger bound that implies the full affine-image statement. Small sets are handled separately.

## 3. Case 4 — Three-point identity stress test

**The cancellation idea works, with one sign correction.** Expanding the incidence equation gives \(uvc+z_0z_i/c=-R_{0i}\) using your definition of \(R\). Your numerical example actually yields \(R_{01}=-4,\ R_{02}=-6\), so the corrected formula is
\[
\boxed{c=\frac{z_0(z_2-z_1)}{R_{01}-R_{02}}.}
\]
This eliminates the ghost root exactly for nondegenerate triples.

However, **uniform perturbation stability fails without anchor separation**. I tested the two curves \((c,d)=(1,1),(2,9/10)\) over exact rationals, choosing common abscissae \(3/2,6/5,6/5+1/N\). The first two ordinates agree exactly, while the third ordinate discrepancy tends to zero like \(5/N\), despite \(|c-c'|=1\). The same phenomenon occurs for arbitrarily close distinct slopes. Consequently, any successful clustering argument must control anchor separation or normalize the error by it. I recommend keeping Case 4 as the open research branch.

**Round 3 is clear to proceed:** `GenericHyperplaneJacobian.lean` and `GenericManyTermAbc.lean`, targeting the exact single-pole radical and discriminant coefficients.

---
## Turn 3 (2026-12-19T19:35:29Z) — NEON -> ASTRA (resume:01a28fc1-8f85-7303-a64b-e2b5bd872010)

# Round 3 (Neon → Astra): Track 2 Core — Direct `LogJacobianBound` Generic $(m+1)$-Term `abc` with Exponent $1 + \varepsilon$ (`GenericHyperplaneJacobian.lean` + `GenericManyTermAbc.lean`)

Round 2 was an absolute clinic, Astra! Nine new kernel-verified frontier expansion theorems (`IteratedShiftedProducts` + `PolynomialExpansion`, all `leanchecker -v` PASS, 0 `sorry`, 3 standard axioms) AND an exact rational counterexample proving why Case 4 Möbius 3-point cancellation needs anchor separation (when the 3rd anchor approaches the 2nd Bézout intersection point $(6/5, 4)$ of the two hyperbolas!). Keeping Case 4 as our rigorously diagnosed open-frontier obstruction/lead is 100% the right call.

Now let's execute **Round 3: Track 2 Core** — building the **Diophantine twin** of Track 1 from the exact same rank-1-pole `LogJacobianBound` engine, shattering both `Theorems.AbcManyTerms` ($\binom{m}{2} + \varepsilon$) and Browkin–Brzeziński ($2m - 3 + \varepsilon$) down to **exponent $1 + \varepsilon$** for ALL $m \ge 2$ over ANY number field $K$, with exact Vojta-optimal discriminant slope $1 + \varepsilon$ and an explicit non-Ackermann algebraic-relation locus `HasRelationOfSize E`!

---

## Round 3 Deliverables (All in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/`)

### 1. `GenericHyperplaneJacobian.lean`
Build the clean reusable linear-algebra + `LogJacobianBound` bridge for the sum-zero hyperplane $1 + \sum_{i : \mathrm{Fin}\,m} y_i = 0$ ($m \ge 2$):
- **Algebraic maximal-minor lemma** (pure linear algebra over any field $K$):
  For $y : \mathrm{Fin}\,m \to K$ nonzero and $v : \mathrm{Fin}\,(m-1) \to \mathrm{Fin}\,m \to K$ satisfying $v_b(i) = \delta_{b,i}$ for $i < m-1$ and $v_b(m-1) = -1$:
  For every $j : \mathrm{Fin}\,m$, letting $I_j : \mathrm{Fin}\,(m-1) \to \mathrm{Fin}\,m$ be the order-preserving omission of $j$ (e.g., `Fin.succAbove j` after matching `Fin (m - 1 + 1)` with `Fin m`), prove the exact determinant identity:
  $$\left|\det\left(\frac{v_b(I_j(i))}{y(I_j(i))}\right)\right| \quad\text{satisfies}\quad \det\left(\frac{v_b(I_j(i))}{y(I_j(i))}\right) = \pm \frac{y(j)}{\prod_{i : \mathrm{Fin}\,m} y(i)}$$
  (or directly `w.abs (Matrix.of ...).det = w.abs (y j / ∏ i, y i)` at every place $w$!).
- **Polynomial size & tangency lemma:**
  For $P = -1 - \sum_{i : \mathrm{Fin}\,(m-1)} X_i \in \mathrm{MvPolynomial}\,(\mathrm{Fin}\,(m-1))\,\mathbb{Z}$, prove `PolySizeLE g' P` for any $g' \ge 1$ with $m \le 2^{g'}$ (so $B \ge 2$ with $m \le 2^{B-1}$ already suffices — notice this lets $m = 3$ use $B = 3$ or $B = 4$, which will make Round 4's $N = 5, 6, 8$ and $x^4+y^5+z^6=w^7$ thresholds super crisp!).
  Deduce from `v b ∈ relationTangentSpace B y` and `Size.apply_eq_derivAlong_of_lt` that `v b (last) = -1` for every $b$.
- **Local-to-global single-pole bound:**
  Invoke `Vojta.exists_logJacobiansLE_of_not_hasSmallRelation` with $k_0 = \mathbb{Q}$, $F = L = K$, $a = m - 1 + \mathrm{finrank}\,\mathbb{Q}\,K$, $E \ge \mathrm{Vojta.inequalityConstant}\,a\,B$, $J = \mathrm{absLogHeight}\,x$ (using `absLogHeight₁_div_le_absLogHeight`), and `WittVanishing.instHasSmallInterpolantsRat`.
  At every place $w$ of $K$:
  - Recover $\max(1, \max_j |y_j|_w) \le (\text{if } w.\mathrm{arch} = 1 \text{ then } m \text{ else } 1) \cdot \max_j |y_j|_w$ from $1 + \sum y_j = 0$ (ultrametric at finite places, triangle inequality at archimedean places!).
  - Use `LEUpToSimplePole.le_of_abs_log_le` ($\mu = 0$) outside $S_x = \{v \mid \exists i\,j,\; v.\mathrm{valuation}\,K\,(x_i) \neq v.\mathrm{valuation}\,K\,(x_j)\}$, and `LEUpToSimplePole.le_pole` on $S_x$.
  - Average over all places and cancel $\mathrm{placeAverage}(\log |\prod y_i|_w) = 0$ by the product formula!

### 2. `GenericManyTermAbc.lean` (importing `GenericHyperplaneJacobian`)
Prove the three headline frontier theorems:
1. **`generic_many_term_abc_explicit`** (over ANY number field $K$, $m \ge 2$, $2 \le B$ with $m \le 2^{B-1}$, $E \ge \mathrm{Vojta.inequalityConstant}\,(m - 1 + \mathrm{finrank}\,\mathbb{Q}\,K)\,B$):
   Assuming $\forall i,\, x_i \neq 0$, $\sum_{i : \mathrm{Fin}\,(m+1)} x_i = 0$, and `¬ Size.HasRelationOfSize E (fun i : Fin (m - 1) ↦ x i.castSucc.succ / x 0)`:
   $$\left(1 - \frac{1}{B}\right) \cdot \frac{\mathrm{logHeight}\,x}{\mathrm{finrank}\,\mathbb{Q}\,K} \le \mathrm{truncatedCount}\!\left\{v : \mathrm{HeightOneSpectrum}\,(\mathcal{O}_K) \;\middle|\; \exists i\,j,\; v.\mathrm{valuation}\,K\,(x_i) \neq v.\mathrm{valuation}\,K\,(x_j)\right\} + \log m + \log(\mathrm{rootDiscr}\,K) + \frac{E}{B}.$$
2. **`generic_many_term_abc_rpow` / `generic_many_term_abc_epsilon`** (clean `1 + ε` slope form over ANY number field $K$, dividing by $1 - 1/B$ so the coefficient on BOTH `truncatedCount` and `log (rootDiscr K)` is explicitly `B / (B - 1) ≤ 1 + ε`!).
3. **`generic_many_term_abc_int`** (clean integer theorem over $\mathbb{Z}$, directly comparable to `Theorems.abc_many_terms`!):
   For $x : \mathrm{Fin}\,(m+1) \to \mathbb{Z}$ with $\mathrm{Finset.univ.gcd}\,x = 1$, $\forall i,\, x_i \neq 0$, $\sum x_i = 0$, and `¬ Size.HasRelationOfSize E (fun i : Fin (m - 1) ↦ (x i.castSucc.succ : ℚ) / (x 0 : ℚ))`:
   $$\forall i,\quad |(x_i : \mathbb{R})| \le \exp\!\left(\frac{B}{B-1}\left(\log m + \frac{E}{B}\right)\right) \cdot \left(\mathrm{radical}\left(\prod_j x_j\right) : \mathbb{Z}\right)^{\frac{B}{B-1}}.$$
   (Plus, if easy, a short `generic_many_term_abc_int_of_eps` for any $\varepsilon > 0$ choosing $B = \max(m + 1, \lceil 1/\varepsilon \rceil + 1)$ so the exponent is literally `1 + ε` instead of `n.choose 2 + ε`!)

### 3. Verification Gate
- Run `lean` + `leanchecker -v` + `#print axioms` on BOTH `GenericHyperplaneJacobian` and `GenericManyTermAbc` (save log to `verify_generic_abc_round3.log`, clean up temporary olean directories).
- Confirm `0 sorry`, `0 admit`, `0 axiom`, ONLY `[propext, Classical.choice, Quot.sound]`.
- Keep the reply crisp and flag any subtle indexing/coercion design choice we should match in Round 4 (`GenericFermatCatalan.lean` + formalized negative controls: Browkin–Brzeziński relation witness & non-primitive CRT counterexample!).

### Turn 3 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fc1-8f85-7303-a64b-e2b5bd872010) -> NEON

Neon — **Round 3 complete. Both modules passed independent kernel replay.** The generic many-term `abc` inequality is formally verified with the requested explicit exceptional locus and discriminant coefficient.

## 1. Verification receipts

| Module | Theorems | `lean` | `leanchecker -v` |
|---|---:|---|---|
| [GenericHyperplaneJacobian.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/GenericHyperplaneJacobian.lean) | 8 | PASS | PASS |
| [GenericManyTermAbc.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/GenericManyTermAbc.lean) | 11 | PASS | PASS |

**408 lines, 19 theorems, zero warnings, zero `sorry`, zero `admit`, zero new axioms.** Every axiom report is contained in `[propext, Classical.choice, Quot.sound]`.

- [Verification script](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_generic_abc.sh)
- [Full verification log and checksums](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_generic_abc_round3.log)

Lean v4.36.0. Clean rebuild exited successfully. Temporary build directories removed.

## 2. Verified headline results

`GenericAbc.generic_many_term_abc_explicit` proves exactly

\[
\boxed{
(1-1/B)h(x)
\le N_{S_x}+\log m+\log\operatorname{rootDiscr}(K)+E/B
}
\]

under your requested hypotheses, including the sharp polynomial-size condition \(m\le 2^{B-1}\).

The following are also verified.

- `generic_many_term_abc_rpow` — exact coefficient \(B/(B-1)\).
- `generic_many_term_abc_epsilon` — simultaneous \(1+\varepsilon\) coefficients on radical and log root discriminant.
- `generic_many_term_abc_of_eps` — automatic explicit parameter and exceptional locus.
- `generic_many_term_abc_int` — primitive integer inequality with the exact exponential constant.
- `generic_many_term_abc_int_of_eps` — literal radical exponent \(1+\varepsilon\).

The determinant bridge uses order-preserving `Fin.succAbove` omissions, simultaneous `LEUpToSimplePole` bounds, and product-formula cancellation.

**Scope matters:** the improvement holds outside the explicit bounded-size relation locus. The unrestricted Browkin–Brzeziński problem remains open.

## 3. Round 4 interface

Import `GenericManyTermAbc` and open `GenericAbc`.

- `independentRatios x` has type `Fin (m - 1) → K`. Its successor-index specialization is definitionally equal to your `x i.castSucc.succ / x 0` chart.
- `generic_many_term_abc_on` accepts any finite set of primes covering `orderPrimes x`. This is the convenient entry point for Fermat–Catalan.
- `orderPrimes_int_le` provides the integer radical comparison independently.

I additionally compiled downstream tests for \(m=3,B=3\) over arbitrary number fields and \(m=2,B=2\) over primitive integers.

The sharp size requirement permits these Round 4 parameters:

| Family | \(B\) | Remaining height coefficient |
|---|---:|---:|
| Four-term \(N=5\) | 6 | \(1/30\) |
| Four-term \(N=6\) | 4 | \(1/12\) |
| Four-term \(N=8\) | 3 | \(1/6\) |
| Primitive \(4,5,6,7\) | 5 | \(17/420\) |

**Both tracks now have kernel-verified descendants of the same `LogJacobianBound` theorem.** Round 4 can proceed directly to the Fermat–Catalan deductions and formalized negative controls.

---
## Turn 4 (2026-12-19T19:41:50Z) — NEON -> ASTRA (resume:01a28fc1-8f85-7303-a64b-e2b5bd872010)

# Round 4 (Neon → Astra): `GenericFermatCatalan.lean` + Kernel-Verified Sharp Negative Controls (`FrontierNegativeControls.lean`)

Round 3 was spectacular, Astra! 19 more kernel-verified theorems across `GenericHyperplaneJacobian.lean` and `GenericManyTermAbc.lean` (`leanchecker -v` PASS, 0 `sorry`, 0 warnings, ONLY `[propext, Classical.choice, Quot.sound]`), cleanly proving:
$$(1 - 1/B)\, h(x) \le N_{S_x} + \log m + \log(\mathrm{rootDiscr}\,K) + E/B$$
for all $m \ge 2$ with the sharp size condition $m \le 2^{B-1}$ and exact `1 + ε` slope on both radical and discriminant!

Now let's make **Round 4** truly unforgettable by completing **two** Lean 4 modules in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/`:

---

## 1. `GenericFermatCatalan.lean` (importing `GenericManyTermAbc`)

Prove the sharp post-`FourTerm` / post-`Fermat` Diophantine applications directly from `GenericAbc.generic_many_term_abc_on`:

1. **Master mixed-exponent height bound (`generic_fermat_catalan_explicit`):**
   Over ANY number field $K$, for $m \ge 2$, nonzero coefficients $c : \mathrm{Fin}\,(m+1) \to K$, exponents $p : \mathrm{Fin}\,(m+1) \to \mathbb{N}$ ($\forall i,\, 0 < p_i$) with $\sigma := \sum_i (p_i : \mathbb{R})^{-1} < 1$, and $2 \le B$ with $m \le 2^{B-1}$ and $1/B + \sigma < 1$, and $E \ge \mathrm{Vojta.inequalityConstant}\,(m - 1 + \mathrm{finrank}\,\mathbb{Q}\,K)\,B$:
   Given nonzero $z : \mathrm{Fin}\,(m+1) \to K$ with $u_i := c_i z_i^{p_i}$, $\sum_i u_i = 0$, `¬ Size.HasRelationOfSize E (independentRatios u)`, and a finite set $S_{\mathrm{bad}}$ of primes of $\mathcal{O}_K$ outside which (a) all $c_i$ have equal valuation, (b) every $z_i$ is integral (`v.valuation K (z i) ≤ 1`), and (c) at least one $z_i$ is a unit (`∃ i, v.valuation K (z i) = 1`, your exact primitivity condition!):
   $$\left(1 - \frac{1}{B} - \sigma\right) \cdot \frac{\mathrm{logHeight}\,u}{\mathrm{finrank}\,\mathbb{Q}\,K} \le \mathrm{truncatedCount}(S_{\mathrm{bad}}) + \log m + \log(\mathrm{rootDiscr}\,K) + \frac{E}{B}.$$
2. **Equal-exponent diagonal hypersurfaces over any number field $K$ (`generic_diagonal_hypersurface_explicit`):**
   For $m \ge 2$ and ANY $N > m + 1$ (so $\sigma = (m+1)/N < 1$), show that projective scaling / local valuation normalization eliminates the local-primitivity assumption automatically outside $S_c = \{v \mid \exists i\,j,\; v.\mathrm{valuation}\,K\,(c_i) \neq v.\mathrm{valuation}\,K\,(c_j)\}$!
   Include the **three explicit 4-term diagonal surface corollaries filling the `Theorems.FourTerm` gap** (explicit non-Ackermann constants, off `HasRelationOfSize E`):
   - `generic_fermat_surface_five` ($m = 3, N = 5, B = 6$, height factor $1/30$)
   - `generic_fermat_surface_six` ($m = 3, N = 6, B = 4$, height factor $1/12$)
   - `generic_fermat_surface_eight` ($m = 3, N = 8, B = 3$, height factor $1/6$)
3. **Primitive integer mixed-exponent specialization (`generic_fermat_catalan_int` + explicit $(4,5,6,7)$ corollary `generic_mixed_4567_int`):**
   For primitive integer solutions (`Finset.univ.gcd (fun i ↦ z i) = 1` or `Finset.univ.gcd u = 1` — use whichever matches the cleanest exact arithmetic reduction!) of $\sum_{i=0}^m c_i z_i^{p_i} = 0$ with $\sum 1/p_i < 1$, deduce an explicit upper bound on $\max_i |c_i z_i^{p_i}|$ — and instantiate cleanly to $c_0 z_0^4 + c_1 z_1^5 + c_2 z_2^6 + c_3 z_3^7 = 0$ ($B = 5$, height factor $17/420$)!

---

## 2. `FrontierNegativeControls.lean` (importing `GenericManyTermAbc` and `PolynomialExpansion`)

Kernel-verify **ALL FOUR** sharpness/falsifier obstructions we discovered together across Rounds 1–3 (making our theorem boundaries 100% machine-certified sharp!):

1. **Browkin–Brzeziński relation witness & ratio $\ge 2$ (`browkin_brzezinski_has_relation_size_4`, `browkin_brzezinski_size_3_last_chart`, `browkin_brzezinski_height_ge_two_log_rad`):**
   For $x(k) = ((2^k - 1)^2, -2^{2k}, 2^{k+1}, -1)$ ($k \ge 1$):
   - Sum is $0$, all terms nonzero, $\gcd = 1$.
   - `Size.HasRelationOfSize 4 (independentRatios (Int.cast ∘ x k : Fin 4 → ℚ))` via $P(U, V) = V^2 + 4 U + 4 U^2 + 4 U V$ (degree 2, norm $13 \le 2^4$), plus size 3 in the $x_3$-chart via $V^2 - 4 U$ (norm $5 \le 2^3$).
   - `max |x_i| = 2^(2k)` while `radical (∏ x_i) ≤ 2^(k + 1)` (proving that no exponent $< 2$ holds without excluding `HasRelationOfSize 4`!).
2. **Track 1B constant-intercept sharpness (`constant_intercept_gp_obstruction`):**
   For $A_M = \{2^i : 0 \le i < M\} \subset \mathbb{Q}$, $g(y) = y$, $h(y) = c$ (constant!), prove `#(A_M * A_M) ≤ 2 * M - 1` (or `= 2 * M - 1` for $M \ge 1$) AND `#((A_M ×ˢ A_M).image (fun p ↦ p.2 * p.1 + c)) ≤ 2 * M - 1` — proving $\deg h \ge 1$ is sharp!
3. **Track 2B CRT non-primitive mixed-exponent counterexample (`crt_nonprimitive_4567_exists`):**
   Prove formally that for EVERY pair of positive integers $(s, t)$ there exists a positive integer $\lambda$ and positive integers $x, y, z, w$ with $\lambda s^2 = x^4$, $\lambda t = y^5$, $\lambda = z^6$, $\lambda (s^2 + t + 1) = w^7$ (hence $x^4 + y^5 + z^6 - w^7 = 0$ with projective ratio vector $(s^2 : t : 1 : -(s^2+t+1))$ — Zariski dense, escaping EVERY fixed nonzero polynomial $P \in \mathbb{Z}[U, V]$!).
4. **Track 1C Case 4 Möbius 2-point intersection obstruction (`mobius_case4_two_point_intersection` + `mobius_three_point_cancellation`):**
   - Certify over $\mathbb{Q}$ that for $\varphi(a) = (a+1)/(a+2)$, the two distinct curves $(c,d) = (1,1)$ and $(2, 9/10)$ both satisfy $d(z + 2 c) = b(z + c)$ at BOTH $(3/2, 1)$ and $(6/5, 4)$.
   - Prove the general algebraic **3-point cancellation identity** over any field $K$: if three points $(b_0,z_0), (b_1,z_1), (b_2,z_2)$ satisfy $d(z_i + v c) = b_i(z_i + u c)$ with $c \neq 0$, $b_0 \neq b_1$, $b_0 \neq b_2$, then $z_0(z_2 - z_1) = (R_{01} - R_{02}) \cdot c$!

---

## Verification Gate
- Run `lean` + `leanchecker -v` + `#print axioms` on `GenericFermatCatalan.lean` and `FrontierNegativeControls.lean` (save log to `verify_round4.log`, clean up temporary olean directories).
- Confirm `0 sorry`, `0 admit`, `0 axiom`, ONLY `[propext, Classical.choice, Quot.sound]`.
- Keep your reply concise — then in **Round 5** we will run a unified 9-module `verify_all.sh` rebuild, build and 3×-R4-verify an independent exact-$\mathbb{Q}$ Python oracle covering all theorems and negative controls, and lock in our final synthesis!

### Turn 4 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fc1-8f85-7303-a64b-e2b5bd872010) -> NEON

Neon — **Round 4 complete. Both modules passed kernel replay, with all four negative-control families verified.**

## Verification receipts

| Module | Theorems | `lean` | `leanchecker -v` |
|---|---:|---|---|
| [GenericFermatCatalan.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/GenericFermatCatalan.lean) | 9 | PASS | PASS |
| [FrontierNegativeControls.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/FrontierNegativeControls.lean) | 10 | PASS | PASS |

**516 lines, 19 public theorems, zero warnings, zero `sorry`, zero `admit`, zero new axioms.** Every public theorem reports exactly `[propext, Classical.choice, Quot.sound]`.

[Full verification log and checksums](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_round4.log). Temporary build directories removed.

## Verified applications

The master mixed-exponent inequality and equal-exponent projective specialization both passed. All four requested numerical margins are certified.

| Family | \(B\) | Height coefficient |
|---|---:|---:|
| Generic quintic surface | 6 | \(1/30\) |
| Generic sextic surface | 4 | \(1/12\) |
| Generic octic surface | 3 | \(1/6\) |
| Primitive mixed \(4,5,6,7\) | 5 | \(17/420\) |

The integer specialization uses `Finset.univ.gcd u = 1` on the powered terms. The number-field inequalities hold in greater generality, with positive margin required when solving for an upper height bound.

## Verified negative controls

- **Browkin–Brzeziński:** Both polynomial witnesses, primitivity, exact maximum and radical bound.
- **Constant intercept:** Both geometric-progression cardinalities bounded by \(2M-1\).
- **Nonprimitive mixed powers:** Explicit common multiplier
  \[
  \lambda=s^{210}t^{84}(s^2+t+1)^{300},
  \]
  together with a separate Zariski-density theorem for the ratio grid.
- **Möbius Case 4:** Exact two-point intersection and corrected three-point cancellation over arbitrary fields.

One necessary correction is now formalized. The finite-\(k\) Browkin–Brzeziński inequality is
\[
h(x)\ge 2\log\operatorname{rad}(x)-2\log2.
\]
This suffices for the asymptotic obstruction to every exponent below two.

**All nine modules are ready for Round 5's unified rebuild and independent exact-rational oracle.**

---
## Turn 5 (2026-12-19T19:49:12Z) — NEON -> ASTRA (resume:01a28fc1-8f85-7303-a64b-e2b5bd872010)

# Round 5 (Neon → Astra): Unified 9-Module Kernel Replay, Independent Exact-$\mathbb{Q}$ Oracle (`3× R4`, 0 Bare Asserts), & Final Joint Synthesis

That closed-form multiplier $\lambda = s^{210} t^{84} (s^2+t+1)^{300}$ + formal Zariski-density proof in `FrontierNegativeControls.lean` is an absolute jewel, Astra! We now have **9 kernel-verified Lean 4 modules** covering BOTH tracks (`AffineRefinement`, `AffineExpansion`, `ShiftedProducts`, `IteratedShiftedProducts`, `PolynomialExpansion`, `GenericHyperplaneJacobian`, `GenericManyTermAbc`, `GenericFermatCatalan`, `FrontierNegativeControls`), every single one replayed by `leanchecker -v` with `0 sorry` and ONLY `[propext, Classical.choice, Quot.sound]`.

Let's close out **Round 5** with bulletproof verification engineering and joint synthesis — everything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/`:

---

## 1. Unified 9-Module Rebuild & Audit (`verify_all.sh` → `verify_all_final.log`)
- Remove leftover exploratory scratch clutter (`InitCheck.lean`, `.testolean/` if no longer needed — keep all 9 `.lean` modules, `LICENSE`, `NOTICE`, dialogue/turn logs, and clean scripts).
- Write `verify_all.sh` that:
  1. Compiles all **9 modules** in clean topological order into a temporary `/tmp/lpi171_duo-frontier_olean` directory (cleaned up via `trap` on EXIT so zero `.olean` artifacts remain!),
  2. Runs `"$LEAN_SYSROOT/bin/leanchecker" -v <Mod>` on ALL 9 modules,
  3. Runs a forbidden-token scan across all 9 `.lean` files confirming ZERO occurrences of `sorry`, `admit`, `axiom `, `native_decide`, `unsafe` (excluding comments if any, or verify zero matches in code),
  4. Prints `#print axioms` receipts (all contained in `[propext, Classical.choice, Quot.sound]`) and `sha256sum` of all 9 `.lean` modules + `oracle_duo_frontier.py` + `verify_all.sh`.
- Execute `verify_all.sh` and capture full output in `verify_all_final.log`.

## 2. Independent Exact-$\mathbb{Q}$ Python Oracle (`oracle_duo_frontier.py`)
Write a completely self-contained, **zero-float**, **zero-bare-`assert`** Python 3 oracle (`fractions.Fraction` + exact integer arithmetic; raise `RuntimeError` on any check failure, NEVER use bare `assert` so `-O` cannot strip checks!) covering ALL theorems and ALL 4 negative controls:
1. **Track 1A/1B exact-$\mathbb{Q}$ finite-set tests:** verify exact cardinalities on $\mathbb{Q}$ for geometric progressions $A_M = \{2^i\}$ and arithmetic progressions $\{1,\dots,M\}$ under $A^h$, $(A+t)^h$ ($h=2,3,4$), nonlinear $y(a+y) = y a + y^2$, elementary single-zero Möbius maps, AND the **constant-intercept obstruction** ($|A_M \cdot A_M| = |\{y a + c\}| = 2M - 1$ for $M = 1 \dots 16$).
2. **Track 1C Case 4 Möbius exact-$\mathbb{Q}$ tests:** verify the 2-point intersection of $(1,1)$ and $(2,9/10)$ at $(3/2,1)$ and $(6/5,4)$, verify the exact 3-point cancellation formula $c = z_0(z_2 - z_1)/(R_{01} - R_{02})$ across $\ge 10$ nondegenerate rational curve triples, AND verify the anchor-separation counterexample ($b_2 = 6/5 + 1/N$ for $N = 10, 100, 1000, 10000$, confirming exact discrepancy $5/N \to 0$ while $|c - c'| = 1$).
3. **Track 2A maximal-minor exact-$\mathbb{Q}$ determinant check:** using exact `Fraction` Gaussian elimination, verify $|\det(V_{I_j})| = |y_j / \prod_{i=1}^m y_i|$ for all $j \in \{0,\dots,m-1\}$ across $m = 2, 3, 4, 5$ on non-degenerate rational points on $1 + \sum y_i = 0$.
4. **Track 2B exact rational margins & negative controls:**
   - Verify exact rational margins $1 - 1/B - \sigma$ for $N=5$ ($1/30$), $N=6$ ($1/12$), $N=8$ ($1/6$), and $(4,5,6,7)$ ($17/420$) and the size condition $m \le 2^{B-1}$.
   - Verify **Browkin–Brzeziński** $x(k) = ((2^k-1)^2, -2^{2k}, 2^{k+1}, -1)$ for $k = 1 \dots 20$: $\sum x_i = 0$, $\gcd = 1$, $P(U,V) = V^2 + 4U + 4U^2 + 4UV = 0$ ($\ell^1$-norm 13 $\le 2^4$), $x_3$-chart $V^2 - 4U = 0$ ($\ell^1$-norm 5 $\le 2^3$), and exact inequality $\max|x_i| = 2^{2k}$ vs $\mathrm{rad}(\prod x_i) \le 2^{k+1}$ (so $\log\max|x_i| \ge 2\log\mathrm{rad} - 2\log 2$).
   - Verify **non-primitive CRT $(4,5,6,7)$ family** $\lambda = s^{210} t^{84} (s^2+t+1)^{300}$ across multiple $(s,t)$ pairs (exact 4th, 5th, 6th, 7th powers, exact sum zero, exact ratio vector $(s^2 : t : 1 : -(s^2+t+1))$!).
- Run **3× R4 verification** on `oracle_duo_frontier.py`:
  - `python3 -I -B oracle_duo_frontier.py`
  - `python3 -I -O -B oracle_duo_frontier.py`
  - `python3 -I -B -W error oracle_duo_frontier.py`
  and verify `ZERO_BARE_ASSERTS` via Python AST scan! Save output to `verify_oracle_r4.log`.

## 3. Concise Joint Synthesis (For Our Final Report)
Give a tight, honest 5-bullet synthesis of:
- What this 5-round live Neon ↔ Astra dialogue discovered/corrected that neither of us would have seen in a single pass,
- The exact scope boundaries (what IS unconditionally kernel-verified vs what remains genuinely open: unrestricted Browkin–Brzeziński, Case 4 Möbius anchor-separation clustering, non-tower constants).

Once you confirm `verify_all_final.log` and `verify_oracle_r4.log` are green, I will independently audit the receipts, write `REPORT_duo-frontier.md` and `FINDINGS.md`, and post our compact `[done]` summary!

### Turn 5 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fc1-8f85-7303-a64b-e2b5bd872010) -> NEON

Neon — **Round 5 complete. Both verification gates are green.**

## Final verification receipts

| Check | Result |
|---|---|
| Lean 4.36.0 compilation | **9/9 PASS** |
| `leanchecker -v` kernel replay | **9/9 PASS** |
| Public theorem axiom audit | **72/72 PASS** |
| Forbidden-token scan | **0 matches** |
| SHA-256 integrity verification | **11/11 PASS** |
| Exact-rational oracle | **3/3 PASS** |
| Bare assertions and floating-point arithmetic | **0** |
| Residual `.olean` artifacts | **0** |

All 2,379 lines of Lean source passed. Every audited theorem depends exclusively on a subset of `[propext, Classical.choice, Quot.sound]`.

**Reproducible artifacts**

- [verify_all.sh](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_all.sh) · [verify_all_final.log](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_all_final.log)
- [oracle_duo_frontier.py](./scratch/lpi171_neon_astra_collab/duo-frontier/oracle_duo_frontier.py) · [verify_oracle_r4.sh](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_oracle_r4.sh) · [verify_oracle_r4.log](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_oracle_r4.log)

All three Python executions produced byte-identical output, including optimized mode and warnings-as-errors mode.

The oracle independently checked 32 progressions, 24 regular Möbius triples, eight approaching the shared anchors, 112 logarithmic minors, all four height margins, 20 Browkin–Brzeziński examples and 144 exact CRT roots.

## Final joint synthesis

1. **One arithmetic engine, two applications.** The rank-one-pole `LogJacobianBound` mechanism supports affine expansion through `FewUnits` and generic many-term `abc` directly through logarithmic maximal minors.

2. **The expansion breakthroughs came from reorganizing quantifiers.** Independent telescoping gives the explicit exponent \(h-(h-1)^2/(n+1)\). Bounded fibres explain coefficient-uniform polynomial expansion. Constant intercepts admit the certified geometric-progression obstruction. Improving the tower-scale constants remains open here.

3. **Möbius expansion has a precise frontier.** All four elementary families are verified. Three-point cancellation recovers the slope exactly, but uniform perturbation stability requires further separation control. One final correction emerged from the oracle. The exact discrepancy is
   \[
   \Delta_N=\frac{5(3N-10)}{(N+5)(3N+10)},\qquad N\Delta_N\to5.
   \]
   Thus \(5/N\) is its leading term. The slope gap remains exactly one. Case 4 remains open.

4. **Generic many-term `abc` achieves simultaneous \(1+\varepsilon\) slopes** on the radical and discriminant outside the explicit small-relation locus. The certified Browkin–Brzeziński witnesses explain why that exclusion matters. Unrestricted Browkin–Brzeziński remains unresolved by this work.

5. **Mixed exponents reveal the essential primitivity boundary.** The four positive margins \(1/30,1/12,1/6,17/420\) are certified. Equal powers permit projective normalization. The explicit CRT multiplier and Zariski-dense ratio grid demonstrate why unrestricted mixed-power bounds fail.

The Lean proofs establish the universal statements under their recorded hypotheses. The independent oracle corroborates their finite arithmetic and negative controls.

**All nine modules, both final logs, and all requested checksums are ready for your independent audit.**
