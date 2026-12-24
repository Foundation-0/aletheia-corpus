# Shafarevich for hypersurfaces and projective varieties

A small equation has different consequences in the two parts of this theorem. For a hypersurface, the equation itself represents the object up to a linear change of coordinates and a scalar. For a general projective variety, the proof bounds a relation among generators of a **function field**. Passing from that information to isomorphism classes requires extra hypotheses.

This guide traces the two parts of `Statements.ShafarevichVarieties 234–241` in project 01 of the Alpöge–Anonymous–Claude source. It is a source walkthrough without a new Lean build or independent verification.

Fix a number field $K$, put $r=[K:\mathbb Q]$, $\Delta=|\operatorname{disc}K|$, and let $S$ be a finite set of finite primes. Both parts use

$$
P_S=\prod_{v\in S}Nv,\qquad C(S)=1+\log P_S+\log\Delta.
$$

Neither the prime sum nor the coefficient height $h(a)=\operatorname{logHeight}_1(a)$ is divided by $r$ (`Statements.ShafarevichVarieties 46–57`). Each occurrence of `Computable G` concerns a function $\mathbb N\to\mathbb N$ in the exponent. A bound on the number of representatives does not by itself supply an algorithm outputting a list of representatives.

## A · One homogeneous form

The [hypersurface entry point](../EntryPoints/project-01/ShafarevichVarietiesA.lean#L28-L47) pairs `Count` and `Szpiro`. Let $F$ be homogeneous of degree $d\ge3$ in $n$ variables and write $\sigma=n+d$. For each $v\notin S$ there must exist $a_v\in K^\times$ and $g_v\in\mathrm{GL}_n(K)$ such that $a_v F(g_vX)$ comes from a smooth integral form over the valuation ring. Smoothness tests every map to a field. A simultaneous zero of the form and all first partials must be the zero vector (`Statements.ShafarevichVarieties 15–19` and `Statements.ShafarevichVarieties 31–34`).

* **Szpiro.** There is a computable $G_{\rm ht}$ such that for each such $F$ there exists **one** pair $a,g$ over $K$ with $h((aF(gX))_\alpha)\le B$ for every coefficient, where $B=(2r)^{G_{\rm ht}(\sigma)}C(S)$.
* **Count.** There is a computable $G_{\rm ct}$ such that for fixed $n,d,K,S$ one can take **one finite set** $T$ before choosing $F$. Every eligible $F$ has some $aF(gX)\in T$, and $\#T\le\exp((2r)^{G_{\rm ct}(\sigma)}C(S))$. Elements of $T$ need not represent distinct orbits or even satisfy the input hypotheses.

The quantifiers are separate in `Statements.ShafarevichVarieties 49–57`. The adapter checks agreement of definitions at `Statements.ShafarevichVarietiesProvedA 4–17`. The two imports in `P.M27131 7–8` come from `P.M03098 101–111` and `P.M03098 129–130`. The useful line in the assembly is `P.M40018 61–63`, where the proof of the height bound becomes an input to counting.

### Normalising the local data before the two global approximations

[`P.M54145 26–63`](../Edition/P/Hypersurfaces/H/HeightBoundsFromGoodReduction.lean#L32-L69) is the reading theorem `szpiro_of_form_size_bound`.
Its arrow inputs, in order, are `ArithmeticComputability2`, `HeightScaleEstimates`, `EliminationExists`, `SubstitutionLaws`, `GoodReductionCriterion`, `ValuationIntegralityCriteria`, `SizeHeightComparison`, `LocalMatrixApproximationBound`, and `FormSizeBoundOverBase`.
The last two are destructured at original line 28 as $\langle c_g,\cdot,hGlConj\rangle$ and $\langle c_m,k_m,hDomainMul\rangle$; the quantitative exponent is assembled in the next section below.
Before either global approximation is used, the proof replaces the given local matrices by one family that is the identity outside a finite set $S_0$ determined by $F$, $d$ and a choice of certificate and nonvanishing index.

1. **The elimination certificate.** From `EliminationExists` the proof takes $\langle e\rangle$ at original line 31.
   An `InvariantCertificate n d` in [`P.M05916 65–73`](../Edition/P/Hypersurfaces/H/HypersurfaceReductionFrames.lean#L71-L79) carries $\phi_l$, $G_{lij}$, the identity $C(\operatorname{val}F(\phi_l))X_i^N=\sum_j\operatorname{map}(\operatorname{val}F)(G_{lij})\,\partial_jF$, and a nonvanishing clause `ne` for smooth homogeneous $F$ when $(d:K)\ne0$.
   The two matrix-approximation instances are $g_1$ at size $n$ and $g_2$ in size one, both at the bound $\sigma=n+d$ (original lines 32–33).
   The form-size instance is $hc$ at $(n+d,n,d)$ with the hypothesis $3\le d$ (original line 34).
2. **The product $P_S$ and the prime norms.** Put $P_S=\prod_{w\in S}Nw$. The three conclusions of `norm2 S` are $P_0 : 0<P_S$, $1\le\Delta$, and $\log P_S=\sum_{w\in S}\log Nw$ ([`P.M99478 37–41`](../Edition/P/Hypersurfaces/V/ValuationUnitsAndLogarithmicBounds.lean#L45-L49)).
   The second component of `ValuationIntegralityCriteria` classifies every valuation subring of $K$ as $\top$ or $(v.\mathrm{valuation}\,K).\mathrm{valuationSubring}$ for a height-one $v$, and records that $P_S$ has valuation $\ne1$ at every $v\in S$ ([`P.M82975 55–60`](../Edition/P/Hypersurfaces/A/ArithmeticHeightAndDescentStatements.lean#L61-L66)).
3. **One prime outside $S$.** The proof shows $\exists v_0\notin S$ by contradiction (original lines 38–43).
   If every $v$ lay in $S$, the classification in step 2 discharges the hypothesis of the integrality criterion at $N=P_S$ for $y=((P_S+1):K)^{-1}$ at every valuation subring: the case $O=\top$ is trivial, and at $O$ from $v\in S$ the hypothesis $v_O(P_S)=1$ contradicts the clause recorded in step 2.
   The first component of the same predicate, applied here with $L=K$, says that for $N>0$, membership of $y$ in all $O$ with $v_O(N)=1$ is equivalent to $\exists e$, `IsIntegral ℤ ((N:L)^e*y)` ([`P.M82975 55–56`](../Edition/P/Hypersurfaces/A/ArithmeticHeightAndDescentStatements.lean#L61-L62)).
   The resulting integral element is fed to `eq_zero_of_integral_pow_div_succ`, which forces $P_S=0$ ([`P.M99478 27–32`](../Edition/P/Hypersurfaces/V/ValuationUnitsAndLogarithmicBounds.lean#L34-L39)).
   This contradicts $P_0$, so $v_0\notin S$ exists; no choice of $v_0$ depending on $F$ is needed beyond this.
4. **Smoothness over $K$ from one prime.** At $v_0$ the hypothesis gives $a,g,G,q,s$ with $\operatorname{map}G=C(a)\operatorname{subst}_gF$ and $s$ smooth for $G$.
   For arbitrary $\alpha\in K^\times$ and $\gamma\in\mathrm{GL}_n(K)$, `hScaledSubst` proves `IsSmoothForm2 (C(α:K) * subst γ.val F)` (original lines 45–48) by the rescaling identity from [`P.M32536 17–19`](../Edition/P/Hypersurfaces/H/HeightBoundsFromLocalEquivalence.lean#L22-L24):

$$
C(\alpha)\operatorname{subst}_{\gamma}F
=C(\alpha a^{-1})\operatorname{subst}_{g^{-1}\gamma}\bigl(C(a)\operatorname{subst}_gF\bigr).
$$

   Rewriting the right-hand factor by $q$ replaces $C(a)\operatorname{subst}_gF$ by the image of the integral model $G$; `smooth_form_unit_mul` ([`P.M32536 9–12`](../Edition/P/Hypersurfaces/H/HeightBoundsFromLocalEquivalence.lean#L14-L17)) and the substitution/map clauses of `SubstitutionLaws` transport smoothness back.
   With $\alpha=\gamma=1$ and `hSubstOne` at original line 44, $F$ itself is smooth over $K$.
5. **The nonvanishing index.** Apply `e.ne` to $F$ itself, using $(d:K)\ne0$ from $d\ge3$ and the smoothness just proved.
   This gives an index $l$ with $hNeWitness:\operatorname{val}F(e.\phi_l)\ne0$ (original line 49); $l$ depends on $F$ but not on any prime.
6. **The exceptional set $S_0$.** `exists_finite_exceptional_primes` ([`P.M99478 34–36`](../Edition/P/Hypersurfaces/V/ValuationUnitsAndLogarithmicBounds.lean#L41-L44)) applied to the finite set consisting of $\operatorname{val}F(e.\phi_l)$, its inverse, $(d:K)^{-1}$, $0$, and the coefficient image $F.\mathrm{support}.\mathrm{image}\,F.\mathrm{coeff}$ gives $S_0$ such that every element of that set lies in the valuation ring at each $v\notin S_0$.
   In the source the set is the insert-chain `insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d:K)⁻¹ (insert 0 (F.support.image F.coeff))))` (original line 50).
7. **Identity outside $S_0$.** The family $ch$ at original lines 51–63 chooses, for each $v$, a pair $(a_v,g_v)$ with $v\notin S_0\Rightarrow a_v=1\wedge g_v=1$ and $v\notin S\Rightarrow$ `GoodReduction3` for $C(a_v)\operatorname{subst}_{g_v}F$.
   * If $v\in S_0\cap S$, take $(1,1)$; the second clause is vacuous.
   * If $v\in S_0\setminus S$, take the pair supplied by `GoodReduction` at $v$; the first clause is vacuous.
   * If $v\notin S_0$, take $(1,1)$ and prove good reduction of $F$ at $v$ by the criterion below.
8. **The criterion at $v\notin S_0$.** `GoodReductionCriterion` says that for homogeneous $F$ with $v_O(d)=1$, good reduction is equivalent to integrality of all coefficients together with $v_O(\operatorname{val}F(e.\phi_l))=1$ for some $l$ ([`P.M05916 95–97`](../Edition/P/Hypersurfaces/H/HypersurfaceReductionFrames.lean#L101-L103)).
   Here $v_O(d)=1$ because $(d:K)\in O$ always and $(d:K)^{-1}\in O$ by $v\notin S_0$, via `valuation_eq_one_of_mem_of_inv_mem`.
   Coefficients on the support lie in $O$ by the coefficient part of the insert-chain; coefficients off the support are $0$, hence in $O$.
   The index $l$ from step 5 has valuation $1$ because both $\operatorname{val}F(e.\phi_l)$ and its inverse lie in $O$.

After `choose a g hUnit20 hGSpec24 using ch` (original line 64, reading line 70), the first clause gives the finite-support conditions for the two matrix approximations, and the second gives `GoodReduction3` for the transformed form at each $v\notin S$; the next subsection applies $g_1,g_2,hc$ to this normalised family.

### Local coordinates to global coefficients

Follow `P.M54145 26–63`. One prime outside $S$ suffices to deduce smoothness over $K$. The proof then makes the local changes equal to the identity off a finite auxiliary set by controlling the coefficients, $d^{-1}$ and a nonvanishing polynomial test together with its inverse.

Two estimates are spelled out in `P.M99403 141` and `P.M99403 180–188`. Write $U_c(H)=(2H)^{(2r)^c}$.

1. For matrices $g_v$ equal to the identity almost everywhere, find a global $\gamma$ and positive integer $b\le U_{c_g}(\Delta)$ so that $g_v^{-1}\gamma$ and $b\gamma^{-1}g_v$ have integral entries at every $v$. Apply this once in size $n$ and once in size one to the scalars, obtaining a second integer $b'$.
2. The resulting form has a smooth integral model in these coordinates wherever $M=bb'P_S$ is a unit. The second estimate supplies a further linear change. The transformed form has algebraic integer coefficients, bounded at every complex embedding by $U_{c_m}(M\Delta)$ (`P.M05916 32–33`, `P.M82975 15` and `P.M82975 26–27`).

The scalar approximation gives $\alpha$ and the matrix approximation gives $\gamma$.
[`P.M54145 64–89`](../Edition/P/Hypersurfaces/H/HeightBoundsFromGoodReduction.lean#L70-L95)
applies the second estimate to $\alpha F(\gamma X)$ at $M=bb'P_S$.
At every valuation ring where $M$ is a unit, all three factors are units,
so the proof transfers good reduction to these coordinates. If the additional
change is $h$, the final pair is $\alpha,\gamma h$.

### How the height exponent absorbs the two integers

Put $X=P_S\Delta$ and evaluate $c_g,c_m$ at $\sigma=n+d$. Since $P_S\ge1$
and $\Delta\ge1$, monotonicity gives $b,b'\le U_{c_g}(X)$.
The product rule $U_k(X)U_{k'}(X)\le U_{k+k'+1}(X)$ is used twice in
[`P.M54145 8–24`](../Edition/P/Hypersurfaces/H/HeightBoundsFromGoodReduction.lean#L14-L30).
First $bb'\le U_{2c_g+1}(X)$. Then $X\le U_0(X)$ gives

$$
M\Delta=bb'X\le U_{2c_g+2}(X).
$$

Since $r\ge1$ and $b,b'$ are positive integers, the composition estimate
for $U_{c_m}$ applies at $M\Delta\ge1$. It gives
$U_{c_m}(M\Delta)\le H$ for $H=U_{2c_m+2c_g+3}(X)$.
The logarithmic estimate contributes one more to the exponent, so

$$
r\log H\le (2r)^{2c_m+2c_g+4}(1+\log P_S+\log\Delta).
$$

Thus [`P.M54145 28–30`](../Edition/P/Hypersurfaces/H/HeightBoundsFromGoodReduction.lean#L34-L36)
takes $G_{\rm ht}(\sigma)=2c_m+2c_g+4$. Integrality and the bound at every complex
embedding give height at most $B=(2r)^{G_{\rm ht}(\sigma)}C(S)$ for each coefficient.

### Counting the resulting forms

[`P.M72386 28–42`](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L33-L47)
checks $B\ge1$ and chooses a finite set $T_0\subseteq K$ before choosing $F$.
It contains every element of height at most $B$ and has at most $\exp(16r^2 B)$
elements (`P.M99403 190–191` and `P.M53166 7–15`).

A polynomial of total degree at most $d$ is determined by its coefficients
indexed by $\{0,\ldots,d\}^n$. For example, for a ternary cubic the proof
uses $4^3=64$ slots even though only ten degree-three monomials occur.
[`P.M72386 6–25`](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L11-L30)
uses this injection to form a single set $T$ of polynomials with coefficients
in $T_0$. Homogeneity ensures $aF(gX)$ has total degree at most $d$. The
coefficient bounds therefore place this transform in $T$, with

$$
\#T\le(\#T_0)^{(d+1)^n}\le\exp\!\left(16r^2(d+1)^n B\right).
$$

Since $r\ge1$, we have $d+1\le(2r)^d$ and $16r^2\le(2r)^4$.
Now $nd\le(n+d)^2$ gives $16r^2(d+1)^n\le(2r)^{\sigma^2+4}$.
Substituting $B$ explains the counting exponent in `form_count_bound`,

$$
G_{\rm ct}(\sigma)=\sigma^2+4+G_{\rm ht}(\sigma).
$$

### What Lean counts in the ternary cubic example

<!-- passage-translation:start -->
The [`box` lemma](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L11-L23)
(project-01 `P.M72386 6–18`) calls the coefficient set `T` and the
polynomial set `U`. These are $T_0$ and $T$ above. The map into the
coefficient box sends $P$ to the table $\beta\mapsto P_\beta$ indexed
by $\beta:\mathrm{Fin}\,n\to\mathrm{Fin}\,(d+1)$.

For $n=d=3$, compare two entries that must vanish.

* $(2,2,0)$ has a slot in the table, but its total degree is four.
  This illustrates why many tables in the box cannot represent a cubic.
* $(4,0,0)$ has no slot. If its coefficient were nonzero, the degree in
  the first variable would be at least four, contradicting total degree
  at most three.

The second argument works for every missing slot (lines 13–15).
Together with equality on the recorded slots (line 12), it proves
injectivity. Lines 16–18 use this to make the **set of polynomials**
finite and bound its cardinality by that of the table space.

[The assembly](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L33-L47)
(`w042367`, `P.M72386 28–42`) chooses both sets at lines 35–36.
Only then does line 37 introduce $F$ and use its height bound to choose
$a,g$. The [`hom` lemma](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L28-L30)
(lines 23–25) gives the required degree bound because each variable
is replaced by a homogeneous linear form.

For the [exponent comparison](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L24-L27)
(`v952775`, lines 19–22), put $\sigma=n+d$. Lean enlarges the exponent
twice, first from $d$ to $\sigma$, then from $n$ to $\sigma$.

$$
d+1\le(2r)^d\le(2r)^\sigma
\quad\Longrightarrow\quad
(d+1)^n\le\big((2r)^\sigma\big)^n\le(2r)^{\sigma^2}.
$$

The factor $16r^2$ costs at most four more powers of $2r$.
Lines 38–42 use `Real.exp_nat_mul` to move the table size exponent inside
the exponential and `pow_add` to combine this estimate with the power
already in $B$. Line 30 gets computability by adding the primitive
recursive function $\sigma\mapsto\sigma^2+4$ to $G_{\rm ht}$.
<!-- passage-translation:end -->

### Packaging the height bound into the count

The two conclusions of Part A are not proved in isolation.
[`P.M99403 214–220`](../Edition/P/Hypersurfaces/E/EffectiveFormBoundsAndCertificates.lean#L219-L225) lists the last fields of the structure `EffectiveFormIngredients` in structure order:

* `arithmeticConsequence : ArithmeticComputability2 → HeightScaleEstimates → LocalMatrixApproximationBound`;
* `FormCoefficientDescent : … → FormSizeBoundOverBase`, with the intermediate inputs `ScaledFormChainBound`, `ValuationChangeOfVariablesBounds`, `ComplexSubstitutionBounds2`, `GaloisMatrixDescentBound`, and `FormSizeBoundOverExtension`;
* `hUExp : … → FormSizeBoundOverBase → SIntegralFormHeightBound`;
* `hPowPos5 : … → FormSizeBoundOverBase → IntegerFormCoefficientBound`;
* `hUPowFifteen : … → LocalMatrixApproximationBound → FormSizeBoundOverBase → Szpiro2`;
* `NorthcottCounting : SizeHeightComparison → BoundedHeightCounting`;
* `FormCounting : ArithmeticComputability2 → BoundedHeightCounting → Szpiro2 → Count2`.

The same structure records what the two quantified inputs assert.
`LocalMatrixApproximationBound` supplies a computable witness $c$ (value at $\sigma$) such that, for all $\sigma$ and $n\le\sigma$ with $g_v=1$ off a finite $S$, some $\gamma$ and $0<b\le U_c(\Delta)$ satisfy $v(((g_v)^{-1}\gamma)_{ij})\le1$ and $v((b(\gamma^{-1}g_v)_{ij}))\le1$ at every $v$ ([`P.M99403 180–184`](../Edition/P/Hypersurfaces/E/EffectiveFormBoundsAndCertificates.lean#L185-L189)).
`FormSizeBoundOverBase` supplies a computable witness $c$ (value at $\sigma$) such that, for all $\sigma$, $n\le\sigma$, $d\le\sigma$, $3\le d$, $0<N$, and homogeneous $F$ with `GoodReductionAwayFrom N F`, some $g\in\mathrm{GL}_n(K)$ makes every coefficient of $\operatorname{subst}_gF$ satisfy `IntegralSize (rowSchedule c r (NΔ))` ([`P.M99403 186–188`](../Edition/P/Hypersurfaces/E/EffectiveFormBoundsAndCertificates.lean#L191-L193)).
`BoundedHeightCounting` is the statement $\exists T$, $\#T\le\exp(16r^2B)$ and $h(x)\le B\Rightarrow x\in T$ for $1\le B$ ([`P.M99403 190–191`](../Edition/P/Hypersurfaces/E/EffectiveFormBoundsAndCertificates.lean#L195-L196)).

In `height_constants_input` ([`P.M03098 52–79`](../Edition/P/Hypersurfaces/E/EffectiveHeightBoundAssembly.lean#L57-L84)) the last five of these seven fields are filled at original lines 75–79 by `effective_coefficient_height_bound`, `second_effective_condition_of_bounds`, `szpiro_of_form_size_bound` (the theorem of the previous subsection), `northcott_card_le_exp`, and `form_count_bound`.
The Northcott field is [proved in `P.M53166 7–15`](../Edition/P/Hypersurfaces/N/NorthcottCountFromSizeFacts.lean#L12-L20): for $1\le B$ it chooses $m$ from `exists_nat_between_exp_bounds`, covers $\{x:h(x)\le B\}$ by `exists_finset_cover_of_bounded_conjugates` at the bound $\exp B$, and for each such $x$ transports the denominator and conjugate bounds from `(sh K x).1 : Size2 (exp (h x)) x` along $\exp(h(x))\le\exp B$.

The two helpers behind that field are in `P.M75911`. The first is the finiteness encoding [`exists_finset_cover_of_bounded_conjugates`](../Edition/P/Hypersurfaces/N/NorthcottCounting.lean#L12-L14). It assumes $1\le H$, $2H^2<m$, and that every $x$ in the set has a positive denominator $b\le H$ with $bx$ an algebraic integer and every conjugate of $x$ bounded by $H$.

Each $x$ is encoded by its denominator and by the residues modulo $m$ of its integral numerator $y=bx$ in an integral basis ([lines 26–27](../Edition/P/Hypersurfaces/N/NorthcottCounting.lean#L26-L27)). The denominator fits below $m$ because $b\le H$ and $2H^2<m$ with $H\ge1$.

The encoding is injective ([lines 28–45](../Edition/P/Hypersurfaces/N/NorthcottCounting.lean#L28-L45)). Equal encodings give the same denominator. Equal residues make the difference of the two numerators $m$ times an integral element $z$.

If $z=0$, the numerators agree and cancelling the common denominator gives the same $x$. If $z\ne0$, some conjugate of $z$ has norm at least $1$. That conjugate of the numerator difference then has norm at least $m$.

But each numerator conjugate is at most $H^2$, since the denominator and the conjugate of $x$ are each at most $H$ ([lines 22–25](../Edition/P/Hypersurfaces/N/NorthcottCounting.lean#L22-L25)). The difference is at most $2H^2<m$. This contradiction closes the nonzero case. The conjugate lower bound for a nonzero integral element is used at its statement.

The count is the size of the encoding target ([lines 46–51](../Edition/P/Hypersurfaces/N/NorthcottCounting.lean#L46-L51)). There are $m$ choices for the denominator. There are $m$ residue choices for each of the $r$ integral basis coordinates. The set therefore has at most $m^{r+1}$ elements.

The second helper chooses the scale ([`exists_nat_between_exp_bounds`](../Edition/P/Hypersurfaces/N/NorthcottCounting.lean#L53-L54)). For $B\ge1$ and $r\ge1$ it takes $m$ to be one more than the floor of $2\exp(B)^2$. The floor gives $2\exp(B)^2<m$ directly.

The same choice satisfies $m\le\exp(B)^4$ ([lines 55–60](../Edition/P/Hypersurfaces/N/NorthcottCounting.lean#L55-L60)), using $\exp B\ge2$. Raising to the power $r+1$ gives at most $\exp(4(r+1)B)$. Since $4(r+1)\le16r^2$ for $r\ge1$, this is at most $\exp(16r^2B)$ ([lines 62–68](../Edition/P/Hypersurfaces/N/NorthcottCounting.lean#L62-L68)).

With $H=\exp B$, the size comparison input supplies exactly the denominator and conjugate bounds the encoding needs. That input remains a hypothesis. The passages above trace only the encoding, its count, and the scale choice.

The assembly is [`P.M40018 48–63`](../Edition/P/Hypersurfaces/F/FormulaClosureAndEffectiveFormResults.lean#L53-L68), `cases_of_input_bound`.
Its sixteen explicit arguments ending in `ta : TracePairingEmbeddingBound` are consumed in this order:

1. $m:=q.hQZero2\,k$, $v:=q.hGammaEq11\,k\,m$, and $sz:=l.hTwoLeC\,l.C1$ (original lines 51–53).
2. `hStep`, the compactness conclusion `FormRepresentationCompactness` applied to the Jacobian-encoding formula package and to `l.EventualFormRepresentation … (l.growthStatement sz (l.ValuativeCertificate l.C1) ce) l.jacobian_encoding` (original lines 54–55).
3. $el:=l.D2\,l.C0\,l.D1$ and then `ge`, the output `FormSizeBoundOverExtension` of `l.annihilated_size_bound` fed with `hStep`, the Jacobian parameter bound `ch`, `el`, the integral Jacobian encoding, and the size arithmetic (original lines 56–57).
4. `hInterleave`, `hOrthogonal`, and `hFiniteness` (original lines 58–60), which enter `hDescent` and the final tuple.
5. `hDescent := l.FormCoefficientDescent … hInterleave hValChange hOrthogonal (l.GaloisMatrixDescent … hFiniteness hTraceDual4 ta) ge` (original line 61), of type `FormSizeBoundOverBase`.
6. `sp := l.hUPowFifteen … hCertificates … gi interleave2 sh (l.arithmeticConsequence l.C0 l.D_one_pos) hDescent` (original line 62), of type `Szpiro2`.
7. The returned tuple (original line 63) is
   $\langle l.hUExp\ldots hDescent,\ l.hPowPos5\ldots hDescent,\ sp,\ l.FormCounting\,l.C0\,(l.NorthcottCounting\,sh)\,sp\rangle$.

Thus the height bound `sp` is literally passed as the third argument of `FormCounting`, together with `NorthcottCounting sh`; this is the single line at which the Szpiro proof becomes the counting proof.

[`P.M03098 101–111`](../Edition/P/Hypersurfaces/E/EffectiveHeightBoundAssembly.lean#L106-L116) then obtains this fourfold conjunction by feeding `cases_of_input_bound` the compactness, formula-calculus, uniform-computable-bound, height-estimate, and height-constant packages, followed by the cell-decomposition, primitive-recursive parameter-height, and uniform-frame inputs and the algebraic components `l` (original lines 102–106).
Its projections are `effective_height_results.1`, `.2.1`, `.2.2.1`, and `.2.2.2`, named respectively at original lines 108–111 the `SIntegralFormHeightBound`, `IntegerFormCoefficientBound`, `Szpiro2`, and `Count2` theorems.
The `EffectiveCase2` namespace repeats the last two as `importedHypersurfaceSzpiroProof` and `count2` at original lines 129–130, and [`P.M27131 4–10`](../Edition/P/AdditionalResults/E/EffectiveHeightResultExports.lean#L9-L15) re-exports both (lines 7–8) under `EffectiveHeightResults`, which is the form read by the entry point.

## B · A homogeneous ideal

Here $N$ counts the variables, $n$ is the projective dimension and $d$ controls the degrees of equations generating the ideal after saturation. The [second entry point](../EntryPoints/project-01/ShafarevichVarietiesB.lean#L94-L122) preserves **one computable function** $G$ for three conclusions. Put

$$
\sigma=N+d,\qquad \kappa=(2r)^{G(\sigma)}.
$$

There is no $d\ge3$ restriction in this part. For fixed $N,n,d,K,S$ the three conclusions in `Statements.ShafarevichVarieties 218–228` are as follows. All require `GoodOutside`.

1. **Bounded relation for each general $I$.** There exist a number field extension $L/K$ with $[L:\mathbb Q]\le\kappa$, a function field $R$ for $I_L$ and $n+1$ elements $t_i$ generating $R$ as a field over $L$. There is a nonzero polynomial $\chi\in K[T_0,\ldots,T_n]$ with $\chi(t)=0$, total degree at most $\kappa$ and every coefficient of height at most $\kappa C(S)$. The polynomial is over $K$ even though the generators live over $L$. Irreducibility of $\chi$ is not required.
2. **Birational representatives over $K$.** One finite set of ideals covers all general $I$ up to `Birational K` and has cardinality at most $\exp(\kappa C(S))$.
3. **Isomorphism representatives over $K$.** Another finite set, with the same bound, covers all `IsRigid` ideals up to `Isomorphic`.

### What qualifies

Saturation means that for each coordinate $X_i$ some power $X_i^e$ carries the tested polynomial into the ideal. `IsSmooth` requires a prime saturated ideal with no nonzero linear form after every map of the coefficients to a field, and a tangent space of dimension $n+1$ at every nonzero point of the affine cone. `GoodOutside` permits a different matrix at each $v\notin S$. It tests the tangent-space condition on the contraction of the transformed ideal to the valuation ring (`Statements.ShafarevichVarieties 96–102`, `Statements.ShafarevichVarieties 116–121` and `Statements.ShafarevichVarieties 155–162`).

`IsGeneral` adds generation up to saturation by the degree-$d$ part and a general-type condition for every function field presentation (`Statements.ShafarevichVarieties 164–166`). The field is generated by ratios of homogeneous coordinates, and homogeneous equations must cut out exactly the indicated relations (`Statements.ShafarevichVarieties 135–141`). For general type the field must be finitely generated. There must be a transcendence basis $z_i$, dual derivations $D_i$, an integer $m>0$ and a nonzero $a$ such that $a$ and all $az_i$ are regular in the following sense. At each discrete valuation ring containing $K$, each tested element must be expressible as an integral multiple of $\det(D_i u_j)^m$ for some integral $u_j$ (`Statements.ShafarevichVarieties 74–80`).

### The three height steps that produce the relation

The target of all three steps is the predicate in [`P.M04462 55–59`](../Edition/P/Varieties/E/EffectiveFinitenessStatementsPart2.lean#L61-L65): there are a number field $L'/L$ with $[L':\mathbb Q]\le c$, a field $R/L'$, a generic point $x$ of the base-changed ideal, generators $t_i$ with $\operatorname{adjoin}L'(\operatorname{range}t)=\top$, and $\chi\ne0$ over $L$ with $\chi(t)=0$, $\deg\chi\le c$, and $h(\chi_\alpha)\le B$ for every $\alpha$.
The three roadmap statements in [`P.M99734 12–25`](../Edition/P/Varieties/F/FinitenessReductionRoadmap.lean#L18-L31) are the same predicate at three successive bounds:

* `projectionHeightBound`: degree bound $(2r)^c$ and coefficient bound $(2r)^cB$, for `IsGeneralTypeSystem` with $N+n+k+p\le\sigma$, $B\ge1$, `HasBoundedProjection` data and $h(\tau_a)\le B$;
* `conductorHeightBound2`: degree bound $(2r)^c$ and coefficient bound $(2r)^c(1+\log M+\log\Delta)$, for a general-type system satisfying `importedIsModel` with $N+d+s\le\sigma$, $M>0$ and integral models adapted to $M$;
* `goodReductionHeightBound`: degree bound $(2r)^c$ and coefficient bound $(2r)^cC(S)$, for admissible varieties, quantified by `uniformOverPrimeSets` with condition $N+d\le\sigma$.

`RoadmapSteps` ([`P.M99734 48–57`](../Edition/P/Varieties/F/FinitenessReductionRoadmap.lean#L54-L63)) packages the implications between them, and `general_case_of_all_inputs` at original lines 59–65 forms first $sz$, the `goodReductionHeightBound`, by `liftStep2` applied to `jacobianStep` applied to `primaryStep`, and only then the counting conclusion by `countP` applied to `descentStep sz`.
[`P.M07814 14–23`](../Edition/P/Varieties/G/GeneralCaseHeightBoundAssembly.lean#L19-L28) fills the nine fields of that structure by `projection_height_bound_of_foundations`, `conductor_height_bound_of_inputs`, `good_reduction_bound_of_conductor_bound`, `birational_finiteness_of_height_bound`, `automorphism_count_of_foundations`, `galois_discriminant_bound`, `computable_factorial_bound`, `base_field_finiteness_of_counts`, and `general_case_of_specialization_inputs`, in that order.

**Step 1: projection.** [`P.M94002 12–52`](../Edition/P/Varieties/P/ProjectionHeightPrimaryStep.lean#L18-L58) proves `CoreFoundations → projectionHeightBound`.
Its hypothesis destructures at original line 18 as the bounded-projection package $\langle e,\cdot,\chi,a,f,\mathrm{evalHom},h\chi,ha,hf,h,h'\rangle$ of [`P.M04462 48–53`](../Edition/P/Varieties/E/EffectiveFinitenessStatementsPart2.lean#L54-L59): homogeneous $a(o)$ of degree $e$, coefficient support in bounded algebraic relations, $\chi\ne0$ with coefficients in bounded $\mathrm{Val}$-expressions in $\tau$, the identities $\chi(t)=0$ and $x_i f_j(t)=x_j f_i(t)$ for coordinates satisfying $a(\mathrm{some}\,o)(x)=a(\mathrm{none})(x)t_o$ on the chart $a(\mathrm{none})(x)\ne0$, and a nonvanishing witness.
The proof then performs four transports, in this order:

1. `exists_common_field_extension` at $s+2$ moves $a,f$ to a common finite extension $L/K$ with degree bound `dg` (original lines 20–21).
2. `exists_descent_of_supported` descends $\chi$ to $\chi'$ over $K$, returning the degree bound `hChiSpec` and the coefficientwise bounded-rational-expression property `hChiRest` used for heights (original line 22); `NumberField.of_module_finite K L` then makes $L$ a number field (original line 23).
3. `areaExport` transports the generic point to $R$ over $L$, giving `hUp`; the generation laws give `hGen` for $\operatorname{gen}G$ (original lines 24–27).
4. `form_homogeneous_quotient` produces the tuple $t$ with `t₁` the generation equality and `t₂` the relation $\chi'(t)=0$, using $h,h'$ rewritten through `quarterMin` compatibility `mm`, `hMapComp`, and `ev` (original lines 28–37).

The returned `finrank ℚ L` bound is proved at original lines 47–48 from `[L:K]` via `finrank_mul_finrank ℚ K L`, `dg`, and the two growth estimates `le_two_mul_pow_one` and `le_pow_self4`.
The degree bound at original line 44 is `hChiSpec` weakened by `le_pow_self4` and monotonicity in the exponent.
The coefficient bound at original lines 45–46 is `C.PrimitiveElement2.discriminant_estimates_le_bound` with $A:=0$, the hypothesis $1\le B$, $h(\tau_a)\le B$, and `hq` applied to `hChiRest α`, followed by `mul_le_mul_of_nonneg_right`; the remaining exponent comparison consumes the placeholder at original lines 51–52.

**Step 2: conductor.** [`P.M97356 10–57`](../Edition/P/Varieties/C/ConductorHeightJacobianStep.lean#L16-L63) proves `conductorHeightBound2` from the projection step and the Jacobian parameter bound together with `CoreFoundations`, `GeneralTypeYieldsSections`, `PrimeIffPrimeToDegree`, `IntegralModelWitnesses` and `UniformlyBounded2 GeneralPositionStatement`.
The witness is $hBase(s_2\sigma)+ch(s_2\sigma)$ at original line 20, where $s_1\sigma=\sigma+\sigma+cm\,\sigma+e_0\sigma+e_0\sigma$ with $e_0\sigma=ce(\sigma+\sigma+1)$, and $s_2\sigma=s_1\sigma+cf(s_1\sigma)+cf(s_1\sigma)$ (original lines 14–19); the scale inequalities for `hf`, `hb`, and `hh` at original lines 46–47 and 56–57 are discharged by `omega` against $s_1\sigma$ and $s_2\sigma$.
The integral-model witnesses give $e$ and $y$ over $K$ with `SupportedWithPowers` and `IsAdapted M` (original line 24), which are then transported along $\varphi:K\to\mathbb C$ and rewritten by `rangeWithZero` to give `SupportedWithPowers` over $\mathbb C$ for $\varphi\circ y$ (original lines 25–26).
Primality of the saturated ideal over $\mathbb C$ is obtained from `hKSpec.integral ℂ φ` by identifying the prime $P$ with $\operatorname{hom\_isSaturated}(\operatorname{gen}(\mathrm{quarterMin}\,\varphi\,G))$ (original lines 30–32).
Separating sections `ga` are obtained at original lines 33–42 from a transcendence basis $z$ and dual derivations $D$ produced by the lattice input, fed to `GeneralTypeYieldsSections` together with the saturation identity and the support statement `hR1.2 l`.
The flagged-box input `hf` at scale $s_1\sigma$ then returns $k$ and the approach package $\langle p,lp,\tau,c_1,c_2\rangle$, where `PrimeIffPrimeToDegree` applied to the prime just proved supplies the required `IsPrimeToDegree k` (original lines 46–49).
Transferring $\tau$ back from $\mathbb C$ to $K$ gives `hTransfer`, and the Jacobian bound `hh` at scale $s_2\sigma$ bounds its coefficients by $(2r)^{ch(s_2\sigma)}(1+\log M+\log\Delta)$.
Finally `hb`, the projection step at scale $s_2\sigma$, is applied with that bound as its $B$; `SizeBound2.up` with `pow_add` merges the two exponents into $hBase(s_2\sigma)+ch(s_2\sigma)$ (original lines 51–57).

**Step 3: lift to good reduction.** [`P.M38467 11–38`](../Edition/P/Varieties/G/GoodReductionHeightLiftStep.lean#L16-L43) proves `goodReductionHeightBound` from `CoreFoundations`, `conductorHeightBound2` and `NormalizedIntegralGenerators`.
The witness is $f(\sigma+g\sigma+g\sigma)+(g\sigma+1+1)$ at original line 14.
Normalisation ([`P.M04462 142–146`](../Edition/P/Varieties/E/EffectiveFinitenessStatementsPart2.lean#L148-L152)) returns $D$, a coordinate change $\gamma$, an integer $0<t$ bounded by the height schedule at $\Delta$, generators $G$ of the moved ideal $\operatorname{move}\gamma I$, the model predicate at degree $D$, `IsGeneralTypeSystem n D G`, and adaptation to $M=tP_S$.
The conductor step is applied at the enlarged scale $\sigma+g\sigma+g\sigma$, at degree $D$, and at $M=tP_S$, whose positivity is $t>0$ times `Finset.prod_ne_zero_iff` for the norms in $S$ (original lines 17–19).
Transport back along $\operatorname{move}\gamma I$ uses `rw [e, …move…]` and `isFunctionField_mulVec_of_move2` (original lines 20–22); the degree and field-degree bounds are weakened by `pow_le_pow_right`.
The only new estimate is the coefficient absorption at original lines 25–38: $t$ is bounded by `heightBound19`, whose logarithmic clause gives $\log t\le r\log(\mathrm{rowSchedule}\ldots)$, and $1+\log(tP_S)+\log\Delta$ is split by `Real.log_mul`, `Nat.cast_prod`, and `Real.log_prod`, then bounded by a multiple of $C(S)$ after generalising $(2r)^{g\sigma+1}$ and $\sum_{w\in S}\log Nw$ and finishing with `nlinarith`.
In formulas, the conductor bound $(2r)^{f(\sigma+g\sigma+g\sigma)}(1+\log(tP_S)+\log\Delta)$ is absorbed into $(2r)^{f(\sigma+g\sigma+g\sigma)+(g\sigma+1+1)}C(S)$, which is exactly the increase $g\sigma+1+1$ in the witness.

### Why the relation suffices for geometric counting

The assembly in `P.M07814 14–34` and `P.M99734 48–65` first produces the bounded relation. A coordinate change gives a bounded family of equations and an exceptional integer of the form $aP_S$ (`P.M04462 142–146`). Over $\mathbb C$, the data in `P.M04462 48–53` describe rational functions $t_i=A_i(x)/A_*(x)$ on a chart. They satisfy $\chi(t)=0$ and $x_i f_j(t)=x_j f_i(t)$. A nonvanishing witness keeps the chart and the inverse coordinates meaningful. These identities explain why the $t_i$ can recover the original coordinate ratios.

`P.M97356 46–57` obtains auxiliary parameters and applies a height estimate. `P.M94002 18–37` and `P.M94002 40–52` transport the identities to a finite extension and bound its degree and the coefficients. `P.M38467 11–38` returns to the original ideal and absorbs $\log(aP_S)$ into the conductor bound.

A relation alone need not specify a single irreducible component. The important refinement at `P.M91868 11–18` is that after extending to $\overline K$ the kernel of evaluation at $t$ is a **minimal prime** of $(\chi)$. For a degree bound $c$ there are at most $c$ such primes for each nonzero polynomial. `P.M66235 13–22` counts them over a finite coefficient set. In `P.M66235 35–47` and `P.M66235 58–69` the proof chooses representatives by these primes. Equal kernels and field generation identify the function fields over $\overline K$. If $n+1>N$, the proof uses the empty list.

### Descending the count to $K$

A geometric class can contain several $K$-birational classes. Inside a fixed geometric field $R/\overline K$, the proof considers the subfields $W$ generated over $K$ by the coordinate ratios. Write $A=\#\operatorname{Aut}_{\overline K}(R)$ and let $c$ be the computable bound on $A$ from `P.M99734 31–33` and `P.M11675 11–17`.

Take $M=AP_S$. A finite list $\mathcal L$ covers the intermediate fields in $\overline K$ of degree at most $c$ satisfying the inertia condition outside $M$. In the source this means their elements are fixed by every automorphism acting trivially on residues at a valuation ring containing $M^{-1}$ (`P.M89221 10–13`). The bound is

$$
\#\mathcal L\le (2M\Delta)^{(2r)^{4(c!+4)}}
$$

by `P.M99734 39–42` and `P.M89228 4–7`. Under the descent hypotheses, including agreement of lifts of inertia fixing the respective subfields, the number of possible $W$ is at most $\#\mathcal L\,c^c$ (`P.M04462 166–172`). `P.M92906 34–61` applies this estimate, chooses representatives and recovers function fields over $K$. The finite union over geometric classes multiplies the two bounds (`P.M41436 30–48`). The proof uses $P_S\Delta\le\exp C(S)$ to put the result in the stated form (`P.M41436 7–15` and `P.M92906 13–30`).

### The estimates inside geometric descent to $K$

The descent count of the previous subsection is assembled from four named estimates.
First, $P_S\Delta\le\exp C(S)$ is [`P.M41436 7–15`](../Edition/P/Varieties/C/ConductorBoundsAndRatioFieldDescent.lean#L13-L21), `prod_absNorm_mul_discr_le_exp`: both sides are rewritten through $\exp(1+\log P_S+\log\Delta)=e\cdot P_S\cdot\Delta$, and $e\ge1$ absorbs the factor $e$.
Second, the reusable absorption lemma is [`P.M41436 17–28`](../Edition/P/Varieties/C/ConductorBoundsAndRatioFieldDescent.lean#L23-L34), `C.RatioFieldDescent.discriminant_estimates_le_bound`:

$$
0\le\Delta,\ 1\le\kappa,\ P\Delta\le e^{\kappa},\ A\le c,\ L\le(2AP\Delta)^e,\ U\le Lc^c
\ \Longrightarrow\
U\le\exp\!\bigl((e(2c+1)+c^2)\kappa\bigr).
$$

Its proof uses $m\le(\exp\kappa)^m$ for every $m$, from $m\kappa+1\le\exp(m\kappa)$, to get $2AP\Delta\le(\exp\kappa)^{2c+1}$, and then `pow_add` and `pow_mul` to collect the exponent.
Third, the covering lemma [`P.M41436 30–41`](../Edition/P/Varieties/C/ConductorBoundsAndRatioFieldDescent.lean#L36-L47), `count2`, chooses for each geometric representative $J$ a finite set $U_J$ of $K$-representatives with $\#U_J\le B$, filters the geometric set by the admissible predicate, and bounds the biUnion by $\#T\cdot B$ via `Finset.card_biUnion_le` and `Finset.sum_le_card_nsmul`.
Fourth, [`P.M41436 43–48`](../Edition/P/Varieties/C/ConductorBoundsAndRatioFieldDescent.lean#L49-L54), `exists_finset_representatives_of_encard_le`, converts an `encard ≤ n` bound on the set of subfields $W$ into a concrete `Finset` of representatives of cardinality at most $n$, by `Set.finite_of_encard_le_coe` and a choice function.

These are applied in [`P.M92906 13–56`](../Edition/P/Varieties/B/BirationalCountAssemblyStep.lean#L19-L62) as follows.
The geometric representatives $T$ come from `birationalClassesFinite` at the same $\sigma$ (original line 23), and `count2` is applied with per-class bound $B=\exp(((2r)^{c_4(c_3\sigma)}(2c_3\sigma+1)+(c_3\sigma)^2)C(S))$ (original lines 24–26).
For a fixed $J$ with a geometric model $R/\overline K$, the automorphism bound gives `ENat.card (R ≃ₐ[Ω] R) ≤ c₃σ`, converted at original line 39 to `Nat.card … ≤ c₃σ` by `ENat.card_eq_coe_natCard`.
With $M=AP_S$, positivity is `Nat.mul_pos Nat.card_pos commonDen` (original line 40), and `boundedFieldExtensionCount` at scale $c_3\sigma$ returns $\mathcal L$ covering every intermediate field of $K$-rank at most $c_3\sigma$ whose elements are `IsFixedByInertiaOver {M⁻¹}` — that is, for each valuation ring of $\Omega$ containing $M^{-1}$, fixed by every $K$-automorphism of $\Omega$ acting trivially on its residue field ([`P.M89221 10–13`](../Edition/P/Hypersurfaces/A/ArithmeticOrbitFinitenessAssembly.lean#L17-L20)).
The hypothesis of `FamilyCountByFields` ([`P.M04462 166–172`](../Edition/P/Varieties/E/EffectiveFinitenessStatementsPart2.lean#L172-L178)) is then verified for the family $\mathcal F$ of fields $W$ generated by coordinate ratios in three parts: finite generation over $K$ by `dropUnit` and `fg_of_adjoin_ratios`, relative algebraic closedness of $K$ in $W$ by `interp` (every element of $W$ algebraic over $K$ belongs to $K$), and $\operatorname{adjoin}\Omega(W)=\top$; the inertia-agreement clause is discharged by `o.secondExport` together with the computation $v_O(M)=1$ extracted from $v_O(M^{-1})\le1$ and integrality of $M$ (original lines 47–55).
The factorial witness feeding $c_4$ is $4(s!+4)$: [`P.M89228 4–7`](../Edition/P/AdditionalResults/C/ComputableFactorialBound.lean#L9-L12) defines it as $(1+s!+2+1)\cdot4$ with computability from `o.addClosure`. This proof applies `finite_bounded_discriminant_fields o.hull` directly and leaves its `unramifiedDiscriminantBound` argument unused.
The automorphism witness $c_3$ itself comes from [`P.M11675 11–17`](../Edition/P/Varieties/A/AutomorphismCountStep.lean#L16-L22): the map $G$ supplied by the foundations is used at $\sigma+1$, a bounded model $\langle gt,T,\xi,a,b,c\rangle$ is chosen, and $\#\mathrm{Aut}$ is bounded by $\#\mathrm{AlgHom}$ through `card_algEquiv_le_card_algHom`.
Finally the per-class representatives are chosen by `exists_finset_representatives_of_encard_le`, and `C.RatioFieldDescent.discriminant_estimates_le_bound` at original line 56 combines $A\le c_3\sigma$, the bound on $\#\mathcal L$, $\#\mathcal F\le\#\mathcal L\cdot(c_3\sigma)^{c_3\sigma}$, and $P_S\Delta\le\exp C(S)$ into the per-class exponential; `exp_add` and `add_mul` at original lines 28–30 then glue it to the geometric bound.

### When birational representatives give isomorphism representatives

`IsRigid` is a specific disjunction here. A canonically polarised variety has a generating family of regular pluricanonical coefficients presenting the same model. The other branch requires $n=2$ and a minimal surface, defined by `IsGeneral` in dimension two together with the generation condition. The latter compares valuation sizes of the generating family with powers of Jacobian determinants on local functions (`Statements.ShafarevichVarieties 187–190` and `Statements.ShafarevichVarieties 197–206`).

For two presentations in a common field, `SameModel` requires equality of the local function sets at **every** valuation ring containing $K$ (`Statements.ShafarevichVarieties 180–185` and `Statements.ShafarevichVarieties 194–195`). `P.M68290 78–96` establishes one inclusion by splitting into the two rigidity cases, then exchanges the models to get equality. The selection lemma at `P.M68290 58–60` allows representatives to be chosen from the rigid objects themselves without increasing the list size. This makes the two-sided argument applicable.

Finally `P.M07013 10–30` adds the exponents for the bounded relation and birational count to obtain one $G$ valid for all three results. `P.M78656 18` passes it to `Statements.ShafarevichVarietiesProvedB 24–42` and `Statements.ShafarevichVarietiesProvedB 44–61`, where the public smoothness predicates are matched and both finite sets are retained.

### The rigidity and adapter arguments, field by field

[`P.M68290 78–96`](../Edition/P/Varieties/H/HeightIngredientInterfaces.lean#L84-L102) is `rigid_implies_general_and_sameModel`; once the input predicates are named, its proof separates into the three constructions `gen`, `fr`, and `le` below.
The three inputs are `LocalRingInclusion` ([`P.M68290 37–39`](../Edition/P/Varieties/H/HeightIngredientInterfaces.lean#L43-L45)): given `HasSmoothCanonicalModel` for both $x$ and $x'$, `HasRegularDerivationBound` for both $\psi$ and $\psi'$, and `SameModel x' ψ'`, one has $\mathrm{Local}_{x'}(O)\subseteq\mathrm{Local}_x(O)$ at every $O$ over $K$;
`SurfaceLocalRingInclusion` ([`P.M68290 51–53`](../Edition/P/Varieties/H/HeightIngredientInterfaces.lean#L57-L59)), the same inclusion at $n=2$ given `HasSmoothCanonicalModel 2` for both $x$ and $x'$ and `HasRegularDerivationBound` on $\psi'$ alone (without needing `SameModel x' ψ'` or $\psi$); and `CanonicalImpliesGeneral` ([`P.M68290 55–56`](../Edition/P/Varieties/H/HeightIngredientInterfaces.lean#L61-L62)).
Inside the proof:

* `gen` at original line 81 eliminates the disjunction `IsRigid`: the canonical branch is `g N n d K I`, and the surface branch is `h.1 ▸ h.2.1` with $h.1:n=2$ rewriting the dimension in `IsGeneral 2 d I`.
* `fr` at original lines 82–84 produces, for either branch and either presentation $x$, a tuple $\psi$ with `HasRegularDerivationBound K n x ψ`: from the canonical branch by `.imp … k.1` discarding `SameModel`, and from the surface branch by the cast $h.1:n=2$.
* `le` at original lines 85–95 builds `HasSmoothCanonicalModel` for both tuples at degree $d$ from `gen` — its fields are `(gen I h).1`, `(gen I h).2.1`, and the generic point — then cases on the second rigidity disjunct: canonical gives $\psi',k',e$ with `SameModel x' ψ'` and applies `LocalRingInclusion`; surface gives $\psi',k'$ by `h'.2` and applies `SurfaceLocalRingInclusion`.
* Equality at original line 96 is `Set.Subset.antisymm` of the two inclusions, which is exactly `SameModel2` as equality of the `Local` sets at every $O$ over $K$.

The selection step in the same module, [`P.M68290 58–60`](../Edition/P/Varieties/H/HeightIngredientInterfaces.lean#L64-L66), is `BirationalRepresentativeSelection`: from representatives $T$ for a set $\mathcal I$ of ideals up to `Birational2 K` it returns $T'$ with $\#T'\le\#T$ such that for each $I\in\mathcal I$ there is $J\in T'\cap\mathcal I$ sharing a common $R$ with generic points for $I$ and $J$.
In `cases_of_input_bound` this is applied at original lines 111–114 to $\mathcal I=\{I:\text{rigid}\wedge\text{GoodOutside}\}$ and the birational set $T$ obtained from the imported general case, so the isomorphism conclusion can use representatives that are themselves rigid — the hypothesis `iso` needs — without changing the bound; the parallel second component at original lines 116–120 is the same argument for the other imported statement.

The final single function is [`P.M07013 10–30`](../Edition/P/Varieties/G/GeneralCaseFromSpecializations.lean#L16-L36).
Its witness is $f+g$ at original line 13, with computability from `((o.addClosure _ _).2 hf hg).1`.
The conversion `hIdealImp` at original lines 21–22 sends `ImportedIsGeneral` plus `GoodOutside2` to `IsAdmissibleVariety` by appending the `GoodReductionAwayFromS` input `hAbsSumLe`, and `up` at original lines 18–20 is monotonicity of $(2r)^cC(S)$ in $c$ from `Nat.pow_le_pow_right`.
The returned triple at original lines 27–30 is, in order, the bounded relation weakened from exponent $f$ to $f+g$ by `SizeBound2.up` and `up`, the birational set $T$ weakened by `c' := c.trans (exp_le_exp.2 (up _ le_add_left))`, and the selected set $T'$ with cardinality `(Nat.cast_le.2 l).trans c'` and the isomorphism conclusion from `iso`.

The public adapter then only translates predicates.
[`Statements.ShafarevichVarietiesProvedB 6–22`](../Edition/Statements/ShafarevichVarietiesProvedB.lean#L13-L29) is fifteen definitional equalities proved by fifteen `rfl`s: `subst`, `cond`, `Regular`, `GeneralType`, `IsSaturated`, `tangent`, `move`, `IsFunctionField`, `Birational`, `Smooth`, `GoodOutside`, `Local`, `SameModel`, `Generate`, `Isomorphic`.
`isSmooth_iff_imported` at original lines 24–26 rebuilds the structure from its two fields in both directions.
Only that smoothness conjunct changes in `IsGeneral` and `IsCanonicallyPolarised`, handled by `and_congr … Iff.rfl` at original lines 28–34; `IsMinimalSurface` adds `and_congr (general_variety_iff_imported 2 d I) Iff.rfl` at original lines 36–38, and `IsRigid` combines the two by `or_congr` at original lines 40–42, preserving the conjunct $n=2$.
In `generalCase_iff_imported` at original lines 44–55 both directions keep the same $G$, the same computability proof, and the same $T,T'$ with their cardinality bounds; only the hypotheses are converted, by `.2` in one direction (original lines 49–50) and by `.1` in the other (original lines 54–55).
`published_result` at original lines 60–61 is `iff.2`, applied to `CollectedHeightResults.importedShafarevichForVarieties`, which [`P.M78656 18`](../Edition/P/AdditionalResults/C/CollectedHeightBoundResults.lean#L23) defines as `importedLogarithmicGeneralBound`; this closes Part B at exactly the $G$ of `P.M07013`.

For the two counting arguments, locate part 2 of the [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) using the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-01 P.M72386
python3 scripts/inventory.py --copies project-01 P.M92906
python3 scripts/inventory.py --read . project-01 P.M92906 | cat -n | sed -n '34,61p'
```
