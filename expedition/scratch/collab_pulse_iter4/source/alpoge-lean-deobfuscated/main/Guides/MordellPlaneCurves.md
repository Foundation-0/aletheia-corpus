# How genus enters the height bound for plane curves

The proof turns a geometric hypothesis into a **lower bound for the degree of a denominator**. That forces two polynomial norms to have limited common factors. A separate arithmetic argument then bounds a coordinate of the transformed curve. The last step transfers this estimate back to the original point.

The [reading edition](../EntryPoints/project-11/MordellPlaneCurves.lean#L22-L35) identifies five definitions and the final theorem. This guide follows the Alpöge–Anonymous–Claude project 11 source, without a fresh Lean build or independent verification of the inputs.

## What the statement assumes

Let $K$ be a number field of degree $d$, choose an embedding into $k=\overline{\mathbb Q}$, and let $G\in K[X,Y]$ have total degree at most $\delta$. Write $h(z)=\mathrm{logHeight}_1(z)/d$ and suppose $h(G_m)\le\eta$ for every coefficient. For a solution $G(x,y)=0$ in $K$, `Statements.MordellPlaneCurves 57–68` gives, with $X_\ast=15\delta d$,

$$
\max(h(x),h(y))\le
X_\ast^{2\cdot10^9d}(1+\eta+\log|\operatorname{disc}K|)
+X_\ast^{4\cdot10^{16}d}.
$$

The extra predicate `HasLargeHeight` is easy to misread. It contains **no numerical height inequality**. After mapping coefficients to $k$, it requires irreducibility and a field $\Omega=k(u,v)$ with $u$ transcendental, $G(u,v)=0$ and genus $g\ge2$ (`Statements.MordellPlaneCurves 45–47`). The pair $u,v$ lives in the function field, whereas $x,y$ are the coordinates of the point being bounded.

The genus convention is explicit. The places are surjective discrete valuations trivial on nonzero constants. For every divisor $D$ of sufficiently large degree, the dimension of the span of functions satisfying the valuation bounds is $\deg D+1-g$ (`Statements.MordellPlaneCurves 32–41`). In particular the argument uses the function-field genus. The statement makes no smoothness assumption on the displayed plane equation.

`P.M09518 6–14` applies a coordinate estimate at indices $0$ and $1$. The proof of that estimate in `P.M00823 20–29` separates the change of model (`w415927`) from the arithmetic height inequality (`w238596`).

## Choose a function that detects ramification

The first model has a transcendental parameter $t$, degree $N=[\Omega:k(t)]\le\delta$, a derivation $\partial$ with $\partial t=1$, and a generator $y_\ast$ satisfying a monic polynomial $g_0(t,Y)$. All poles of $t$ are simple. The integral model includes a nonzero $\Delta(t)$ and a polynomial $B$ with

$$
B\,\partial_Y g_0\equiv \Delta\pmod{g_0}.
$$

See `P.M39105 9–24`, `P.M39105 41–59` and the existence statement in `P.M39105 104–112`. The set $S$ of roots of $\Delta$ contains all finite branch values and has size at most $2\delta^3$ (`P.M96308 140–155`).

A second generator $s$ is integral over $k[t]$ and satisfies $\operatorname{ord}_Q(\partial s)=-(e_Q-1)$ whenever $Q$ lies over a finite $b$ with $e_Q=\operatorname{ord}_Q(t-b)\ge2$. This is the additive-order version of the `WithZero.exp` convention in `P.M39105 20–24`. The exact pole order matters.

* At each ramified place, `P.M17647 30–46` isolates a proper subspace of choices to avoid. The proof uses coefficients $j^{i+\delta h}$ indexed by pairs $(h,i)$, with $0\le i<\delta$. The exponents are distinct. `P.M17647 47–83` chooses a single bounded $j$ avoiding the exceptional subspaces and produces an integral function $w$.
* Another finite exclusion chooses $0\le c\le\delta^2+2\delta^4$ so $s=w+cy_\ast$ generates the field over $k(t)$ and retains the required derivative poles (`P.M17647 109–124` and `P.M17647 156–175`). `P.M96308 133–139` uses a representation $s=A(t,y_\ast)/\Delta(t)^{2\delta^5+1}$.

### How one power vector and one shift give an adapted generator

The bullets above summarize `auxiliary_function_of_local_bounds` in `P.M17647` ([reading edition](../Edition/P/ExplicitBounds/R/RamificationAuxiliaryFunctionAssembly.lean#L36-L181)). The theorem `adaptedGeneratorReduction` uses four local estimates and the iterated derivative numerator bound. It gives each presented model a numerator $A$ of size `HasBivariateSizeBound A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1))` with $s=A(t,y)/\Delta(t)^{2\delta^5+1}$ an adapted generator ([statement](../Edition/P/ExplicitBounds/F/FunctionFieldModelReductionStatements.lean#L128-L135)). Here $k=\overline{\mathbb Q}$ and $y$ denotes the original generator $y_\ast$. Bare line numbers below refer to `RamificationAuxiliaryFunctionAssembly.lean`. The proof makes two finite choices, $j$ and then $c$, each by counting.

1. **One exceptional subspace per ramified place.** For each $v$ in `chart.finiteRamifiedPlaces` with index $e\ge2$, `BoundedMonicModel.exists_derivative_exception_submodule` gives a proper subspace $W_v$ of $(\overline{\mathbb Q})^{(2\delta^3+1)\times\delta}$ such that for every coefficient vector outside $W_v$, the resulting weighted derivative $w$ satisfies $|\partial w|_v=\exp(e-1)$ ([L43–L52](../Edition/P/ExplicitBounds/R/RamificationAuxiliaryFunctionAssembly.lean#L43-L52)). `BoundedMonicModel.ramified_places_finite_and_card_le` bounds the number of such places by $2\delta^4$ (L42).
2. **A single power vector avoids them all.** The exponent map $\varepsilon(h,i)=i+\delta h$ is injective because division by $\delta$ recovers $(h,i)$ (`hε`, L53–L65), and its maximum is at most $\delta(2\delta^3+1)$ (`hsup`, L66–L72). `exists_power_vector_avoiding_subspaces` ([power-vector argument](../Edition/P/ExplicitBounds/P/PowerVectorsAvoidProperSubspaces.lean#L56-L84)) chooses a nonzero linear form $\varphi_v$ vanishing on $W_v$ for each ramified $v$. Then $j\mapsto\varphi_v((j^{\varepsilon(p)})_p)$ is a nonzero polynomial of degree at most $\max\varepsilon$. If there are $r$ ramified places, their polynomials have at most $r\max\varepsilon$ roots in total. Among $0,\dots,r\max\varepsilon$ there is therefore a $j\le 2\delta^4\cdot\delta(2\delta^3+1)$ that works for every $v$ at once (`hj'`, L73–L78). Injectivity of $\varepsilon$ keeps this polynomial nonzero.
3. **The resulting $w$ is integral.** With $c_p=j^{\varepsilon(p)}$, `hwEq` rewrites $w$ as the iterated weighted derivative of $\mathrm{powerCoeffPolynomial}(t,y)/\Delta(t)$ (L79–L83). `BoundedMonicModel.iterated_quotient_is_integral` gives integrality over $\overline{\mathbb Q}[t]$ (L87–L89), and the numerator bound `hN` supplies $A'$ with $w=A'(t,y)/\Delta(t)^{2\delta^5+1}$ (L84–L86).
4. **Few bad shifts.** Consider $w+cy$. `finite_bad_primitive_shifts` ([primitive-element exceptions](../Edition/P/ExplicitBounds/P/PrimitiveElementShiftExceptions.lean#L14-L18)) shows that at most $[\Omega:k(t)]^2\le\delta^2$ constants fail to give $k(t,w+cy)=\Omega$. At each ramified $v$ the derivative $\partial w$ already has valuation $\exp(e-1)$, so `valuation_drop_scalars_subsingleton` ([valuation argument](../Edition/P/ExplicitBounds/R/RamifiedPlacesAndDerivativeValuations.lean#L126-L141)) leaves at most one $c$ that lowers the pole of $\partial w+c\,\partial y$ (`hBadSubsingleton`, L94–L97). Subtracting the sums for two such constants $c_1\ne c_2$ would give $|(c_1-c_2)\partial y|_v<\exp(e-1)$. Since $|c_1-c_2|_v=1$, we would have $|\partial y|_v<\exp(e-1)$. Subtracting $c_1\partial y$ from the first sum would then force $|\partial w|_v<\exp(e-1)$, a contradiction.
5. **Pigeonhole on $\{0,\dots,\delta^2+2\delta^4\}$.** The bad locus has at most $\delta^2+2\delta^4$ elements (`hBadCard2`, L107–L114), so some natural $c\le\delta^2+2\delta^4$ avoids it (L115–L121). This gives `hPrimitive` (L122–L125) and `hNotBad` (L126–L130).
6. **Exact pole order.** The numerator is $A'+cY\Delta^{2\delta^5+1}$ (`hValueEq`, L147–L154), and its size bound is absorbed by `auxiliary_cost_le_twelfth_power` ([size estimate](../Edition/P/ExplicitBounds/P/PowerCoefficientAuxiliaryPolynomials.lean#L183-L187)), which uses the bounds on $j$ and $c$ together with $1\le\delta$ and $0\le\Lambda$ (L41, L131–L133). At each ramified $v$, `hNotBad` gives $|\partial s|_v\ge\exp(e-1)$. The place $v$ lies over a finite value, hence $|t|_v\le1$ (L174–L181). Integrality over $k[t]$ now gives $|s|_v\le1$, so `derivative_valuation_le_of_integral` ([L89–L90](../Edition/P/ExplicitBounds/R/RamifiedPlacesAndDerivativeValuations.lean#L89-L90)) gives the reverse inequality, and `le_antisymm` closes the proof (L163–L181). The private lemma `DifferentialFunctionFieldChart.over_ramification_index_unique` (L18–L34) identifies the index chosen in step 1 with the index in the goal. It does so by showing that a place lies over only one branch value $b$.

This is why both constants are explicit. The bound on $j$ multiplies the number of ramified places by the largest exponent, and the bound on $c$ adds the primitive-element exceptions to at most one bad shift per ramified place. Together they fit under the factor $(\delta+2)^{12}(\Lambda+1)$ recorded in `BoundedAdaptedGeneratorExists` (`P.M39105`).

### The exceptional subspace, the ramified place count and integrality

Steps 1 and 3 use three helpers by statement. Their proofs are opened here. The local estimate packages they consume stay inputs.

**The exceptional subspace is defined by failure.** For a coefficient vector $c$, write $w_c$ for the weighted derivative of the quotient in `weightedDerivativeOfQuotient`. The subspace $W_v$ is the set of $c$ with $|\partial w_c|_v<\exp(e-1)$ ([definition and proof](../Edition/P/ExplicitBounds/G/GenericDerivativeAtRamifiedPlaces.lean#L145-L187), `P.M67399`).

It is a subspace because $c\mapsto w_c$ is additive and homogeneous ([linearity](../Edition/P/ExplicitBounds/G/GenericDerivativeAtRamifiedPlaces.lean#L101-L109)). Constants from $\overline{\mathbb Q}$ have valuation at most $1$ at $v$. So scaling cannot raise $|\partial w_c|_v$.

Properness needs one good vector. The uniformizer input supplies $c_0$ together with the value $\exp(-1)$. The pole-clearing input identifies $|w_{c_0}|_v$ with that value. Then the uniformizer derivative estimate gives $|\partial w_{c_0}|_v=\exp(e-1)$. So $c_0\notin W_v$.

Outside $W_v$ the reverse inequality is the only issue. Every $w_c$ satisfies $|w_c|_v\le1$ ([bound](../Edition/P/ExplicitBounds/G/GenericDerivativeAtRamifiedPlaces.lean#L111-L143)). The numerator sum is at most $1$ because $|t|_v\le1$ and $|y|_v\le1$. The denominator $\Delta(t)$ has valuation $\exp(-em)$, where $m$ is the multiplicity of $b$ as a root of $\Delta$.

Here $m\le\deg\Delta\le2\delta^3$ and $e\le\delta$, so $em\le2\delta^4$. The quotient is therefore at most $\exp(2\delta^4)$. The pole-clearing input absorbs exactly this allowance. It applies because $R(b)=0$ and $R'(b)\ne0$ at a root $b$ of $\Delta$. Separability of $R$ gives the second fact.

With $|w_c|_v\le1$, the integral derivative estimate gives $|\partial w_c|_v\le\exp(e-1)$. Membership failure gives the reverse inequality. Hence equality outside $W_v$.

**Ramified places lie over roots of $\Delta$.** The count is `ramified_places_finite_and_card_le` ([proof](../Edition/P/ExplicitBounds/R/RamifiedPlacesAndDerivativeValuations.lean#L169-L206), `P.M09587`). Let $S$ be the roots in $\overline{\mathbb Q}$ of the mapped polynomial $\Delta$. Roots are at most the degree, so $|S|\le2\delta^3$.

Each finite ramified place lies over some $b\in S$. The uniformizer input gives $\Delta(b)=0$ at its branch value. Over a fixed $b$ there are at most $\delta$ places. The finite place input bounds the fiber by the covering degree, and the covering degree is at most $\delta$.

So the ramified places number at most $2\delta^3\cdot\delta=2\delta^4$. Finiteness comes from the same bound, read as an extended cardinal estimate.

**Integrality is checked place by place.** The third helper is `iterated_quotient_is_integral` ([proof](../Edition/P/ExplicitBounds/I/IntegralityOfTransformedQuotients.lean#L65-L122), `P.M57891`). The finite place input reduces integrality over $\overline{\mathbb Q}[t]$ to one check. At every place $v$ with $|t|_v\le1$, the transformed quotient must have valuation at most $1$.

Such a place lies over a value $b$ with index $e\le\delta$. As above, $\Delta(t)$ has valuation $\exp(-em)$ for the root multiplicity $m$ of $b$. Also $|y|_v\le1$, so every evaluated numerator polynomial has valuation at most $1$.

If $\Delta(b)=0$, then $m\le2\delta^3$ and $em\le2\delta^4$. The quotient $A(t,y)/\Delta(t)$ is at most $\exp(2\delta^4)$. The pole-clearing input applies, again using $R(b)=0$ and $R'(b)\ne0$. It returns valuation at most $1$ after the weighted derivative.

If $\Delta(b)\ne0$, then $m=0$ and $\Delta(t)$ has valuation $1$. The numerator bound rewrites the transformed quotient as an evaluated polynomial divided by a power of $\Delta(t)$. The numerator has valuation at most $1$. The denominator power has valuation $1$. So the value is at most $1$ in this case too.

The packages behind these proofs remain inputs. They are the finite place bounds, the pole-clearing operator bounds, the uniformizer bound, the local derivative estimate and the numerator bound.

## Why the denominator degree exceeds twice the covering degree

The crucial lemma is `v796865` in `P.M62953 31–256`. Its compact statement appears in `P.M39105 87–92`. It gives $N\ge2$ and an integer $0\le l\le |S|N$ such that **every** representation

$$
\nu(t)=\operatorname{Norm}_{\Omega/k(t)}(l+\partial s)
=\frac{A_0(t)}{B_0(t)},\qquad B_0\ne0
$$

has $\deg B_0>2N$. Here is the role of the shift $l$.

1. Form the divisor $R=\operatorname{div}(dt)+2(t)_\infty$. Simple poles give $R_Q=0$ over infinity. At a finite point its coefficient is $e_Q-1$. `P.M62953 61–89` calculates $\deg R=2g-2+2N$.
2. When taking a norm, a zero on one sheet could cancel a pole on another. Over each $b\in S$ there are at most $N$ points. Avoid the negatives of the residue values of $\partial s$ at those points. Among $|S|N+1$ consecutive integers one works (`P.M62953 103–149`). Adding this constant leaves every existing pole of order $e_Q-1$ intact (`P.M62953 150–161`).
3. At each $b\in S$ the order of the norm is at most the negative of the sum of the ramification contributions above $b$ (`P.M62953 178–198`). The corresponding powers of $T-b$ must divide $B_0(T)$. Summing over the distinct $b$ gives $\deg B_0\ge2g-2+2N>2N$ (`P.M62953 217–256`).

This last strict inequality is where genus at least two makes a difference. For genus one the displayed degree calculation gives only $2N$.

### The divisor $R$: local coefficients, degree and support

The denominator degree bound in `exists_shift_large_norm_denominator` (`v796865`) comes from the divisor `R := differentialDivisor AlgNumbers t + (2 : ℤ) • (principalDivisorOfFunction AlgNumbers t)⁻` (`P.M62953 61`). By `differential_divisor_apply`, the coefficient of the first summand at $Q$ is `differentialOrder`, namely $\operatorname{ord}_Q(dt/du_Q)$ for the uniformizer $u_Q$.

* **Genus and $N\ge2$.** `hgg` (`P.M62953 40–45`) uses `Genus2.eq` to identify the hypothesis `Genus2 Ω g` with the canonical value `genus2`. `hn2` (`P.M62953 46–60`) handles $N=[\Omega:k(t)]=1$. In that case $k(t)=\Omega$, `genus_eq_zero_of_adjoin_eq_top` gives genus $0$, contradicting $g\ge2$.
* **Poles of $t$.** If $|t|_Q>1$, `unramifiedAtInfinity` forces $|t|_Q=\exp(1)$, so $\operatorname{ord}_Qt=-1$. Then `deriv_order_eq_order_sub_one` gives $\operatorname{ord}_Q(dt/du_Q)=-2$, while $(t)_\infty$ contributes $2\cdot1$. Hence $R_Q=0$ (`hRZeroOfOrderNeg`, `P.M62953 62–71`).
* **Zeros of $t-b$.** If $e=\operatorname{ord}_Q(t-b)>0$, then $t$ is integral at $Q$, so the pole term vanishes. Since $d(t-b)=dt$, the same lemma gives $R_Q=e-1$ (`hRamificationCoeffAtFinitePlace`, `P.M62953 72–85`).

`deriv_order_eq_order_sub_one` needs the order to be nonzero as an element of $k$ (hypothesis `hn`). The orders $-1$ and $e>0$ satisfy this because $k=\overline{\mathbb Q}$ has characteristic $0$.

The degree `hDegreeR` (`P.M62953 86–89`) needs no local information:

$$
\deg R=\deg\operatorname{div}(dt)+2\deg(t)_\infty=(2g-2)+2N.
$$

The first term is `(canonical_degree_and_dimension hsep).1`, which applies because $t$ is separating. The second is `degree_pole_divisor_eq_finrank`, so $\deg(t)_\infty=[\Omega:k(t)]$. Then `hgg` rewrites $g$ on the right-hand side as `genus2 AlgNumbers Ω`.

A place $Q$ that is not a pole of $t$ has a residue $b=Q.\mathrm{ev}(t)$ with $\operatorname{ord}_Q(t-b)>0$ (`hfin`, `P.M62953 90–91`). By the two local formulas, $R_Q\ne0$ forces $e_Q\ge2$. `hDerivativePoleAtRamification` (`P.M62953 92–101`) then puts $b$ in $S$ by the branch hypothesis `hS`, and `isAdaptedGenerator` gives $|\partial s|_Q=\exp(e_Q-1)$. The proof uses this twice.

1. **The shifted value is nonzero.** Since $\deg R>0$, some $Q$ has $R_Q>0$. At this ramified place $x=l+\partial s$ has a pole of order $e_Q-1$ (`hShiftPreservesRamifiedPole`, `P.M62953 150–161`). Thus $x\ne0$ (`P.M62953 199–209`), and `norm_ne_zero` gives $\operatorname{Norm}(x)\ne0$ (`P.M62953 215`).
2. **The pushforward lies over $S$.** Let $\pi$ be `simpleSubfieldInclusion t` and $P'_b$ the zero of $y-b$ on $k(t)$, where $y$ is the generator $t$. If $(\pi_*R)(P)\ne0$, then some $Q$ above $P$ has $R_Q\ne0$. Thus $b=Q.\mathrm{ev}(t)\in S$, and `generator_sub_const_zero_fiber_order` gives $P=P'_b$ (`hsupp`, `P.M62953 235–248`). Distinct $b$ give distinct $P'_b$ because $b$ is the residue of $y$ there (`hinj`, `P.M62953 230–234`).

Combining `hsum` (`P.M62953 249–251`) with `FunctionFieldMorphism.degree_push` (`P.M62953 254–255`) gives

$$
2g-2+2N=\deg R=\deg\pi_*R=\sum_{b\in S}(\pi_*R)(P'_b).
$$

Each summand is $\sum_{Q\mid P'_b}(e_Q-1)\ge0$ (`hPushNonneg`, `P.M62953 182–187`), so `Int.toNat` changes no exponent.

For $b\in S$, `hNormOrderLeNegRamification` (`P.M62953 188–198`) bounds $\operatorname{ord}_{P'_b}\operatorname{Norm}(x)\le-(\pi_*R)(P'_b)$. Since $|y|_{P'_b}\le1$, `valuation_aeval_le_one4` gives $\operatorname{ord}_{P'_b}A(y)\ge0$. Therefore $\operatorname{Norm}(x)B(y)=A(y)$ forces $\operatorname{ord}_{P'_b}B(y)\ge(\pi_*R)(P'_b)$. Then `linear_pow_dvd_of_valuation_bound` turns this into $(X-b)^{(\pi_*R)(P'_b)}\mid B$ (`hdvd`, `P.M62953 217–229`). `sum_root_exponents_le_natDegree` (`P.M62953 22–29`) multiplies these pairwise coprime factors, giving $2g-2+2N\le\deg B$. With $g\ge2$, the final `omega` yields $\deg B>2N$ (`P.M62953 252–256`).

### The derivative order drop, linear factor divisibility and root exponent count

Three helpers in the argument above are used by statement. Their proofs are opened here.

**Differentiating drops the order by one.** The lemma is `deriv_order_eq_order_sub_one` ([proof](../Edition/P/ExplicitBounds/D/DifferentialDivisorsAndLocalOrders.lean#L89-L107), `P.M45223`). Write $n=\operatorname{ord}_Q f$ and $u$ for the uniformizer at $Q$, so $|u|_Q=\exp(-1)$. First $f=w u^n$ with $|w|_Q=1$ ([unit part](../Edition/P/ExplicitBounds/D/DifferentialDivisorsAndLocalOrders.lean#L57-L63)).

The Leibniz rule for the derivation $\partial$ with $\partial u=1$ gives

$$
\partial f=n\,w\,u^{n-1}+u^n\,\partial w
$$

([expansion](../Edition/P/ExplicitBounds/D/DifferentialDivisorsAndLocalOrders.lean#L70-L75)).

The first term has valuation $\exp(1-n)$. The constant $n$ is nonzero in $k$ by hypothesis, so it has valuation $1$, and $|w|_Q=1$ while $|u^{n-1}|_Q=\exp(1-n)$. The second term is strictly smaller. Since $|w|_Q\le1$, the derivative $\partial w$ still has valuation at most $1$ ([integral derivative](../Edition/P/ExplicitBounds/D/DifferentialDivisorsAndLocalOrders.lean#L65-L68)).

So $|u^n\partial w|_Q\le\exp(-n)<\exp(1-n)$.

A sum whose terms have different valuations takes the larger valuation. Hence $|\partial f|_Q=\exp(1-n)$, the derivative is nonzero, and $\operatorname{ord}_Q(\partial f)=n-1$.

This is the step behind both local coefficients of $R$. Order $-1$ at a pole of $t$ gives $-2$, and order $e>0$ at a zero of $t-b$ gives $e-1$.

**A valuation bound forces a linear power to divide.** The lemma is `linear_pow_dvd_of_valuation_bound` ([proof](../Edition/P/ExplicitBounds/F/FiberwiseIntegralityAndRamification.lean#L20-L50), `P.M26334`). For a nonzero polynomial $p\in k[X]$ and $e\in\mathbb N$, let $m$ be the multiplicity of $c$ as a root of $p$, so $p=(X-c)^m q$ with $q(c)\ne0$. The place $Q$ satisfies $|y-c|_Q=\exp(-1)$, and then $|y|_Q\le1$ because $|c|_Q\le1$.

The cofactor evaluates to a unit at $y$. Write $q(X)=q(c)+(X-c)r(X)$, so $q(y)=q(c)+(y-c)r(y)$. The constant $q(c)$ is nonzero, hence $|q(c)|_Q=1$. Also $|r(y)|_Q\le1$ since $|y|_Q\le1$, so $|(y-c)r(y)|_Q<1$. The sum therefore has valuation $1$.

It follows that $|p(y)|_Q=\exp(-m)$. The hypothesis $|p(y)|_Q\le\exp(-e)$ then gives $e\le m$, and a root multiplicity of at least $e$ is the same as $(X-c)^e$ dividing $p$. In the denominator argument this turns the order bound at $P'_b$ into the factor $(X-b)^{(\pi_*R)(P'_b)}$ dividing $B$.

**Root exponents add up inside the degree.** The lemma is `sum_root_exponents_le_natDegree` ([proof](../Edition/P/ExplicitBounds/N/NormDenominatorDegreeBound.lean#L28-L35), `P.M62953 22–29`). Suppose $(X-b)^{k_b}$ divides a nonzero polynomial $p$ for every $b$ in a finite set $S$. Distinct linear factors are coprime, and so are their powers. The whole product $\prod_{b\in S}(X-b)^{k_b}$ therefore divides $p$.

Each factor is monic of degree $k_b$, so the product is monic of degree $\sum_{b\in S}k_b$. A divisor of a nonzero polynomial has degree at most the degree of the polynomial. Hence $\sum_{b\in S}k_b\le\deg p$. Applied with $k_b=(\pi_*R)(P'_b)$, this is the step that converts the separate divisibilities at each $b\in S$ into $\deg B\ge2g-2+2N$.

The inputs below these proofs stay cited by statement. They are the integral derivative estimate for a uniformizer, the evaluation bound at an integral point, and the library facts on coprime linear factors and degrees of divisors.

## Translate the denominator into a polynomial condition

The new equation $F(U,V,Z)$ is monic of degree $N$ in $Z$. Its coefficient of $Z^i$ is homogeneous of degree $a(N-i)$ in $U,V$, where $a=28\delta^9$. It satisfies $F(1,t,s)=0$. The factor $28$ comes from $2\delta\cdot14\delta^8$ (`P.M39105 131–142` and `P.M96308 163–172`).

Take the two norms, in the algebra obtained by adjoining a root of $F$, of

$$
F_Z\qquad\text{and}\qquad -F_V+lU^{a-1}F_Z.
$$

Call them $D_0,D_1$. The defining condition `v999155` in `P.M40876 13–32` requires that every common divisor $H$ satisfy

$$
\deg H+2N<aN(N-1).
$$

Differentiating $F(1,t,s)=0$ gives $-F_V=F_Z\,\partial s$ at the point. Thus $D_1(1,t)=D_0(1,t)\nu(t)$ with $D_0(1,t)\ne0$ (`P.M09888 338–361`). Write $D_0=HB$ and $D_1=HA$. Cancellation makes $B(1,t)$ a denominator for $\nu$, so $\deg B\ge\deg B(1,t)>2N$. Combining this with the degree bound on $D_0$ proves the common-divisor inequality (`P.M09888 406–433`).

### Differentiating the weighted equation and comparing the two norms on a common divisor

The theorem is `data_of_norm_denominator_bound`, proved in [NormDenominatorToPolynomialData.lean:312-L439](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L312-L439) (`P.M09888 306–433`). It proves the implication `dataFromNormDenominatorBound` stated in [FunctionFieldModelReductionStatements.lean:100-L108](../Edition/P/ExplicitBounds/F/FunctionFieldModelReductionStatements.lean#L100-L108) (`P.M39105 94–102`), whose inputs are $1\le a$, $2\le N$ (here $N$ is the covering degree), the weighted monic form, generation by $s$, the equation $G(1,t,s)=0$, and the shifted-denominator property $hR$. That last property — every representation over $k=\overline{\mathbb Q}$ of $\nu=\operatorname{Norm}(l+\partial s)$ has denominator degree $>2N$ — is **assumed** in this theorem; its proof is the preceding denominator section.

The equation $G$ (called $F$ above) belongs to $K[U,V][Z]$, with $K$ a number field. The embedding $i:K\to k$ supplies the coefficients for evaluation in $k(t)$ and in $\Omega$. The weighted form is `WeightedMonicForm`, in [NumberFieldCurveHeightStatementsPart2.lean:19-L23](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatementsPart2.lean#L19-L23) (`P.M40876 13–17`): monic of degree $N$ with coefficient of $Z^j$ homogeneous of degree $a(N-j)$ for $j\le N$. The norm construction is `normInAdjoinRoot G H` (the norm from adjoining a root of $G$), applied in `WeightedCurveData.R` to `derivative G` and to the directional derivative `weightedDirectionalDerivative G α β lam`, both defined in [NumberFieldCurveHeightStatementsPart2.lean:24-L30](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatementsPart2.lean#L24-L30) (`P.M40876 18–24`). The target structure `WeightedCurveData` adds the common-divisor field $R$ in [NumberFieldCurveHeightStatementsPart2.lean:32-L39](../Edition/P/Arithmetic/N/NumberFieldCurveHeightStatementsPart2.lean#L32-L39) (`P.M40876 26–32`).

The value $a=28\delta^9$ is assembled before this theorem is applied. `IntegralQuotientEquationBound` produces a form of weight $2\delta m$ in [FunctionFieldModelReductionStatements.lean:137-L148](../Edition/P/ExplicitBounds/F/FunctionFieldModelReductionStatements.lean#L137-L148) (`P.M39105 131–142`), and the assembly calls it with $m=14\delta^8$ and $n=2\delta^5+1$, rewriting $2\delta\cdot14\delta^8=28\delta^9$, in [ExplicitHeightBoundAssembly.lean:171-L181](../Edition/P/ExplicitBounds/E/ExplicitHeightBoundAssembly.lean#L171-L181) (`P.M96308 163–172`).

1. **After evaluation at $(1,t)$, $G$ is the minimal polynomial of $s$ over $k(t)$.** Writing $\psi$ for evaluation at $(1,t)$ and `baseHom` for evaluation at $(1,\mathrm{gen}\,t)$ over $k(t)$, the proof shows `G.map baseHom = minpoly k(t) s` in [NormDenominatorToPolynomialData.lean:327-L333](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L327-L333) (`P.M09888 321–327`): both sides are monic, the minimal polynomial divides the mapped $G$ because $G(1,t,s)=0$, and both degrees equal $N$ using generation $k(t)\langle s\rangle=\top$.
2. **Norms in the adjoin-root algebra are norms of evaluations.** For every $H$, `baseHom (normInAdjoinRoot G H) = Algebra.norm k(t) (H.eval₂ ψ s)`, in [NormDenominatorToPolynomialData.lean:344-L346](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L344-L346) (`P.M09888 338–340`). The proof transports the norm along `baseHom` by a determinant/matrix lemma, replaces the mapped $G$ by the minimal polynomial from step 1, and transports along the adjoin-root equivalence sending the root class to $s$.
3. **Differentiate $G(1,t,s)=0$.** Two private lemmas in [NormDenominatorToPolynomialData.lean:265-L296](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L265-L296) (`P.M09888 259–290`) prove the chain rule: first $\partial(P(1,t))=(\partial_V P)(1,t)$ using $\partial t=1$, then $$\partial\bigl(G(1,t,s)\bigr)=(\partial_V G)(1,t,s)+(\partial_Z G)(1,t,s)\,\partial s,$$ where $\partial_V$ is `coefficientPartialDerivative 1` (coefficient-wise in $V$) and $\partial_Z$ is the polynomial `derivative`.
4. **Specialize and identify $D_1$.** Substituting $G(1,t,s)=0$ gives $(\partial_V G)(1,t,s)+(\partial_Z G)(1,t,s)\partial s=0$, hence $-G_V=G_Z\,\partial s$ at the point. With $\alpha=0$, $\beta=-1$ and $\lambda=lU^{a-1}$, and using $\psi(X_0)=1$ so that $\lambda$ evaluates to $l$, `linear_combination hd` proves that $-G_V+lU^{a-1}G_Z$ evaluated at $(1,t,s)$ equals $G_Z(1,t,s)\cdot(l+\partial s)$, in [NormDenominatorToPolynomialData.lean:347-L360](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L347-L360) (`P.M09888 341–354`). Call the two adjoin-root norms $D_0=\operatorname{Norm}(G_Z)$ and $D_1=\operatorname{Norm}(-G_V+lU^{a-1}G_Z)$. Applying step 2 to both norms gives $D_1(1,t)=D_0(1,t)\,\nu$ in $k(t)$, where $\nu=\operatorname{Norm}_{\Omega/k(t)}(l+\partial s)$ (see step 6 for its polynomial form).
5. **$D_0(1,t)\ne0$.** The derivative evaluation $G_Z(1,t,s)$ is nonzero by separability of the minimal polynomial (`aeval_derivative_ne_zero` after rewriting $G.\mathrm{map}$ as the minimal polynomial), and `Algebra.norm_ne_zero_iff` turns this into nonvanishing of the norm image. Lean calls this nonvanishing proof `hΔ` and the identity from step 4 `hΦ`. See [NormDenominatorToPolynomialData.lean:358-L367](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L358-L367) (`P.M09888 352–361`). Nonvanishing is essential: it is what later cancels the common factor.
6. **Dehomogenize.** Let $\rho:K[U,V]\to k[X]$ send $U$ to $1$ and $V$ to $X$ and act on coefficients by $i$. The proof shows that the coercion of `baseHom P` to $\Omega$ equals `aeval t (ρ P)`, in [NormDenominatorToPolynomialData.lean:368-L375](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L368-L375) (`P.M09888 362–369`).Thus a relation $\mathrm{baseHom}(A)=\mathrm{baseHom}(B)\,\nu$ becomes $\nu\cdot(\rho B)(t)=(\rho A)(t)$ in $\Omega$. This is the equation that $hR$ needs once we know $\rho B\ne0$.
7. **The other fields of `WeightedCurveData` are proved here.** Homogeneity of $\lambda=lU^{a-1}$ of degree $a-1$ is `isHomogeneous_C.mul (isHomogeneous_X_pow … (a-1))`, and geometric irreducibility is proved by transporting irreducibility of the minimal polynomial over the algebraic closure, in [NormDenominatorToPolynomialData.lean:376-L411](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L376-L411) (`P.M09888 370–405`). The fields $1\le a$, $2\le N$ and the weighted form are the inputs passed through unchanged.
8. **Factor a common divisor.** Let $H$ (Lean `h`) divide both $D_0$ and $D_1$, say $D_0=HB$ and $D_1=HA$, with $B,A$ called `k,m` in Lean. Nonvanishing of the `baseHom` image of $D_0$ gives nonvanishing of the images of $H$ and $B$. Cancelling the image of $H$ in $D_1(1,t)=D_0(1,t)\nu$ gives $\mathrm{baseHom}(A)=\mathrm{baseHom}(B)\,\nu$, in [NormDenominatorToPolynomialData.lean:412-L439](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L412-L439) (`P.M09888 406–433`). The same range proves $\rho B\ne0$ (otherwise its `baseHom` image would vanish) and applies $hR$ to $\rho A,\rho B$ to get the **strict** inequality $2N<\deg(\rho B)$.
9. **Bound $\deg(\rho B)$ by $\deg B$.** Dehomogenization at $(1,X)$ does not raise total degree: each monomial $U^{i}V^{j}$ becomes $X^{j}$ of degree $j\le i+j$, so $\deg(\rho B)\le\deg B$ (`dehomogenize_nat_degree_le`), in [NormDenominatorToPolynomialData.lean:298-L308](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L298-L308) (`P.M09888 292–302`). Hence $2N<\deg B$ as well.
10. **Bound $\deg D_0$.** The determinant estimate `derivative_norm_total_degree_le` gives $\deg D_0\le N\cdot(a(N-1))$ from the weighted homogeneity, in [NormDenominatorToPolynomialData.lean:211-L230](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L211-L230) (`P.M09888 205–224`); its proof bounds the root-multiplication matrix entries using homogeneity and then applies a determinant degree bound, in [NormDenominatorToPolynomialData.lean:187-L209](../Edition/P/ExplicitBounds/N/NormDenominatorToPolynomialData.lean#L187-L209) (`P.M09888 181–203`). Since $D_0=HB$ with $H,B\ne0$ in the domain $K[U,V]$, total degree adds: $\deg H+\deg B\le aN(N-1)$, rewritten with $G.\mathrm{natDegree}=N$ and $N(a(N-1))=aN(N-1)$ by `ring`.
11. **Combine.** From $2N<\deg B$ and $\deg H+\deg B\le aN(N-1)$ the tactic `omega` concludes $$\deg H+2N<aN(N-1),$$ with a strict inequality because the denominator bound is strict. This is precisely field $R$ of `WeightedCurveData`, and it completes the proof of the implication: the differentiation identity and the cancellation are proved in `P.M09888`, while the shifted-denominator property $hR$ and the weighted equation $G(1,t,s)=0$ with $a=28\delta^9$ are inputs supplied by the earlier sections.

## Where the height estimate enters

The transformed equation comes with a bound on the sum $\Sigma$ of the coefficient heights of $F$ and the auxiliary data, defined in `P.M40876 44–46` and `P.M97649 7–11`. With $Y_\ast=15aNd$, the arithmetic input gives

$$
h(t_0)\le Y_\ast^{16\cdot10^7d}(1+\Sigma+\log|\operatorname{disc}K|)
+Y_\ast^{31\cdot10^{14}d}
$$

when $F(1,t_0,s_0)=0$ (`P.M92723 8–9` and `P.M10611 167–192`). Its proof is another place to study the vanishing argument used in [Effective Roth](EffectiveRoth.md), now over a number field.

* Assuming the height is too large, `P.M10611 113–128` invokes the construction specified in `P.M87940 27–61`. There are five integral coordinates and two relations. In the notation of `P.M58935 16–21` these are a transformed equation $\widetilde F(z_0,z_2,z_1)=0$ and $m_0=z_3z_0+z_4z_2$.
* The selection rule `P.M56484 104–119` supplies a prime avoiding an excluded integer and $d$ maps from the ring of integers into Witt vectors. Their product on each element equals its norm. The rule forces vanishing for every polynomial in a prescribed space at the combined coordinate point.
* `P.M10611 129–143` invokes local nonvanishing witnesses for each map. `P.M88021 244–263` multiplies the polynomials in their separate coordinate blocks. `P.M88021 289–293` checks membership and nonvanishing of the product. This contradicts the selection rule. The production of the local witnesses is a separate input to this argument.

### The Witt-vector contradiction inside the weighted height bound

The contradiction is proved in `bound_of_number_field_prime_selection` in
[EffectiveCurveHeightBoundAssembly.lean:119-L154](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L119-L154) (`P.M10611 113–143`). It proves,
**assuming** a prime-selection hypothesis `hO`, that $\mathrm{ht}(t)\le A\cdot\mathrm{dataHeight}+J_0$ for $A=\mathrm{curveHeightMultiplier}(a,N,d)(Q+1)$. The caller
`weighted_parameter_height_bound` then supplies `hO` and converts $A,J_0$ into the explicit powers of $15aNd$ in
[EffectiveCurveHeightBoundAssembly.lean:178-L204](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L178-L204) (`P.M10611 167–192`), matching the
statement form in [ExplicitCurveHeightStatementsPart4.lean:14-L15](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatementsPart4.lean#L14-L15) (`P.M92723 8–9`).

1. **Assume the height is too large.** After `by_contra`, the proof derives the strict inequality $A\cdot\mathrm{dataHeight}<\mathrm{ht}(t)$ and $\mathrm{ht}(t)\ge
   J_0$ by `linarith`, in [EffectiveCurveHeightBoundAssembly.lean:119-L135](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L119-L135)
   (`P.M10611 113–128`). Both inequalities are needed: the first triggers the auxiliary construction, the second supplies its height threshold.
2. **Five integral coordinates.** The construction is invoked as the theorem `large_height_auxiliary_construction`; its *statement type*
   `LargeHeightAuxiliaryConstruction` is defined in
   [CurveTransferParametersAndStatements.lean:32-L67](../Edition/P/ExplicitBounds/C/CurveTransferParametersAndStatements.lean#L32-L67) (`P.M87940 27–61`), and the
   theorem itself is proved in [PackagedCurveBoundProof.lean:14-L62](../Edition/P/ExplicitBounds/P/PackagedCurveBoundProof.lean#L14-L62) (`P.M72736 8–52`) from an
   integral-model alternative and two reduction-exception lemmas. It returns $J$, an integral model $G'$ over $\mathcal O_F$, $m_0\in\mathcal O_F$, five coordinates
   $z_0,\dots,z_4\in\mathcal O_F$, a scale $\tau\ge0$, and an excluded nonzero integer $M$ with $\log|M|\le kJ$, in
   [CurveTransferParametersAndStatements.lean:38-L50](../Edition/P/ExplicitBounds/C/CurveTransferParametersAndStatements.lean#L38-L50) (`P.M87940 33–45`). The
   coordinate height bounds are $\log\max(1,\mathrm{house}(z_l))\le\tau w_l J$ with $\tau w_l\le1/5$, where $(w_l)=![1,a,1,1,1]$.
3. **The two relations.** The relations are `curveRelations G' m0`, defined in
   [ExplicitCurveReductionStatements.lean:22-L27](../Edition/P/ExplicitBounds/E/ExplicitCurveReductionStatements.lean#L22-L27) (`P.M58935 16–21`): the first
   component renames the variables of $G'$ by $U\mapsto X_0$, $V\mapsto X_2$, $Z\mapsto X_1$, and the second is $C(m_0)-X_3X_0-X_4X_2$. Evaluating at $z$ therefore
   gives exactly $\widetilde F(z_0,z_2,z_1)=0$ and $m_0=z_3z_0+z_4z_2$, as recorded in the construction output. The cutoffs in that output are
   $\mathrm{curveSelectionDegreeBound}=2(d+1)\cdot\mathrm{relationWeightCutoff}$ with $\mathrm{relationWeightCutoff} =\mathrm{witnessWeightBound}+100a^2N^4+5$, in
   [ExplicitCurveReductionStatements.lean:47-L55](../Edition/P/ExplicitBounds/E/ExplicitCurveReductionStatements.lean#L47-L55) (`P.M58935 41–49`).

The selection rule is the definition `NumberFieldPrimeSelectionBound` in
[ArithmeticConstraintAndVanishingData.lean:116-L131](../Edition/P/Arithmetic/A/ArithmeticConstraintAndVanishingData.lean#L116-L131) (`P.M56484 104–119`), and the
prescribed polynomial space is the inductively defined `null` in
[ArithmeticConstraintAndVanishingData.lean:91-L96](../Edition/P/Arithmetic/A/ArithmeticConstraintAndVanishingData.lean#L91-L96) (`P.M56484 82–86`). It is applied
with $\iota=\mathrm{Fin}\,5$, $\kappa=\mathrm{Fin}\,2$, $n=2$, $s=1$, the two relations above, $u\equiv0$, $g\equiv\mathrm{witnessWeightBound}+1$, $\tau_l=\tau w_l$,
and the single-step $\gamma$. Write $L=\log\max(1,|\mathrm{Norm}(z_0)|)$, the value of `integerLogHeight (Algebra.norm ℤ (z 0))`. The proof uses $L\le J/5$ and the construction inequality
$\gamma+1/k\le g\cdot(L/J)$ to verify the hypothesis at $j=0$. See
[EffectiveCurveHeightBoundAssembly.lean:136-L144](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L136-L144) (`P.M10611 129–135`). The output is
a prime $p\nmid M$ with $k<p$, maps $\sigma_i:\mathcal O_F\to W(p)$ ($i\in\mathrm{Fin}\,d$) satisfying $\prod_i\sigma_i(x)=(\mathrm{Norm}(x):W(p))$, and the
universal vanishing statement for the `null` space at the combined point $(z_l)_{l,i}\mapsto\sigma_i(z_l)$, in
[ArithmeticConstraintAndVanishingData.lean:125-L131](../Edition/P/Arithmetic/A/ArithmeticConstraintAndVanishingData.lean#L125-L131) (`P.M56484 113–119`). In the
application the norm-product formula is the component discarded by `-` in the `obtain`; only $p\nmid M$, $k<p$, and universal vanishing are used.

4. **Pass from $k<p$ to the cutoff.** From $k=\mathrm{curveSelectionDegreeBound}<p$ the proof derives $\mathrm{relationWeightCutoff}(a,N)<p$ by `lt_of_le_of_lt
   (size_le_selection_size …)`, in [EffectiveCurveHeightBoundAssembly.lean:145-L154](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L145-L154)
   (`P.M10611 136–143`). This weaker bound is the exact hypothesis of the single-Witt-witness statement.
5. **Local witnesses, one per $\sigma_i$.** For each $i$, the last component of the construction output (`hp`) is applied to $p$ and $\sigma_i$; it supplies the
   Witt-ring admissibility and reduced curve data over the residue field, the two nonvanishing statements for $\mathrm{Norm}(F_Z)$ at $[0,1]$ and at
   $[\bar\sigma_i(z_0),\bar\sigma_i(z_2)]$ (with $\bar{\ }=\mathrm{constantCoeff}:W(p)\to k_p$), the nonvanishing of $\bar\sigma_i(z_0)$ and $\bar\sigma_i(m_0)$, and
   vanishing of both lifted relations at $(\sigma_i(z_l))_l$, in
   [CurveTransferParametersAndStatements.lean:50-L67](../Edition/P/ExplicitBounds/C/CurveTransferParametersAndStatements.lean#L50-L67) (`P.M87940 45–61`). These are
   precisely the hypotheses of `SingleWittWitnessStatement` in
   [ExplicitCurveReductionStatements.lean:62-L84](../Edition/P/ExplicitBounds/E/ExplicitCurveReductionStatements.lean#L62-L84) (`P.M58935 56–77`), whose conclusion
   is a polynomial $P_i$ in the three prescribed membership classes with $\mathrm{ev}(\sigma_i\circ z,P_i)\ne0$. That statement is a *definition* here; it is proved
   as the imported theorem `single_witt_witness` in
   [ExplicitWeightedCurveHeightBound.lean:69-L70](../Edition/P/ExplicitBounds/E/ExplicitWeightedCurveHeightBound.lean#L69-L70) (`P.M81657 60–61`), by applying
   `witt_witness_of_homogenization` to its single explicit input `tower_auxiliary_nonvanishing`. The proof in `P.M10611` invokes it; it does not reprove it.

6. **Multiply the local witnesses.** The product statement `ProductWittWitnessStatement` in
   [ExplicitCurveReductionStatements.lean:86-L106](../Edition/P/ExplicitBounds/E/ExplicitCurveReductionStatements.lean#L86-L106) (`P.M58935 79–98`) **assumes** such
   a $P_i$ for every $i$ and concludes that a product polynomial lies in the combined `null` space with nonzero evaluation. Its proof `combine_witt_witnesses` in
   [ProductsOfWittWitnessesAcrossEmbeddings.lean:253-L264](../Edition/P/ExplicitBounds/P/ProductsOfWittWitnessesAcrossEmbeddings.lean#L253-L264) (`P.M88021 244–255`)
   chooses the $P_i$ and forms $\prod_i \mathrm{embed}_i(P_i)$, where $\mathrm{embed}_i$ renames variable $l$ to $(l,i)$, in
   [ProductsOfWittWitnessesAcrossEmbeddings.lean:16-L20](../Edition/P/ExplicitBounds/P/ProductsOfWittWitnessesAcrossEmbeddings.lean#L16-L20) (`P.M88021 10–14`).
   Membership in `null` at $s=1$ is checked in three components: the unweighted bound ($d$ copies of the cutoff degree sum to at most $k$, using
   $2d\cdot\mathrm{cutoff}\le k$) and the weighted bound with weights $\tau w_l$ ([ProductsOfWittWitnessesAcrossEmbeddings.lean:265-L275](../Edition/P/ExplicitBounds/P/ProductsOfWittWitnessesAcrossEmbeddings.lean#L265-L275), `P.M88021 256–265`), and the $(\mathrm{span}\{(\prod_i\mathrm{wittFrobeniusSubstitution}\;\dots\;(X_{(0,i)}))^{n+1}\}\sqcup
   \mathrm{relationSpace})\cdot\mathrm{weight}$ component, where $n=\mathrm{witnessWeightBound}$ and $n+1\le\mathrm{cutoff}$ gives
   $(n+1)+\mathrm{cutoff}\le2\cdot\mathrm{cutoff}$, assembled in
   [ProductsOfWittWitnessesAcrossEmbeddings.lean:286-L303](../Edition/P/ExplicitBounds/P/ProductsOfWittWitnessesAcrossEmbeddings.lean#L286-L303) (`P.M88021 275–291`). Nonvanishing is `map_prod` plus evaluation of each renamed block, in
   [ProductsOfWittWitnessesAcrossEmbeddings.lean:304-L305](../Edition/P/ExplicitBounds/P/ProductsOfWittWitnessesAcrossEmbeddings.lean#L304-L305) (`P.M88021 292–293`).
7. **Contradiction.** Selection says every polynomial in the combined `null` space evaluates to $0$ at $(\sigma_i(z_l))_{l,i}$; the product in step 6 lies in that
   space and evaluates nonzero. The final line is exactly this clash, in
   [EffectiveCurveHeightBoundAssembly.lean:145-L154](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L145-L154) (`P.M10611 136–143`).

To summarize the layering: inside `P.M10611` the proved ingredients are the elementary derivations of the strict inequality $A\cdot\mathrm{dataHeight}<\mathrm{ht}(t)$ and the non-strict $J_0\le\mathrm{ht}(t)$, the assembly of the $j<1$
selection hypothesis from the construction bounds, and the final clash. The genuinely imported inputs at this layer are the construction theorem (`P.M72736`), the
single-witness theorem (`P.M81657`), the product theorem (`P.M88021`, proved there from the assumed local witnesses), and the selection bound
`NumberFieldPrimeSelectionBound`, which is a hypothesis `hO` of `bound_of_number_field_prime_selection` but is supplied by its caller via
`number_field_prime_selection_bound` in [EffectiveCurveHeightBoundAssembly.lean:88-L92](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L88-L92)
(`P.M10611 82–86`); that theorem's proof in turn invokes the coordinate-vanishing criterion in
[EffectiveCurveHeightBoundAssembly.lean:68-L80](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L68-L80) (`P.M10611 62–74`). No local witness or
selection prime is constructed inside `P.M10611` itself beyond invoking those theorems.

Finally, specialization at $\Delta(t_0)=0$ requires a separate estimate because of the denominator in $s$. `P.M70076 247–255` and `P.M96308 182–187` retain a direct small-height alternative. Otherwise each original coordinate has height at most $(\delta+2)^6(1+\eta+h(t_0))$. The full change-of-model estimate in `P.M39105 144–152` gives $\Sigma\le(\delta d+2)^{200}(1+\eta)$. Since $N\le\delta$, one has $Y_\ast\le X_\ast^{10}$. `P.M00823 37–51` and `P.M00823 63–69` absorb these factors into the two final exponents.

### Specialization at the discriminant locus and final exponent assembly

The branch is created in `exists_bounded_quotient_relation`, before any division is specialized. For $t_0,y_0$ with $g(t_0,y_0)=0$, the proof splits on $\Delta(t_0)=0$, written `evalBivariate (RingHom.id K) t₀ y₀ (.C M.Δ) = 0`. The nonvanishing hypothesis of `eval_homogenized_charpoly_eq_zero` is exactly this second alternative, so the quotient $A(t_0,y_0)/\Delta(t_0)^n$ is only formed there (`P.M70076 247–255`).

* If $\Delta(t_0)=0$, the first alternative is `ht_root_le_coeff_log_house_add_one M.ne_zero hCoeffZero16.2`, after `simpa [evalBivariate, eval_map] using hz`. It bounds $h(t_0)$ directly from a coefficient bound for $\Delta$. No value $s_0$ and no equation for a quotient are produced, and $\Delta(t_0)$ is never inverted.
* If $\Delta(t_0)\ne0$, the second alternative supplies $s_0=A(t_0,y_0)/\Delta(t_0)^n$ with `homogenizedQuotientCharpoly M A m n` vanishing at $(1,t_0,s_0)$, by `eval_homogenized_charpoly_eq_zero M A (RingHom.id K) t₀ y₀ h0 hz hdvd`. Here `hdvd` is `delta_pow_dvd_charpoly_coeff`, so the polynomial divisibility needed for that evaluation is already available.

`weighted_model_of_auxiliary_results` receives this dichotomy as `hSpecializationAlternatives`, from `hCF` at $m=14\delta^8$ and $n=2\delta^5+1$. It first splits `hInitialPointAlternatives P hP j` into a direct small-height case `h1`, absorbed by `sixth_power_height_le_two_hundredth_power`, and data $(t_0,y_0,hg_0,h_2)$. Only in the second case does it call `hSpecializationAlternatives t₀ y₀ hg₀` (`P.M96308 182–187`).

* On the $\Delta(t_0)=0$ outcome `h3`, the return is `Or.inl (h2.trans (height_with_parameter_le ... (ht_nonneg t₀) h3))`. Thus $h_2$, the bound $(\delta+2)^6(1+\eta+h(t_0))$ for the chosen original coordinate, is composed with `height_with_parameter_le`, which absorbs $h(t_0)$ using `h3` and returns a bound with no $t_0$ term.
* On the outcome $\langle s_0,hs_0\rangle$, the return is `Or.inr ⟨s₀, t₀, hs₀, h2⟩`. Nothing is composed here: $s_0$ specializes the transformed equation, $hs_0$ is its vanishing at $(1,t_0,s_0)$, and $h_2$ is retained in the form $(\delta+2)^6(1+\eta+h(t_0))$.

`plane_curve_coordinate_height_bound` then obtains the data $N,G',\alpha,\beta,\lambda$ and the pointwise alternatives from `bounded_plane_models`, and sets `hT` to `weighted_parameter_height_bound (28 * δ ^ 9) N d K hd G' α β lam hD` (`P.M00823 20–29`). In the notation above, `hT s t hst`, for $F(1,t,s)=0$, is the bound $h(t)\le Y_\ast^{16\cdot10^7d}(1+\Sigma+\log|\operatorname{disc}K|)+Y_\ast^{31\cdot10^{14}d}$, and `hS` is $\Sigma\le(\delta d+2)^{200}(1+\eta)$.

$$
(\delta d+2)^{200}\le X_\ast^{200},\qquad (\delta+2)^6\le X_\ast^{200},\qquad X_\ast=15\delta d.
$$

The first two bounds are `hc` and `hc'`, by `pow_le_pow_left₀` and, for `hc'`, `pow_le_pow_right₀`. The comparison of bases uses $1\le d$, $2\le\delta$ and $2\le X_\ast$.

$$
Y_\ast=15(28\delta^9)Nd\le15(28\delta^9)\delta d=420\delta^{10}d\le15^{10}\delta^{10}d^{10}=X_\ast^{10}.
$$

This is `hsize`: $N\le\delta$ gives the first step by `gcongr`, and $d\le d^{10}$ is `Nat.le_self_pow` (`P.M00823 37–51`).

$$
10(16\cdot10^7d)+2\cdot200+2\le2\cdot10^9d,\qquad 10(31\cdot10^{14}d)+200\le4\cdot10^{16}d.
$$

These are `he` and `hf`, proved by `omega`. By `pow_le_pow_left₀` and `pow_mul`, `hsize` gives $Y_\ast^e\le X_\ast^{10e}$ and $Y_\ast^f\le X_\ast^{10f}$ for $e=16\cdot10^7d$ and $f=31\cdot10^{14}d$; these are `hY` and `hB`. The terms $2\cdot200+2$ and $200$ in `he` and `hf` are the slack left above $10e$ and $10f$ for the $X_\ast^{200}$ comparisons `hc` and `hc'`, and `hL` is `log_abs_discr_nonneg5`.

The last split is on `hPointHeightAlternatives P hP j`, the pointwise form of the alternatives above (`P.M00823 63–69`). In the direct case, `h` is moved by `mul_le_mul` with `hc`, raised by `pow_le_pow_right₀` using `omega`, and then placed in the first summand by `le_add_of_nonneg_right`.

In the regular case $\langle s,t,hst,h\rangle$, the call to `transfer` receives `hY`, `hB`, `he` and `hf`, the bound `hS` composed with `hc`, the value `(hT s t hst).trans_eq (by ring)`, and `h` composed with `hc'`. It returns $h(P_j)\le X_\ast^{2\cdot10^9d}(1+\eta+\log|\operatorname{disc}K|)+X_\ast^{4\cdot10^{16}d}$ at each index $j$, and applying this at $j=0,1$ yields the stated bound with $X_\ast=15\delta d$.

For the genus calculation, use the [source inventory](../CONTRIBUTING.md#trace-the-mathematics) with [MIT archive part 10](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).

```sh
python3 scripts/inventory.py --copies project-11 P.M62953
python3 scripts/inventory.py --read . project-11 P.M62953 | cat -n | sed -n '119,161p'
```
