# Fueter–Pólya explicit injectivity over the rationals

Let $T_0(z)=z$ and $T_{h+1}(z)=2^{T_h(z)}$.
For **every odd natural number** $n\ge T_6(421)$, the function

$$
F_n\colon\mathbb Q^2\longrightarrow\mathbb Q,\qquad F_n(x,y)=x^n+3y^n
$$

is injective. Thus $421$ is the input to six exponentiations. The cutoff is even, so the first eligible odd integer is $T_6(421)+1$.
The same cutoff works for all rational inputs, regardless of denominators.

The [entry point](../EntryPoints/project-03/FueterPolyaExplicit.lean#L12-L24) identifies the predicate by reflexivity, specializes the equality at $421$ and transports the theorem.
See [`Statements.FueterPolyaExplicit` 11–17](../Edition/Statements/FueterPolyaExplicit.lean#L11-L17) (`InjectiveFrom` and `Statement`) and [`Statements.FueterPolyaExplicitProved` 4–12](../Edition/Statements/FueterPolyaExplicitProved.lean#L8-L16) (`w223513.w685450`, `w223513.w118672` and `w223513.w765667`).
Unqualified source references here use `project-03` of the Alpöge–Anonymous–Claude archive.
Module-qualified line ranges written in prose (such as `P.M72944 10–76`) are inclusive archive lines; reading-edition links (under `Edition/`, excluding the `EntryPoints/` and `CONTRIBUTING.md` links) point to the corresponding lines in the reading edition, shifted by opening headers (where present; `Statements.FueterPolyaExplicit` has none) and wrapped lines (five in `P.M72944`, one in `P.M45540` and two in `P.M50041`).
This walkthrough follows the source without independently checking the upstream arithmetic estimates in Lean.

Oddness matters since even powers identify $(1,0)$ and $(-1,0)$.
Oddness alone is insufficient. At $n=1$ both $(3,0)$ and $(0,1)$ map to $3$.
The theorem gives a sufficient bound and leaves smaller odd exponents undecided by this statement.

## The arithmetic input

[`PrimitiveSumRadicalBound`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L97-L99) (`w487288`, `P.M89084 92–94`) and [`RadicalToPowerInjectivity`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L101) (`w349447`, `P.M89084 96`) isolate the following implication, using the strict-threshold predicate [`OddPowerInjectionAbove`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L18) (`w061301`, `P.M89084 13`). Suppose a natural number $A$ works for both $r=3$ and $r=4$.
For every integer tuple $x=(x_i)_{i=1}^r$ with sum zero, gcd one and **no nonempty proper vanishing subsum**, require

$$
|x_i|\le \exp(A)\operatorname{rad}\left(\left|\prod_j x_j\right|\right)^4
\quad\text{for every }i.
$$

Here the radical is the product of distinct prime divisors.
Singleton subsums ensure that all $x_i$ are nonzero.
The conclusion is injectivity of $F_n$ for odd $n>24+2A$.
The proof of this implication in [`P.M15143`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean) is shared with `project-05`. Its two copies have identical SHA-256 hashes.

## From a collision to a primitive tuple

Suppose $F_n(u,v)=F_n(u',v')$.
[`rat_injective_of_radical_bound`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L345-L365) (`w462419`, `P.M15143 340–360`), via [`exists_int_mul_of_den_dvd`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L338-L343) (`w242572`, `P.M15143 333–338`), multiplies through by the $n$th power of the product $D$ of the four positive denominators.
It suffices to prove

$$
a^n+3b^n=c^n+3e^n\quad\Longrightarrow\quad (a,b)=(c,e)
$$

for integers. If the four coordinates are zero this holds immediately.
Otherwise [`int_power_pair_unique`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L307-L336) (`w372016`, `P.M15143 302–331`) calls `Finset.extract_gcd` to pull out a normalized gcd $G$ with unit-gcd quotient tuple $w$, verifies $G\ne0$ (since not all four coordinates vanish), cancels $G^n$, and turns $\gcd w=1$ into the condition that no prime divides all four coordinates.
Now no prime divides all coordinates. The proof will take a **second gcd**, this time of the weighted powers, before applying the arithmetic input.

### Why there are three or four summands

Odd powers are strictly increasing on integers. If $a=c$ or $b=e$, equality follows in the other coordinate.
Also $x^n=3y^n$ with $n\ge2$ forces $y=0$. Otherwise $y\ne0$ yields $|y|^n\ne0$, and applying `padicValNat 3` to $|x|^n=3|y|^n$ gives
$n\,v_3(|x|)=1+n\,v_3(|y|)$, impossible modulo $n$ since $1<n$ ([`eq_zero_of_pow_eq_three_mul_pow`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L21-L33), `w180286`, `P.M15143 16–28`).

<!-- passage-translation:start -->
Here is where the nonzero assumption enters the Lean proof. In project-03,
[`eq_zero_of_pow_eq_three_mul_pow`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L21-L33) (`w180286`)
takes absolute values (`P.M15143 19–20`), proves $|y|^n\ne0$ (21) and supplies
the primality of 3 (22). Applying `congrArg (padicValNat 3)` (23) gives an
equality of valuations. The rewrite `padicValNat.mul` needs both $3\ne0$
and $|y|^n\ne0$ (24–25). A second `congrArg` reduces modulo $n$ (26).
Both multiples of $n$ vanish and $1\bmod n=1$, so `omega` closes the
contradiction (27–28). The [applications to vanishing pairs](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L234-L242)
(`P.M15143 229–237`) use only $n\ge2$ for this step.

Oddness matters again at the [last four rewrites](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L301-L302)
(`P.M15143 296–297`). Each uses
[`odd_pow_eq_self_of_abs_le_one`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L13-L19)
(`w697995`, `P.M15143 8–14`). The proof converts $|x|\le1$ to
$-1\le x\le1$ (9), gets $n\ne0$ from oddness (10) and runs `interval_cases x`
(11). The three branches are $(-1)^n=-1$, $0^n=0$ and $1^n=1$ (12–14).
That is why the final equation in the four normalized coordinates becomes linear.
<!-- passage-translation:end -->

Assume a genuine collision remains ($a\ne c$ and $b\ne e$). In the zero sum $(a^n,3b^n,-c^n,-3e^n)$, a vanishing pair involving the first term would give one of the following.

* $a^n+3b^n=0$. Since $n$ is odd, $a^n=3(-b)^n$ and $c^n=3(-e)^n$; the valuation lemma gives $b=0$ and $e=0$, hence $a=0=c$ (as $n\ne0$).
* $a^n=c^n$, already excluded by injectivity of the odd power.
* $a^n=3e^n$. The valuation lemma gives $e=0$, the remaining equation $c^n=3b^n$ gives $b=0$, and then $a=0=c$.

Each possibility contradicts $a\ne c$ ([`primitive_power_pair_unique`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L216-L244), `w450191`, `P.M15143 211–239`; the full proof runs through `P.M15143 300`, [reading lines 216–305](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L216-L305)).
Every other vanishing pair would leave its complementary pair vanishing too.
Thus if all four coordinates are nonzero, no proper nonempty subsum vanishes.
If one coordinate is zero, the remaining three must be nonzero, and their sum zero rules out any zero pair.
See [`three_term_proper_sum_ne_zero`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L35-L50) (`w915860`, `P.M15143 30–45`) and [`four_term_proper_sum_ne_zero`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L52-L70) (`w372530`, `P.M15143 47–65`) for the subsum lemmas, and [the five-way split](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L245-L299) (`P.M15143 240–294`) for the four single-zero cases — routed through [`three_term_power_sum_abs_le_one`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L210-L214) (`w132494`, `P.M15143 205–209`) on $(b,c,e)$ with weights $(3,-1,-3)$, $(a,c,e)$ with $(1,-1,-3)$, $(a,b,e)$ with $(1,3,-3)$ and $(a,b,c)$ with $(1,3,-1)$ — together with the all-nonzero four-term case on $(a,b,c,e)$ with weights $(1,3,-1,-3)$.

## Where the number 24 comes from

Write the surviving terms as $s_i z_i^n$ with $s_i\in\{1,-1,3,-3\}$ and $z_i\ne0$.
The coordinates have no common prime divisor, hence $\gcd_i z_i^n=1$.
Set $g=\gcd_i(s_i z_i^n)>0$. Since each $s_i$ divides $3$, we have $g\mid3$.
The tuple $x_i=s_i z_i^n/g$ now meets all the hypotheses of the arithmetic input ([`P.M15143` 67–128](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L72-L133)).

Take $M=\max_i |z_i|$, attained at $i_0$. Suppose $M\ge2$.
Every prime dividing $\prod_i x_i$ divides $3\prod_i z_i$.
Having at most four summands gives

$$
\operatorname{rad}\left(\left|\prod_i x_i\right|\right)\le 3M^4.
$$

The bound $g\le3$ gives $M^n\le3|x_{i_0}|$.
Combining the estimates and using $\exp(A)\le4^A$ yields

$$
M^n\le3\exp(A)(3M^4)^4\le243\cdot4^A M^{16}.
$$

On the other hand $n>24+2A$ implies $n-16\ge9+2A$, whence

$$
M^n\ge2^{9+2A}M^{16}=512\cdot4^A M^{16}.
$$

This is the contradiction in [`P.M15143` 129–203](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L134-L208). It explains the chosen margin $24$ without claiming it is optimal.
Thus every original primitive coordinate lies in $\{-1,0,1\}$.
[`odd_pow_eq_self_of_abs_le_one`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L13-L19) (`w697995`, `P.M15143 8–14`) fixes these three integers, turning the equation into $a+3b=c+3e$. Unpacking only $|a|\le1$ and $|c|\le1$, the [closing step](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L300-L305) (`P.M15143 295–300`) derives $a=c$ by `omega`, contradicting $a\ne c$.

### Following the primitive-tuple step and contradiction

The entire normalization and size bound sits in [`primitive_power_sum_abs_le_one`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L72-L208) (`w690467`, `P.M15143 67–203`).

**Hypotheses.** For natural numbers $A,n,r$ and tuples $z,s\colon\operatorname{Fin} r\to\mathbb Z$, the [statement](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L72-L76) (`P.M15143 67–71`) takes nine assumptions: `PrimitiveSumRadicalBound A`, the strict inequality $24+2A<n$, $r=3\lor r=4$, $s_i\mid 3$ and $s_i\ne0$ for all $i$ (over $\mathbb Z$ the divisors of $3$ are $\pm1,\pm3$, and $s_i\ne0$ is passed explicitly), $z_i\ne0$ for all $i$, $\sum_i s_i z_i^n=0$, $\sum_{i\in I} s_i z_i^n\ne0$ for every nonempty proper $I\subseteq\operatorname{Fin} r$, and no prime $p\in\mathbb N$ dividing $z_i$ for every $i$.
It does **not** assume $n$ is odd; inside `P.M15143`, parity is used only in `w450191` and `w697995` (and threaded down by `w372016` and `w462419`).
From $r\in\{3,4\}$, [lines 77–78](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L77-L78) (`P.M15143 72–73`) record $r\le4$ and an inhabitant $0\in\operatorname{Fin} r$.

**First and second gcds.** Put $G=\gcd_i(z_i^n)$ ([lines 79–94](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L79-L94), `P.M15143 74–89`).
In $\mathbb Z$, `Finset.gcd` equals its own normalization, so $G\ge0$.
If $G\ne1$, then $G.\mathrm{natAbs}\ne1$, so `Nat.exists_prime_and_dvd` supplies a prime $p\mid G.\mathrm{natAbs}$ (which also handles $G=0$).
Hence $(p:\mathbb Z)\mid z_i^n$ and by primality $(p:\mathbb Z)\mid z_i$ for every $i$, contradicting primitivity; thus $G=1$.
Next set $g=\gcd_i(s_i z_i^n)$ ([lines 95–112](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L95-L112), `P.M15143 90–107`).
Since $s_i\mid 3$, each $s_i z_i^n$ divides $3z_i^n$, so

$$
g\mid\gcd_i(3z_i^n)=\operatorname{normalize}(3)\cdot G=3.
$$

Again normalization gives $g\ge0$, while $g\mid s_0 z_0^n\ne0$ (using $s_0\ne0$, $z_0\ne0$ and $0\in\operatorname{Fin} r$) forces $g\ne0$, so $0<g\le3$.
Defining $x_i=(s_i z_i^n)/g$ via exact integer division gives $s_i z_i^n=g x_i$ ([lines 113–133](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L113-L133), `P.M15143 108–128`).
Factoring out and cancelling $g\ne0$ transfers $\sum_i x_i=0$ and nonvanishing of every nonempty proper subsum to $x$, and yields $\gcd x=1$ from $g=\gcd_i(g x_i)=\operatorname{normalize}(g)\cdot\gcd x=g\cdot\gcd x$.

**Bounding the radical and closing the contradiction.** `Finite.exists_max` chooses $i_0$ maximizing $|z_i|$; assuming for contradiction $1<|z_{i_0}|$ gives the integer bound $2\le|z_{i_0}|$, so $M=|(z_{i_0}:\mathbb R)|\ge2$ and $|z_j|\le M$ for all $j$, after which `PrimitiveSumRadicalBound A` is applied at $(r,x,i_0)$ ([lines 134–145](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L134-L145), `P.M15143 129–140`).
Note $3\prod_j z_j\ne0$ since every $z_j\ne0$ ([lines 146–147](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L146-L147), `P.M15143 141–142`).
For any prime $p$ in `primeFactors` of $\bigl|\prod_j x_j\bigr|$, divisibility $x_j\mid g x_j=s_j z_j^n$ gives $\prod_j x_j\mid\prod_j(s_j z_j^n)$, so $(p:\mathbb Z)$ divides some $s_j z_j^n$; hence $(p:\mathbb Z)\mid s_j\mid 3$ or $(p:\mathbb Z)\mid z_j^n$ (so $(p:\mathbb Z)\mid z_j$), giving $p\mid\bigl|3\prod_j z_j\bigr|$ ([lines 148–161](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L148-L161), `P.M15143 143–156`).
No separate proof that $\prod_j x_j\ne0$ is used here because `0.primeFactors` is empty and nonvanishing is needed only on the right.
Thus the product of the prime factors of $\bigl|\prod_j x_j\bigr|$ divides the positive natural number $\bigl|3\prod_j z_j\bigr|$, yielding

$$
\operatorname{rad}\!\left(\left|\prod_j x_j\right|\right)\le\left|3\prod_j z_j\right|=3\prod_j|z_j|\le 3M^r\le 3M^4,
$$

using $M\ge1$ and $r\le4$ at the last step ([lines 162–175](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L162-L175), `P.M15143 157–170`).
On the left-hand side, $g>0$ turns $|s_{i_0} z_{i_0}^n|=|g x_{i_0}|$ into $|s_{i_0}|M^n=g|x_{i_0}|$; combining $1\le|s_{i_0}|$ (from $s_{i_0}\ne0$), $M^n\ge0$ and $g\le3$ gives $M^n\le3|x_{i_0}|$ ([lines 176–188](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L176-L188), `P.M15143 171–183`).
Writing $\exp(A)=e^A\le 4^A$ via `Real.exp_one_lt_d9` ([lines 189–191](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L189-L191), `P.M15143 184–186`) produces $M^n\le 243\,(4^A M^{16})$ ([lines 192–199](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L192-L199), `P.M15143 187–194`).
Conversely, $24+2A<n$ in $\mathbb N$ gives $16\le n$ and $9+2A\le n-16$; with $M\ge2$, $512\cdot 4^A=2^{9+2A}\le M^{n-16}$, and multiplying by $M^{16}$ via `pow_sub_mul_pow` gives $512\,(4^A M^{16})\le M^n$ ([lines 200–206](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L200-L206), `P.M15143 195–201`).
Positivity of $4^A M^{16}$ then finishes the contradiction by `linarith` ([lines 207–208](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L207-L208), `P.M15143 202–203`).

## Supplying the bound

The rest of the proof has to provide a single $A$ for the tuple estimate. The symbol $j$ below is the number of summands minus one, distinct from the exponent $n$.

1. [`P.M15024` 15–20](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L20-L25) supplies an estimate for a system of $j+1$ linear forms, the coordinate forms together with their sum ([`P.M41196` 53–70](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L59-L76)).
   [`P.M72944` 10–76](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L15-L86) uses this to prove a height bound of the type in [`P.M41196` 91–97](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L97-L103).
   If the first estimate uses a proximity bound $S(j,d,t)$, the new function is
   $U(j,d,t)=S(j,d,(t+1)(\binom j2+1))+2j^2$ ([`P.M96122` 42–43](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L47-L48)).
2. [`P.M22364` 13–45](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L18-L50) specializes the number field to $\mathbb Q$ and exponentiates the logarithmic inequality for a primitive integer tuple.
   At $t=0$ the power of the radical is $\binom j2+1$, equal to two for three summands and four for four summands.
   Since the radical is at least one, [`P.M12871` 13–29](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L18-L34) uses power four in both cases and any common upper bound on $U(j,1,0)$ for $j\le3$.
3. [`P.M15024` 322–331](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L327-L336) bounds $U(j,d,0)$ for $20\le y$ and $j,d\le y$ by $2^{2^{T_4(y+400)}}=T_6(y+400)$.
   The extra two exponentiations are built into the bound predicate ([`P.M26213` 26](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L31)).
   Set $y=20$. We may take **$A=T_6(420)$**.
4. [`P.M12871` 31–50](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L36-L55) proves $24+2T_6(420)<T_6(421)$.
   Specifically $T_4(420)\ge2$ and $T_4(421)\ge T_4(420)+1$ by [`P.M26213` 9–24](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L14-L29).
   For $v\ge u+1$ and $u\ge2$, one has $24+2\cdot2^{2^u}<2^{2^v}$.
   This strict comparison is why the public statement can use an inclusive lower bound.

In fact [`P.M12871` 44–52](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L49-L57) proves the predicate for every starting value $z\ge421$ before specializing to $421$.

### Tracing the bound reduction

In the Lean files below, the parameter $j$ (summands minus one, with $j\ge2$) is written `n`; we keep $j$ here to separate it from the exponent $n$ of $F_n$, and write $h$ for the absolute logarithmic projective height `absoluteLogProjectiveHeight`.

**From proximity to a zero-sum radical bound (`P.M72944`).**
[`uniform_zero_sum_radical_bound_of_proximity`](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L15-L86) (`w972596`, `P.M72944 10–76`; wrapped in the reading edition at archive lines 10, 11, 38, 43 and 49) turns a function of bounds $S\colon\mathbb N\to\mathbb N\to\mathbb N\to\mathbb N$ into [`kappa40_2`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L47-L48) (`w645805`, `P.M96122 42–43`),
$U(j,d,t)=S\bigl(j,d,(t+1)(\binom j2+1)\bigr)+2j^2$.
It takes five hypotheses in order; here they are theorem hypotheses, and `P.M12871` later instantiates all five with proved lemmas. For a number field $K$ and $x=(x_0,\dots,x_j)\in K^{j+1}$, write $x'=(x_1,\dots,x_j)$, let $L$ be [`sumAndCoordinateForms`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L62-L63) (`w865166`, `P.M41196 56–57`, with row $0$ identically $1$ and row $i+1$ the $i$th standard basis vector), write $\operatorname{hh}(L)=1+\operatorname{listHeight2}(L)+\log|\operatorname{discr} K|$ ([`hhNonneg2`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L18), `w767044`, `P.M41196 12`), $\Delta_K=1+\log|\operatorname{discr} K|$, and $\Phi_T$ for [`frameProximitySum`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L20-L23) (`w032363`, `P.M41196 14–17`).

1. [`UniformZeroSumProximityBound`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L76) (`w634511`, `P.M41196 70`): for all $j,d,t\in\mathbb N$ with $j\ge2$, [`ZeroSumProximityBound`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L65-L73) (`w668280`, `P.M41196 59–67`) holds with constant $S(j,d,t)$. Whenever $[K:\mathbb Q]=d$, $\sum_i x_i=0$, $x$ satisfies [`NoVanishingSubsum`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L59-L60) (`w820413`, `P.M41196 53–54`), the **strict** threshold $S(j,d,t)\operatorname{hh}(L)<h(x')$ holds, and $(T,f_\infty,f_{\mathrm{fin}})$ satisfies [`PlacewiseLinearIndependent`](../Edition/P/Roth/S/SubspaceStatementsZilberPinkCopy.lean#L42-L44) (`v249888`, `P.M47247 36–38`, requiring the chosen $j$-tuples of forms from $L$ to be linearly independent over $K$ at every infinite place $w$ and at every finite place $v\in T$, with no condition on the total function $f_{\mathrm{fin}}$ at finite places outside $T$), we have
   $\Phi_T(x')\le\bigl(j+\tfrac1{t+1}\bigr)h(x')+\binom j2\frac{\log N(T)}{[K:\mathbb Q]}$, where $N(T)$ is the product of ideal norms over the finite set $T$ of finite places.
2. [`zeroSumFrameProximityBound`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L29-L34) (`w108576`, `P.M96122 24–29`): for every $K$, $j\ge2$, and zero-sum $x\in K^{j+1}$ without vanishing nonempty proper subsums, there exists a placewise linearly independent choice $(T,f_\infty,f_{\mathrm{fin}})$ with $R_T:=\frac{\log N(T)}{[K:\mathbb Q]}=\operatorname{logRadical2}(x)$ ([`logRadical2`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L55-L57), `w655385`, `P.M41196 49–51`, summing $\log N(v)$ over finite places $v$ where not all $v(x_i)$ agree and dividing by $[K:\mathbb Q]$) and $(j+1)h(x)-j\log j\le\Phi_T(x')$.
3. [`zeroSumTailHeightBounds`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L36-L39) (`w112082`, `P.M96122 31–34`): for $j\ge1$ and the same $K,x$, both $h(x')\le h(x)$ and $h(x)\le h(x')+\log j$.
4. [`sumCoordinateFormsDiscriminantIdentity`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L41-L42) (`w602839`, `P.M96122 36–37`): $\operatorname{hh}(L)=\Delta_K$ for every $K$ and $j$.
5. [`listHeightAndLogBounds`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L25-L27) (`w672945`, `P.M96122 20–22`): instantiated at [line 22](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L22) (`P.M72944 15`) with an empty list of forms ($R=0$) only to read off $0\le\log|\operatorname{discr} K|$ and $0\le\log N(T)$.

The conclusion is [`UniformZeroSumRadicalBound`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L103) $U$ (`w518217`, `P.M41196 97`), giving [`ZeroSumRadicalBound`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L97-L100) (`w716406`, `P.M41196 91–94`) for all $j,d,t\in\mathbb N$ with $j\ge2$ — that is, for every number field $K$ with $[K:\mathbb Q]=d$ and every $x\in K^{j+1}$ with $\sum_i x_i=0$ and `NoVanishingSubsum x`,
$h(x)\le\bigl(\binom j2+\tfrac1{t+1}\bigr)\operatorname{logRadical2}(x)+U(j,d,t)\,\Delta_K$.
Put $t'=(t+1)\bigl(\binom j2+1\bigr)$ ([line 32](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L32), `P.M72944 25`).
From $[K:\mathbb Q]>0$, $0\le\log|\operatorname{discr} K|$, $0\le\log N(T)$ and $j\ge2$, [lines 23–44](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L23-L44) (`P.M72944 16–37`) rewrite the goal using $U(j,d,t)=S(j,d,t')+2j^2$ and $\operatorname{logRadical2}(x)=R_T\ge0$, and record $\Delta_K\ge1$, $j^2\le j^2\Delta_K$ and $0\le\log j\le j$ (from $\log j\le j-1$), hence $j\log j\le j^2$.
The proof splits on $S(j,d,t')\operatorname{hh}(L)<h(x')$ ([lines 45–46](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L45-L46), `P.M72944 38`):

* *Large height* ([lines 47–79](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L47-L79), `P.M72944 39–69`): apply hypothesis 1 at $t'$, use $h(x')\le h(x)$ with $j+\tfrac1{t'+1}\ge0$, and chain with hypothesis 2 to get $(j+1)h(x)-j\log j\le\bigl(j+\tfrac1{t'+1}\bigr)h(x)+\binom j2 R_T$ ([lines 49–53](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L49-L53), `P.M72944 41–44`). Multiplying by $t'+1\ge0$, cancelling $(t'+1)\cdot\tfrac1{t'+1}=1$ and collecting $h(x)$ gives

  $$
  t'\,h(x)\le(t'+1)\binom j2 R_T+(t'+1)\,j\log j
  $$

  ([lines 57–63](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L57-L63), `P.M72944 48–53`). Because $t'\cdot\tfrac1{t+1}=\binom j2+1$, we have $(t'+1)\binom j2\le t'\bigl(\binom j2+\tfrac1{t+1}\bigr)$ ([lines 64–67](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L64-L67), `P.M72944 54–57`); and because $t'\ge1$, $(t'+1)\,j\log j\le t'(2j\log j)$ ([lines 54–56](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L54-L56) and [69](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L69), `P.M72944 45–47, 59`). Dividing by $t'>0$ leaves $h(x)\le\bigl(\binom j2+\tfrac1{t+1}\bigr)R_T+2j\log j$ ([lines 73–75](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L73-L75), `P.M72944 63–65`), and $2j\log j\le 2j^2\le 2j^2\Delta_K\le\bigl(S(j,d,t')+2j^2\bigr)\Delta_K$ finishes the branch ([lines 76–79](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L76-L79), `P.M72944 66–69`).
* *Small height* ([lines 80–86](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L80-L86), `P.M72944 70–76`): rewrite $\operatorname{hh}(L)=\Delta_K$ via hypothesis 4 in $h(x')\le S(j,d,t')\operatorname{hh}(L)$, combine with $h(x)\le h(x')+\log j$, and use $\log j\le j\le j^2\le 2j^2\Delta_K$ together with $\bigl(\binom j2+\tfrac1{t+1}\bigr)R_T\ge0$. In the large-height branch, the factor $2$ in $2j^2$ comes from $(t'+1)\,j\log j\le 2t'\,j\log j$, whereas the small-height branch uses only $\log j\le j^2$.

**Specializing to $\mathbb Q$ and unifying the exponent (`P.M22364` and `P.M12871`).**
Writing $\|a\|_\infty=\sup_i|a_i|$ (`intSupNorm a`), [`radical_estimate_of_explicit_constant`](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L18-L50) (`w658676`, `P.M22364 13–45`) takes $j,t\in\mathbb N$ with $j\ge2$ and three hypotheses: `UniformZeroSumRadicalBound A`, [`PrimitiveIntegerHeightRadicalBounds`](../Edition/P/Roth/U/UnitEquationAndIntegerRadicalReductions.lean#L31-L35) (`w430728`, `P.M43861 26–30`, asserting for primitive all-nonzero $a\colon\operatorname{Fin}(j+1)\to\mathbb Z$ that $h(a)=\log\|a\|_\infty$, $\operatorname{logRadical2}(a)\le\log\operatorname{rad}\bigl(\prod_k|a_k|\bigr)$, $1\le\operatorname{rad}\bigl(\prod_k|a_k|\bigr)$ and $|a_i|\le\|a\|_\infty$), and [`PrimitivePairAndDiscriminantFacts`](../Edition/P/Roth/U/UnitEquationAndIntegerRadicalReductions.lean#L37-L39) (`w418874`, `P.M43861 32–34`, of which only the second conjunct $\log|\operatorname{discr}\mathbb Q|=0$ is used).
Its conclusion is [`ArithmeticResults.NTermAbcBound`](../Edition/P/Consequences/N/NTermAbcApplications.lean#L20-L22) (`w729694`, `P.M05909 14–16`) at parameters $\bigl(j+1,\binom j2+\tfrac1{t+1},\exp(A(j,1,t))\bigr)$.
Given a primitive zero-sum tuple $a\in\mathbb Z^{j+1}$ satisfying [`ArithmeticResults.NoVanishingSubsum`](../Edition/P/Consequences/N/NTermAbcApplications.lean#L17-L18) (`w820413`, `P.M05909 11–12`), the proof rules out $a_k=0$ by applying the subsum condition to $\{k\}$, which is proper since $1\ne j+1$ for $j\ge2$ ([lines 22–26](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L22-L26), `P.M22364 17–21`).
It casts the sum and subsum hypothesis to $\mathbb Q$, instantiates `UniformZeroSumRadicalBound A` at $(j,1,t)$ over $\mathbb Q$ with $[\mathbb Q:\mathbb Q]=1$, and rewrites $h(a)=\log\|a\|_\infty$ and $\log|\operatorname{discr}\mathbb Q|=0$ ([lines 28–35](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L28-L35), `P.M22364 23–30`).
Multiplicativity of `Int.natAbs` and `rfl` identify `abcRadical` of $\bigl|\prod_k a_k\bigr|$ with `primeRadical` of $\prod_k|a_k|$ ([lines 36–39](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L36-L39), `P.M22364 31–34`).
Positivity of the radical (from $\ge1$) and of $\|a\|_\infty$ (from $1\le|a_i|\le\|a\|_\infty$), plus nonnegativity of $\binom j2+\tfrac1{t+1}$, then allow exponentiation:
$|a_i|\le\|a\|_\infty=\exp(\log\|a\|_\infty)\le\exp(A(j,1,t))\,\operatorname{rad}\!\left(\bigl|\prod_k a_k\bigr|\right)^{\binom j2+1/(t+1)}$ ([lines 40–50](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L40-L50), `P.M22364 35–45`).

Next, [`radical_bound_of_constant_le`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L18-L34) (`w634733`, `P.M12871 13–29`) assumes `UniformZeroSumRadicalBound A` and a natural number $B$ satisfying $A(j,1,0)\le B$ for every $j\le3$ (it evaluates this only at $j\in\{2,3\}$).
The bound function $A$ from the preceding estimate is now specialized to $U$. For $r\in\{3,4\}$, the proof puts $j=r-1\in\{2,3\}$ and invokes `w658676` at $t=0$ with the proved lemmas [`primitive_integer_height_radical_bounds`](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L75-L115) (`w397538`, `P.M32891 70–110`) and [`primitive_pair_input`](../Edition/P/Roth/P/PrimitiveTwoTermRelation.lean#L16-L24) (`w358349`, `P.M23531 11–19`).
It rewrites the real exponent $\binom j2+\tfrac1{0+1}$ to the natural number $\binom j2+1$, checks $\operatorname{rad}\ge1$ since every prime is positive ([lines 29–31](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L29-L31), `P.M12871 24–26`), deduces $\binom j2+1\le\binom32+1=4$ from $j\le3$ via `Nat.choose_le_choose` ([line 32](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L32), `P.M12871 27`), and applies monotonicity of $\exp$ and $k\mapsto R^k$ for fixed $R\ge1$ to obtain `PrimitiveSumRadicalBound B`.

**Tower arithmetic and the shift to $400$ (`P.M26213` and `P.M15024`).**
The tower $T_h(y)$ is defined recursively as [`expTower`](../Edition/P/AdditionalResults/E/ExplicitAbcTowerBounds.lean#L13-L15) (`w719260`, `P.M26075 8–10`).
In `P.M26213`, [`tower_add_le_tower_add_input`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L14-L22) (`w808776`, `P.M26213 9–17`) proves $T_h(y)+c\le T_h(y+c)$ by induction on $h$ (`le_rfl` at $h=0$; at $h+1$, $c<2^c$ and $0<2^{T_h(y)}$ give $2^{T_h(y)}+c\le 2^{T_h(y)}\cdot 2^c=2^{T_h(y)+c}$, closed by monotonicity of $2^{(\cdot)}$ and the induction hypothesis).
From it follow [`tower_mono10`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L24-L26) (`w834081`, `P.M26213 19–21`, $y\le y'\implies T_h(y)\le T_h(y')$) and [`le_tower`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L28-L29) (`w742445`, `P.M26213 23–24`, $y\le T_h(y)$, via `tower_add_le_tower_add_input h 0 y`).
The predicate [`ImportedBelow`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L31) (`w098372`, `P.M26213 26`) means

$$
\operatorname{ImportedBelow}\ h\ y\ c\ a \;\iff\; a \le 2^{2^{T_h(y+c)}}.
$$

Its combinators [`ImportedBelow.mul`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L48-L50) (`w098372.mul`, `P.M26213 43–45`) and [`ImportedBelow.add`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L51-L55) (`w098372.add`, `P.M26213 46–50`) take shifts $c,c'$ to $\max(c,c')+2$, while [`ImportedBelow.mono`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L35-L36) (`w098372.mono`, `P.M26213 30–31`) widens $c$.
The helpers [`ImportedBelow.absorb_shift`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L61) (`w098372.w340776`, `P.M26213 56`) and [`ImportedBelow.restore_shift`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L62-L63) (`w098372.w505967`, `P.M26213 57–58`) pass from `(h, y, c, a)` to `(h, y + c, 0, a)` and from `(h, y + c, c', a)` to `(h, y, c + c', a)`, respectively.

Given $20\le y$, $j\le y$ and $d\le y$, [`default_kappa40_zero_below`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L327-L336) (`w645837`, `P.M15024 322–331`) bounds $U(j,d,0)$ as `ImportedBelow 4 y 400`, where $S$ is the default proximity constant `importedKappa39 ...`.
It places $0$ and $1$ in `ImportedBelow 0 y 0` via [`tower_bound_of_le_two_pow_twenty`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L40-L41) (`w049637`, `P.M26213 35–36`) and $\binom j2$ in `ImportedBelow 0 y 0` via [`below_of_le_two_pow`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L53) (`w790401`, `P.M15024 48`) using $\binom j2\le 2^j\le 2^y$.
Combining $(0+1)\bigl(\binom j2+1\bigr)$ with two `add`s and one `mul` gives shift $\max(2,2)+2=4$, widened by `mono` to `ImportedBelow 0 y 10` ([lines 331–333](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L331-L333), `P.M15024 326–328`).
Absorbing `10` into `y`, applying [`default_kappa39_below`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L299-L325) (`w407082`, `P.M15024 294–320`) at base $y+10$ (which returns `ImportedBelow 4 (y + 10) 380`), and restoring the shift gives `ImportedBelow 4 y (10 + 380)` ([line 334](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L334), `P.M15024 329`).
Finally, $2\cdot j\cdot j$ lies in `ImportedBelow 4 y 4` (using `2 ≤ 2^20` and [`below_of_le_base`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L55-L56), `w719995`, `P.M15024 50–51`, for $j\le y$), and adding it to the $S$-term $S\bigl(j,d,(0+1)(\binom j2+1)\bigr)$ yields shift $\max(10+380,4)+2=392$, widened to $400$ by `mono` ([lines 335–336](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L335-L336), `P.M15024 330–331`; the intermediate shift checks $4\le10$ and $392\le400$ are discharged inline by `decide` rather than named in the source).

**Strict clearance and final assembly (`P.M12871`).**
For $u,v\in\mathbb N$ with $2\le u$ and $u+1\le v$, [`double_exp_dominates_threshold`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L36-L42) (`w389733`, `P.M12871 31–37`) establishes four inequalities:
$2^2\le 2^u$, $2^{u+1}\le 2^v$, $2^4\le 2^{2^u}$, and $2^{2^u+2}\le 2^{2^v}$ (using $2^u+2\le 2^u+2^u=2^{u+1}\le 2^v$ since $2^u\ge4$).
Rewriting $2^{2^u+2}=4\cdot 2^{2^u}$ via `pow_add`, `omega` yields $24+2\cdot 2^{2^u}<2^{2^v}$ because $2^{2^u}\ge16$ implies $24<2\cdot 2^{2^u}$.
To bridge `Function.iterate` in [`OddPowerInjectionFromTower`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L15-L16) (`w920831`, `P.M12871 10–11`) with `expTower`, [`iterate_two_pow_eq_tower`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L44-L47) (`w168711`, `P.M12871 39–42`) proves $(x\mapsto 2^x)^{[h]}(z)=T_h(z)$ by induction on $h$.

[`tower_rat_injective_of_le`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L49-L55) (`w711713`, `P.M12871 44–50`) takes any $z\ge421$, writes $z=y+400+1$ with $y=z-401\ge20$, and sets $A=2^{2^{T_4(y+400)}}$ in `rat_injective_of_radical_bound` (`w462419`).
It supplies `PrimitiveSumRadicalBound A` via `radical_bound_of_constant_le` (`w634733`), feeding `uniform_zero_sum_radical_bound_of_proximity` (`w972596`) the five proved theorems [`default_kappa39_valid`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L20-L25) (`w582772`, `P.M15024 15–20`), [`zero_sum_frame_proximity_bound`](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L75-L270) (`w797762`, `P.M23597 69–264`), [`zero_sum_tail_height_bounds`](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L67-L152) (`w021305`, `P.M45540 62–146`), [`sum_coordinate_forms_discriminant_identity`](../Edition/P/Roth/C/CoordinateSumFormHeightFormula.lean#L46-L52) (`w650896`, `P.M02406 40–46`) and [`list_height_and_log_bounds`](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L110-L121) (`w645750`, `P.M50041 103–114`), and discharging $U(j,1,0)\le A$ for every $j\le3$ from `default_kappa40_zero_below` using $20\le y$, $j\le3\le y$ and $1\le y$.
Given an odd $n$ with $(x\mapsto 2^x)^{[6]}(y+400+1)\le n$, it rewrites the left-hand side to $2^{2^{T_4(y+400+1)}}$ using `iterate_two_pow_eq_tower` and two unfoldings of `expTower`, then applies `double_exp_dominates_threshold` at $u=T_4(y+400)$ and $v=T_4(y+400+1)$ — with $2\le y+400\le u$ by `le_tower` and $u+1\le v$ by `tower_add_le_tower_add_input` at $c=1$ — to conclude the strict inequality $24+2A<n$.
Finally, [`injectiveFromProof`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L57) (`w884596`, `P.M12871 52`) specializes $z=421$ (so $y=20$ and $A=T_6(420)$) with `le_rfl`.

## The proved inputs in detail

The five hypotheses of `uniform_zero_sum_radical_bound_of_proximity` (`w972596`) are not axioms in the final assembly.
In `P.M12871` they are supplied, in order, by `default_kappa39_valid` (`w582772`), `zero_sum_frame_proximity_bound` (`w797762`), `zero_sum_tail_height_bounds` (`w021305`), `sum_coordinate_forms_discriminant_identity` (`w650896`) and `list_height_and_log_bounds` (`w645750`).
Below we unpack the four geometric inputs, then the two rational inputs to `P.M22364`, and finally the numerical bound for the first input.

### Local form selection (`P.M23597`)

The statement proved is [`zeroSumFrameProximityBound`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L29-L34) (`w108576`, `P.M96122 24–29`): for $j\ge2$ in the guide notation (Lean `n`), every zero-sum $x\in K^{n+1}$ with `NoVanishingSubsum x` admits $(T,f_\infty,f_{\mathrm{fin}})$ placewise linearly independent for $L=$ `sumAndCoordinateForms`, with $\log N(T)/[K:\mathbb Q]=\operatorname{logRadical2}(x)$ and

$$
(n+1)h(x)-n\log n\le \Phi_T(x'),\qquad x'=(x_1,\dots,x_n).
$$

Three private lemmas prepare the choice of forms.
[`log_sum_le_sum_log_div`](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L18-L34) (`w828694`, `P.M23597 12–28`) is the logarithmic ratio estimate.
For $f\colon\operatorname{Fin}(n+1)\to\mathbb R$ strictly positive, $f_k\le ca$ with $c>0$, it asserts

$$
(n+1)\log f_k-\sum_r\log f_r-n\log c
\le\sum_{i:\operatorname{Fin} n}\log\frac{a}{f(k.\mathrm{succAbove}\,i)}.
$$

It first gets $0<a$ from $0<f_k\le ca$, rewrites $\log f_k\le\log c+\log a$ by `Real.log_mul` and monotonicity, splits $\sum_r\log f_r$ at $k$ (`Fin.sum_univ_succAbove`), and writes the right-hand sum as $n\log a-\sum_i\log f(k.\mathrm{succAbove}\,i)$ via `Real.log_div`; `nlinarith` with $0\le n$ closes it ([lines 22–34](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L22-L34), `P.M23597 16–28`).

[`linearIndependent_sumAndCoordinateForms`](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L36-L64) (`w925884`, `P.M23597 30–58`) says that omitting any one row $k$ leaves $n$ linearly independent forms $i\mapsto L_{k.\mathrm{succAbove}\,i}$.
A relation with coefficients $g$ is extended by $0$ at $k$ (`Fin.insertNth`) to $G$.
At coordinate $j$ only the sum row and the $j.\mathrm{succ}$ row contribute, hence $G_0+G_{j.\mathrm{succ}}=0$ for every $j$.
If $k=0$ then $G_0=0$ by construction; if $k=s+1$ the case $j=s$ gives $G_0=0$ since $G_k=0$.
Then every $G_{j.\mathrm{succ}}=0$, and pulling back along `succAbove` gives $g=0$.
This is why `PlacewiseLinearIndependent` below needs no extra check at each place.

[`sumAndCoordinateForms_dotProduct`](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L66-L73) (`w071443`, `P.M23597 60–67`) evaluates a row against the tail:
$L_r\cdot x'=-x_0$ if $r=0$, and $L_r\cdot x'=x_r$ if $r=s+1$.
The case $r=0$ is $\sum_jx_{j.\mathrm{succ}}=-x_0$, i.e. the zero-sum relation rewritten by `Fin.sum_univ_succ` and closed by `linear_combination`; the other case is `simp` with the definition of `sumAndCoordinateForms`.

The main proof is [`zero_sum_frame_proximity_bound`](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L75-L270) (`w797762`, `P.M23597 69–264`).
Every $x_r\ne0$: the singleton $\{r\}$ is nonempty and proper (its cardinality is $1\ne n+1$), so `NoVanishingSubsum` gives $x_r\ne0$ ([lines 78–85](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L78-L85), `P.M23597 72–79`).

For each place choose a coordinate where the local norm of $x$ is attained, `infChoice w` and `finChoice v`, using `exists_eq_ciSup_of_finite`; a `choose` makes them functions ([lines 106–109](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L106-L109), `P.M23597 100–103`).
The omitted index at $w$ (resp. $v$) will be this maximizer, and $f_\infty(w)=(\mathrm{infChoice}\,w).\mathrm{succAbove}$, $f_{\mathrm{fin}}(v)=(\mathrm{finChoice}\,v).\mathrm{succAbove}$.

Two norm comparisons feed `log_sum_le_sum_log_div`.
At an infinite place, $\|x\|_w\le n\|x'\|_w$: the $0$th term is $w(x_0)=w(-\sum_jx_{j.\mathrm{succ}})\le\sum_jw(x_{j.\mathrm{succ}})\le n\|x'\|_w$ by the triangle inequality, and a tail term is $\le\|x'\|_w\le n\|x'\|_w$ since $1\le n$ ([lines 114–128](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L114-L128), `P.M23597 108–122`).
At a finite place the factor is $1$, not $n$: $v(x_0)\le\|x'\|_v$ by ultrametricity (`FinitePlace.add_le` and `max_le`, packaged as a `Finset.sum_induction`), and tail terms are $\le\|x'\|_v$ ([lines 129–143](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L129-L143), `P.M23597 123–137`).
This $c=n$ versus $c=1$ is exactly why only the infinite places contribute the $-n\log n$ term.

Let $U$ be the finite union of the multiplicative supports of the $v(x_r)$ (`FinitePlace.hasFiniteMulSupport`, using $x_r\ne0$); outside $U$ every $v(x_r)=1$ ([lines 144–152](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L144-L152), `P.M23597 138–146`).
Let $P(v)$ say that the values $v(x_i)$ are not all equal, and put $T=U.\mathrm{filter}\,P$.
If $\neg P(v)$ then $\|x\|_v=v(x_r)$ for every $r$, since the supremum is over a constant finite family ([lines 154–159](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L154-L159), `P.M23597 148–153`).
Every $P(v)$ lies in $U$: outside $U$ all values are $1$.

The witnesses and proofs are therefore $\langle T,f_\infty,f_{\mathrm{fin}},\text{independence},\log N(T)/[K:\mathbb Q]=\operatorname{logRadical2}(x),\text{proximity}\rangle$ ([lines 165–168](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L165-L168), `P.M23597 159–162`).
Independence at every place is the omitted-row lemma above, applied to the chosen maximizer.
For the radical identity, $\log N(T)=\sum_{v\in T}\log N(v)$ (`Real.log_prod`, norms nonzero) and the `finsum` defining `logRadical2` restricts to $U$ and then to $T$ (`finsum_eq_sum_of_support_subset`, `Finset.sum_filter`), since off $T$ the `if` term is $0$ ([lines 169–179](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L169-L179), `P.M23597 163–173`).

The proximity inequality is proved by logarithms.
The product formula for each coordinate,
$\sum_w w.\mathrm{mult}\log w(x_r)+\sum_{v\in U}\log v(x_r)=0$ (`prod_abs_eq_one`, restricted to $U$, then `Real.log_one`), is `hpf` ([lines 199–210](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L199-L210), `P.M23597 193–204`).
Also $\log(\text{relative height of }x)=\sum_w w.\mathrm{mult}\log\|x\|_w+\sum_{v\in U}\log\|x\|_v$, by `finprod_eq_prod_of_mulSupport_subset` and `Real.log_mul`/`Real.log_prod` ([lines 191–198](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L191-L198), `P.M23597 185–192`).

Write $e=\sum_{v\in U\setminus T}\log\|x\|_v$.
Off $T$ one has $\|x\|_v=v(x_r)$, so $\sum_{v\in U}\log v(x_r)=\sum_{v\in T}\log v(x_r)+e$ and $\sum_{v\in U}\log\|x\|_v=\sum_{v\in T}\log\|x\|_v+e$ ([lines 211–218](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L211-L218), `P.M23597 205–212`).
Hence `hpf` gives, per coordinate $r$, infinite logs $+\sum_T$ finite logs $=-e$; summing over the $n+1$ coordinates gives $-(n+1)e$ (`hSumCoordLogs`, [lines 255–262](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L255-L262), `P.M23597 249–256`).

Now apply the ratio lemma at the maximizer.
Infinite places give, with $c=n$ and $a=\|x'\|_w$,

$$
(n+1)\log\|x\|_w-\sum_r\log w(x_r)-n\log n
\le\sum_i\log\frac{\|x'\|_w}{w(L_{(\mathrm{infChoice}\,w).\mathrm{succAbove}\,i}\cdot x')},
$$

using $w(L_r\cdot x')=w(x_r)$ (the minus sign at $r=0$ dies under $w$) ([lines 219–227](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L219-L227), `P.M23597 213–221`).
Finite places give the same shape with $c=1$, so the $n\log c$ term is $0$ ([lines 228–236](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L228-L236), `P.M23597 222–230`).

Weighting the infinite inequalities by $w.\mathrm{mult}\ge0$, using $\sum_w w.\mathrm{mult}=[K:\mathbb Q]$ (`InfinitePlace.sum_mult_eq`), and summing the finite ones over $T$ gives `hInfiniteLogDiff` and `hFiniteLogDiffLe` ([lines 237–254](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L237-L254), `P.M23597 231–248`).
Unfolding `frameProximitySum` and `absoluteLogProjectiveHeight`, multiplying through by $d=[K:\mathbb Q]>0$, and substituting the height decomposition, `linarith` closes the goal from these two aggregates and `hSumCoordLogs` — the stray $e$ cancels ([lines 263–270](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L263-L270), `P.M23597 257–264`).

### Tail height comparison (`P.M45540`)

The statement is [`zeroSumTailHeightBounds`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L36-L39) (`w112082`, `P.M96122 31–34`): for $1\le n$ and zero-sum $x$ with no vanishing proper subsum,

$$
h(x')\le h(x)\qquad\text{and}\qquad h(x)\le h(x')+\log n.
$$

The tail is nonzero: the singleton $\{(\langle0,hn\rangle:\operatorname{Fin} n).\mathrm{succ}\}$ is nonempty and proper (a successor is never $0:\operatorname{Fin}(n+1)$), so `NoVanishingSubsum` forces that coordinate, hence the tail tuple, to be nonzero ([`tail_ne_zero_of_no_vanishing_subsum`](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L54-L65), `w505877`, `P.M45540 49–60`).
Consequently both relative heights are positive: a nonzero coordinate makes every local norm positive (`InfinitePlace.pos_iff`, `FinitePlace.pos_iff`, `le_ciSup`), a finite product of positives is positive, and an infinite `finprod` is either a finite product or $1$ ([lines 17–41](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L17-L41), `P.M45540 12–36`).

The subtle point is the finite places, where the two norms are **equal**.
For an ultrametric $v$ and $M\ge0$ bounding all $v(f_i)$ on a finset $s$, one has $v(\sum_{i\in s}f_i)\le M$, by finset induction with `FinitePlace.add_le` and `max_le` ([`finite_place_sum_le_of_forall_le2`](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L43-L52), `w266678`, `P.M45540 38–47`).
Since $x_0=-\sum_jx_{j.\mathrm{succ}}$, this bounds the $0$th finite term by the tail norm with factor $1$; the reverse inequality is restriction of the supremum.
Thus $\|x\|_v=\|x'\|_v$ for every finite $v$ (`hF`, [lines 98–110](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L98-L110), `P.M45540 93–105`), and the finite `finprod` factors in the two relative heights are identical.

At infinite places only inequalities are available, and they are exactly the two needed.
Restriction gives $\|x'\|_w\le\|x\|_w$ (`hI1`, [lines 78–81](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L78-L81), `P.M45540 73–76`).
Conversely $\|x\|_w\le n\|x'\|_w$ (`hI2`, [lines 82–97](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L82-L97), `P.M45540 77–92`): by the triangle inequality $w(x_0)=w(\sum_jx_{j.\mathrm{succ}})\le\sum_jw(x_{j.\mathrm{succ}})\le n\|x'\|_w$, and a tail term satisfies $w(x_{j.\mathrm{succ}})\le\|x'\|_w\le n\|x'\|_w$ using $1\le n$ and $\|x'\|_w\ge0$.

Exponentiating by the multiplicities gives, for the infinite products $P$ and $P'$,

$$
P'\le P\le n^{[K:\mathbb Q]}P'.
$$

The second inequality raises $\|x\|_w\le n\|x'\|_w$ to $w.\mathrm{mult}$, splits the product (`mul_pow`, `Finset.prod_mul_distrib`, `Finset.prod_pow_eq_pow_sum`), and uses $\sum_w w.\mathrm{mult}=[K:\mathbb Q]$ ([lines 111–123](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L111-L123), `P.M45540 106–118`).
Replacing the finite factor of $x$ by that of $x'$ via `hF` yields $\mathrm{relH}(x')\le\mathrm{relH}(x)\le n^{[K:\mathbb Q]}\mathrm{relH}(x')$ ([lines 124–140](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L124-L140), `P.M45540 119–134`).

Taking $\log$ (legitimate since $\mathrm{relH}(x')>0$) and dividing by $[K:\mathbb Q]>0$ gives the two claims: the first by monotonicity of $\log$ alone, the second from $\log\mathrm{relH}(x)\le[K:\mathbb Q]\log n+\log\mathrm{relH}(x')$ (`Real.log_mul`, `Real.log_pow`) ([lines 141–152](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L141-L152), `P.M45540 135–146`).
Note the loss is only $\log n$: the finite places contribute nothing, by the equality above.

### The coordinate-sum discriminant identity (`P.M02406`)

[`hhNonneg2`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L18) (`w767044`, `P.M41196 12`) is $\operatorname{hh}(L)=1+\operatorname{listHeight2}(L)+\log|\operatorname{discr}K|$, and the claim is [`sumCoordinateFormsDiscriminantIdentity`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L41-L42) (`w602839`, `P.M96122 36–37`): $\operatorname{hh}(L)=\Delta_K:=1+\log|\operatorname{discr}K|$ for $L$ the coordinate-sum forms.
It suffices to show $\operatorname{listHeight2}(L)=0$.

Every entry of every such form is $0$ or $1$: by definition the entry is $1$ if $r=0$ or $r=j.\mathrm{succ}$, else $0$, obtained by `unfold` and `split_ifs` ([`sum_coordinate_forms_eq_zero_or_one`](../Edition/P/Roth/C/CoordinateSumFormHeightFormula.lean#L18-L21), `w099725`, `P.M02406 12–15`).

For any $y$ with values in $\{0,1\}$, both local norms of $\mathrm{Fin.cons}\,1\,y$ equal $1$.
Indeed the norm is $\le1$ because each entry has norm $0$ or $1$ (`ciSup_le`), and $\ge1$ because the $0$th entry is $1$ (`le_ciSup` at $0$, `map_one`).
This is proved once at infinite places ([lines 23–30](../Edition/P/Roth/C/CoordinateSumFormHeightFormula.lean#L23-L30), `w617728`, `P.M02406 17–24`) and once at finite places ([lines 32–39](../Edition/P/Roth/C/CoordinateSumFormHeightFormula.lean#L32-L39), `w611941`, `P.M02406 26–33`).

Hence $\mathrm{formHeight2}(L_r)=h(\mathrm{cons}\,1\,(L_r))=0$: the relative height is a product of $1$'s, $\log1=0$ ([`form_height_sum_coordinate_forms`](../Edition/P/Roth/C/CoordinateSumFormHeightFormula.lean#L41-L44), `w595727`, `P.M02406 35–38`).
`listHeight2` is the supremum over $r$ of these, so it is $0$ by `simp`; unfolding `hhNonneg2` and rewriting `add_zero` gives $\operatorname{hh}(L)=1+\log|\operatorname{discr}K|$ ([`sum_coordinate_forms_discriminant_identity`](../Edition/P/Roth/C/CoordinateSumFormHeightFormula.lean#L46-L52), `w650896`, `P.M02406 40–46`).

### List height and log bounds (`P.M50041`)

The statement is [`listHeightAndLogBounds`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L25-L27) (`w672945`, `P.M96122 20–22`): for all $K,n,R,L,T$,

$$
0\le\operatorname{listHeight2}(L),\quad
0\le\log|\operatorname{discr}K|,\quad
0\le\log N(T),\quad
h(L_r)\le\operatorname{listHeight2}(L)\ \forall r.
$$

Only the definitions matter: $h(y)=\log\mathrm{relH}(y)/[K:\mathbb Q]$, $\mathrm{formHeight2}(y)=h(\mathrm{cons}\,1\,y)$, $\operatorname{listHeight2}(L)=\sup_r\mathrm{formHeight2}(L_r)$, and each local norm is a finite supremum of place values.

Prepending $1$ can only increase local norms.
At both kinds of places the tail coordinates are among the coordinates of $\mathrm{cons}\,1\,x$, so $\|x\|_w\le\|\mathrm{cons}\,1\,x\|_w$ and $\|x\|_v\le\|\mathrm{cons}\,1\,x\|_v$ ([lines 27–39](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L27-L39), `w923535`/`w638826`, `P.M50041 22–34`), via `sup_fin_succ_le_sup` (a supremum over successors is $\le$ the full supremum, [lines 17–19](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L17-L19), `w584300`, `P.M50041 12–14`).
In fact the prepended norms are $\ge1$: entry $0$ contributes norm $1$ (`le_ciSup` at $0$), so $\mathrm{relH}(\mathrm{cons}\,1\,x)\ge1$ as a product of factors $\ge1$ ([lines 86–89](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L86-L89), `w088032`); comparing finite `finprod`s uses the finite-multiplicative-support lemma for $\mathrm{cons}\,1\,x$ ([lines 53–72](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L53-L72), `w064246`, `P.M50041 48–67`).

It follows that $\mathrm{relH}(x)\le\mathrm{relH}(\mathrm{cons}\,1\,x)$ when the finite factor is handled by the same prepended-support lemma ([`relative_log_height_le_cons_one`](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L91-L97), `w552167`, `P.M50041 85–90`), and $\mathrm{relH}(x)\ge0$ always (products of nonnegative norms, [lines 82–84](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L82-L84), `w662281`, `P.M50041 77–79`).
Therefore $h(x)\le\mathrm{formHeight2}(x)$ (`affine_height_le_form_height`, [lines 102–108](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L102-L108), `w377196`, `P.M50041 95–101`): divide by $[K:\mathbb Q]>0$. If $\mathrm{relH}(x)=0$ the left logarithm is $\log0=0\le\log\mathrm{relH}(\mathrm{cons}\,1\,x)$, and otherwise $\log$ is monotone.
Also $\mathrm{formHeight2}\ge0$ since $\mathrm{relH}(\mathrm{cons}\,1\,x)\ge1$ (so its log is $\ge0$), giving $\operatorname{listHeight2}(L)\ge0$ as a supremum of nonnegative terms (`Real.iSup_nonneg`).

The two remaining components are pure integrality.
$|\operatorname{discr}K|\ge1$ as a nonzero integer (`Int.one_le_abs (discr_ne_zero K)`, cast to $\mathbb R$), so its log is $\ge0$.
Each ideal norm $N(v)\ge1$ as a positive natural (a maximal ideal is nonzero, so `Ideal.absNorm_eq_zero_iff` excludes norm $0$), so $N(T)$, a finite product of such, is $\ge1$ and its log is $\ge0$.
Assembling these with $h(L_r)\le\mathrm{formHeight2}(L_r)\le\sup_r\mathrm{formHeight2}(L_r)$ (`le_ciSup`) is `list_height_and_log_bounds` ([lines 110–121](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L110-L121), `w645750`, `P.M50041 103–114`).

### The rational inputs (`P.M32891` and `P.M23531`)

`radical_estimate_of_explicit_constant` (`w658676`, `P.M22364`) consumes two proved packages over $\mathbb Q$.
The first is [`PrimitiveIntegerHeightRadicalBounds`](../Edition/P/Roth/U/UnitEquationAndIntegerRadicalReductions.lean#L31-L35) (`w430728`, `P.M43861 26–30`): for primitive ($a$'s gcd $1$), all-nonzero $a\colon\operatorname{Fin}(j+1)\to\mathbb Z$,

$$
h(a)=\log\|a\|_\infty,\qquad
\operatorname{logRadical2}(a)\le\log\operatorname{rad}\Bigl(\prod_k|a_k|\Bigr),\qquad
1\le\operatorname{rad}\Bigl(\prod_k|a_k|\Bigr),\qquad
|a_i|\le\|a\|_\infty,
$$

with $\|a\|_\infty=\sup_i|(a_i:\mathbb R)|$ (`intSupNorm`).

It is proved by [`primitive_integer_height_radical_bounds`](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L75-L115) (`w397538`, `P.M32891 70–110`), `intro`-ing $n,a$ with $hg\colon\gcd a=1$ and $ha_0\colon\forall i,a_i\ne0$; then $m:=\prod_j(a_j).\mathrm{natAbs}\ne0$.
Everything is based on identifying finite places of $\mathbb Q$ with primes.

[`exists_prime_for_finite_place`](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L17-L24) (`w753691`, `P.M32891 12–19`) extracts, from the rational place equivalence, a prime $p$ with $v(k:\mathbb Q)=1\iff\neg(p:\mathbb Z)\mid k$ (via `padicNorm.int_eq_one_iff`).
If $\gcd a=1$ then at every finite $v$ some coordinate has $v(a_{i_0})=1$: otherwise $p$ divides every $a_i$, hence $p\mid\gcd a=1$, impossible for a prime.
Since $v(a_i:\mathbb Q)\le1$ for all $i$ (`rat_finite_place_intCast_le_one`, [`RationalHeightAndOrthogonalityExamples.lean` lines 38–41](../Edition/P/Roth/R/RationalHeightAndOrthogonalityExamples.lean#L38-L41), `w155657`, `P.M82843 32–35`), the finite norm is exactly $1$ ([`finite_norm_eq_one_of_gcd_one`](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L26-L41), `w470184`, `P.M32891 21–36`).

For the radical, [`exists_places_of_prime_support`](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L43-L69) (`w409494`, `P.M32891 38–64`) builds $T$ from the prime divisors $p\mid m$ transported to finite places by the inverse equivalence, and checks $N(T)=\operatorname{rad}(m)$ (a product over `m.primeFactors.attach`) and: $v\notin T$ and every prime divisor of $k$ divides $m$ imply $v(k:\mathbb Q)=1$ (otherwise the place's prime divides $k$, hence $m$, hence the place lies in $T$).

The height identity is now a computation.
At the unique infinite place $w$ (multiplicity $1$: the sum of multiplicities is $1$ and each is positive, `rat_infinite_place_mult`, [lines 22–27](../Edition/P/Roth/R/RationalHeightAndOrthogonalityExamples.lean#L22-L27), `w891259`, `P.M82843 16–21`; hence also $\#\{\text{infinite places}\}=1$, [lines 29–33](../Edition/P/Roth/R/RationalHeightAndOrthogonalityExamples.lean#L29-L33), `w056465`, `P.M82843 23–27`) one has $\|a\|_w=\|a\|_\infty$ (`rat_infinite_norm_intCast`, [lines 55–58](../Edition/P/Roth/R/RationalHeightAndOrthogonalityExamples.lean#L55-L58), `w554093`, `P.M82843 49–52`).
Unfolding $h$, replacing every finite norm by $1$ (`finprod_one`), the infinite product by $\|a\|_\infty$ (one factor, power $1$), and $[{\mathbb Q}:{\mathbb Q}]=1$ (`Module.finrank_self`) leaves $\log\|a\|_\infty$ ([lines 80–85](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L80-L85), `P.M32891 75–80`).

For the radical bound, outside $T$ every $v(a_j)=1$: a prime divisor of $(a_j).\mathrm{natAbs}$ divides $m=\prod_k(a_k).\mathrm{natAbs}$ (`Finset.dvd_prod_of_mem`).
Hence the support of the `logRadical2` summand ($v$ with not all $v(a_i)$ equal) is contained in $T$.
Over $\mathbb Q$ (`finrank=1`) the `finsum` is a sum over $T$; termwise it is $\le\log N(v)$ — equality if the values differ, else $0\le\log N(v)$ since $N(v)>1$ (`log_abs_norm_nonneg`, [lines 71–73](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L71-L73), `w548359`, `P.M32891 66–68`).
Summing gives $\log N(T)$ (`Real.log_prod`) $=\log\operatorname{rad}(m)$ ([lines 86–111](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L86-L111), `P.M32891 81–106`).
Finally $\operatorname{rad}(m)\ge1$ (a product of primes, each $\ge1$; indeed $>0$) and $|(a_i:\mathbb R)|\le\|a\|_\infty$ is `le_ciSup` for the defining supremum ([lines 112–115](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L112-L115), `P.M32891 107–110`).

The second package is [`PrimitivePairAndDiscriminantFacts`](../Edition/P/Roth/U/UnitEquationAndIntegerRadicalReductions.lean#L37-L39) (`w418874`, `P.M43861 32–34`): pairwise opposite primitive pairs have absolute value $1$, and $\log|\operatorname{discr}\mathbb Q|=0$.
`P.M22364` uses only the second conjunct (`key` rewritten by `h2.2`), but both are proved by [`primitive_pair_input`](../Edition/P/Roth/P/PrimitiveTwoTermRelation.lean#L16-L24) (`w358349`, `P.M23531 11–19`).
Given $a_0+a_1=0$, `omega` gives $a_1=-a_0$; all $\mathrm{natAbs}$ are equal (`Fin.forall_fin_two`, `Int.natAbs_neg`), so $a_i\mid a_j$ for all $j$ and $a_i\mid\gcd a=1$ (`Finset.dvd_gcd`); hence $|a_i|=1$ (`Int.isUnit_iff_abs_eq`).
The discriminant identity is `log_abs_discr_rat` ([lines 81–82](../Edition/P/Roth/R/RationalHeightAndOrthogonalityExamples.lean#L81-L82), `w863121`, `P.M82843 75–76`): rewrite by `NumberField.discr_rat` and `simp`.
Over $\mathbb Q$ the factor $\Delta_{\mathbb Q}=1+\log|\operatorname{discr}\mathbb Q|$ in the uniform bound is therefore just $1$, which is what makes the exponentiation in `P.M22364` produce $\exp(A(j,1,t))$ with no extra discriminant factor.

### The height-four shift $380$ in `P.M15024`

It remains to bound the proximity constant itself.
`ImportedBelow h y c a` means $a\le2^{2^{T_h(y+c)}}$ ([`ExplicitTowerBoundsForAbcConstants.lean` line 31](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L31), `w098372`, `P.M26213 26`).
Its algebra is: `.mono` widens $c$; `.pow e` sends $c\mapsto c+e$; `.mul`/`.add` send $(c,c')\mapsto\max(c,c')+2$; `.exp` sends $h\mapsto h+1$; `.up` sends $h\mapsto h+1$ at the same $c$ (via $a\le2^a$); `.absorb_shift`/`.restore_shift` move $c$ between the shift and the base $y$ ([lines 35–63](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L35-L63), `P.M26213 30–58`).
Constants $\le2^{20}\le2^y$ (for $y\ge20$) sit at shift $0$ via `tower_bound_of_le_two_pow_twenty` ([line 40–41](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L40-L41), `P.M26213 35–36`); in `P.M15024`, `below_of_le_two_pow` ($a\le2^y\Rightarrow$ shift $0$, [line 53](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L53), `w790401`, `P.M15024 48`) and `below_of_le_base` ($a\le y\Rightarrow$ shift $0$, [lines 55–56](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L55-L56), `w719995`, `P.M15024 50–51`) supply the parameters.

Validity and numerics are separate statements about the same constant.
[`default_kappa39_valid`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L20-L25) (`w582772`, `P.M15024 15–20`) is the term `bound_chain_of` ([`SubspaceAndUnitEquationBoundAssembly.lean` lines 50–55](../Edition/P/Roth/S/SubspaceAndUnitEquationBoundAssembly.lean#L50-L55), `w426400`, `P.M47743 45–50`) fed with `default_kappa30_valid` and twelve further subspace/wedge/scaling inputs, concluding `UniformZeroSumProximityBound (importedKappa39 defaultKappa30 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant)`.

The bound chain itself is one application term ([`bound_chain_of`](../Edition/P/Roth/S/SubspaceAndUnitEquationBoundAssembly.lean#L50-L55), `w426400`, `P.M47743 45–50`).
The zero-sum reduction `hE` receives the successive minima existence, product bound and gap rigidity inputs, the integral vector scaling bound, and the rigid tail input.
Its remaining argument is the wedge input `hG` applied to the annihilator height bound, the product bound again, the triangular basis bound, compound matrix identities, the two determinant bounds, and complementary wedge normality.
In `default_kappa39_valid` those slots are filled, in order, by the wedge assembly, unit equation reduction, linear forms estimate, successive minima product bound, reduced basis bound, compound matrix identities, determinant minimum product bound, ultrametric determinant bound, complementary wedge normal, large gap span bound, integral vector scaling bound, and rigid tail vanishing.

The annihilator bound behind the default constant is [`default_kappa30_valid`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L16-L18).
It applies [`annihilator_bound_of_integer_vanishing`](../Edition/P/Roth/A/ArithmeticAnnihilatorBoundAssembly.lean#L89-L93) to uniform integer vanishing, the number field vanishing reduction, prime selection and its transfer, relation system size bounds, discriminant height bounds, arithmetic solution existence, final null membership, and normal height from bounded weights.
Prime selection first converts the two vanishing inputs into a uniform prime selection bound at the block prime selection constant.
Then [`annihilator_bound_of_prime_selection`](../Edition/P/Roth/A/ArithmeticAnnihilatorBoundAssembly.lean#L84-L87) applies normal height from bounded weights to the arithmetic bound.
That bound argues by contradiction ([lines 20–82](../Edition/P/Roth/A/ArithmeticAnnihilatorBoundAssembly.lean#L20-L82)): a bounded presentation supplies the relation data, prime selection gives a prime and embeddings avoiding the norm product, final null membership puts the auxiliary point in the null space, and coefficient nonvanishing at the `energy`, `g` and `oneFour` coordinates contradicts the transferred estimate.
The constant is `kappa30_2` applied to [`importedKappa29`](../Edition/P/Roth/A/ArithmeticAnnihilatorBoundAssembly.lean#L17-L18), whose value is $(B(5\,\mathrm{totalSize}^2)+1)(c_F+1)$ with $B$ the block prime selection bound and $c_F$ given by `compositeKappa`. This gives `defaultKappa30` ([line 14](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L14)).

The wedge assembly is [`wedge_height_bound_assembly2`](../Edition/P/Roth/W/WedgeHeightBoundAssemblyProof.lean#L19-L575).
Its hypotheses are the annihilator height bound, successive minima product bound, triangular basis bound, compound matrix identities, determinant minimum product bound, ultrametric determinant bound, and complementary wedge normality.
The proof first bounds the prefactors, including $n!$, $C_3$, $c_{\mathrm{exp}}$ and $c_{\mathrm{ind}}$, by the wedge height constant ([lines 56–117](../Edition/P/Roth/W/WedgeHeightBoundAssemblyProof.lean#L56-L117)). The determinant bound and monotonicity give positivity and a logarithmic lower bound on the minima. The product bound controls the sum of their logarithms from above. A separate gap estimate gives the remaining inequality ([lines 122–156](../Edition/P/Roth/W/WedgeHeightBoundAssemblyProof.lean#L122-L156)).
The triangular basis input gives a unitriangular change of the initial vectors, and the compound matrix family of the selected forms is integral, with nonzero determinants at the chosen places.
Finally the annihilator bound is applied in dimension $\binom{n}{n-k}$ to a family of $R^n$ compound matrices at scale $J=(n+R+1)h$, and the unitriangular step rewrites the conclusion back to the original vectors ([lines 565–573](../Edition/P/Roth/W/WedgeHeightBoundAssemblyProof.lean#L565-L573)).
Helpers below these three assemblies stay cited by statement.
[`importedKappa39`](../Edition/P/Roth/S/SubspaceAndUnitEquationBoundAssembly.lean#L14-L15) (`w662709`, `P.M47743 9–10`) is `exceptionalSubspaceThreshold (wedgeHeightBoundConstant boundFun C₃ degreeBound9) C₃ C₇ (fun _ _ _ => 0) exponentFn n (n+1) d t`, i.e. with $G=$ `wedgeHeightBoundConstant` and $C_S\equiv0$:

$$
8n^2(t+1)\cdot B\cdot(G(n,n{+}1,d,s,u)+1)+4^nn(2\cdot0+n+1),
$$

where $B=(C_3+C_7+\mathrm{exponentFn}(d)+1)(0+1)(n+R+1)(d+1)(R^n+1)$ at $R=n+1$, $s=n^2(t+1)-1$, $u=2R^nn^2(n+R+1)(t+1)-1$ ([lines 139–143](../Edition/P/Roth/S/SuccessiveMinimaAndSubspaceReductions.lean#L139-L143), `w414760`, `P.M85490 133–137`).
The wedge constant itself is $(C_3+C_9+1)(n+R+2)^2(d+1)(n!+1)(s+1)(1+\sum_{k<n}\mathrm{boundFun}\binom nk(R^n)d(\cdots)u)$ ([lines 98–100](../Edition/P/Roth/S/SuccessiveMinimaAndSubspaceReductions.lean#L98-L100), `w235643`, `P.M85490 92–94`).
`default_kappa39_below` bounds this expression by $2^{2^{T_4(y+380)}}=T_6(y+380)$. The proof uses only the formula for the constant.

Upstream, `defaultKappa30` is bounded at height $4$, shift $340$.
[`default_kappa30_below`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L253-L263) (`w711293`, `P.M15024 248–258`) feeds `kappa22_below` (`totalSize`, height $3$ shift $150$, [lines 213–228](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L213-L228), `w221187`, `P.M15024 208–223`) into $5\cdot\mathrm{totalSize}^2$ (shift $160$, height $3$), then `block_size_tower_bound` (shift $30$ at the absorbed base, restoring to $190$), then `PolyBounds2.imported_below_succ_default` (height $+1$, shift $130$ at the absorbed base $y+190$, restoring to $320$; [lines 42–44](../Edition/P/Arithmetic/D/DoubleExponentialPrimeDefectBound.lean#L42-L44), `w539477`, `P.M79380 36–38`).
The final expression also includes `kappa28_below` (`compositeKappa`, height $1$ shift $90$, [lines 230–251](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L230-L251), `w755211`, `P.M15024 225–246`) raised by `.up` three times, the block-size argument raised once, the argument $u$ raised four times, squared parameter factors, and slot constants at height $4$; successive `.add`/`.mul` ($+2$ each) are absorbed by `.mono` to $340$.

[`kappa37_succ_below`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L265-L297) (`w680358`, `P.M15024 260–292`) bounds the wedge constant $G$ at $R=n+1$, height $4$, shift $370$.
Its $n$ summands are each `defaultKappa30 (n.choose k) ((n+1)^n) d (2*(n+(n+1)+1)*(s+1)-1) u`, bounded at base $y+20$ (all inputs absorbed: $\binom nk\le2^n\le2^y$, $(n+1)^n$ by `pow_below_of_le_base`, $d$, and the two displayed parameters) and restored to shift $20+340=360$ ([lines 275–279](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L275-L279), `P.M15024 270–274`).
Summing over $n$ values (`Finset.sum_le_card_nsmul`, then one `.mul` by $n$) gives the sum at shift $362$ ([lines 280–286](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L280-L286), `P.M15024 275–281`).
The polynomial prefactors are bounded at height $0$: `secondMinkowskiConstant n (n+1) d` at shift $12$ ([lines 287–289](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L287-L289), `P.M15024 282–284`), `reducedBasisConstant integralApproximationDegreeFactor n (n+1) d` $=2^n\cdot n+n^2+n\cdot(2d(d+1))$ at shift $10$ ([lines 290–292](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L290-L292), `P.M15024 285–287`), and $n!$ at shift $0$ via $n!\le n^n$ (`Nat.factorial_le_pow`, [lines 293–294](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L293-L294), `P.M15024 288–289`).
Multiplying $(C_3+C_9+1)\cdot(n+(n+1)+2)^2\cdot(d+1)\cdot(n!+1)\cdot(s+1)$ by $(1+\text{sum})$, with the height-$0$ prefactor raised by `.up` four times to height $4$ ([lines 295–297](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L295-L297), `P.M15024 290–292`), and widening, gives shift $370$.

Finally [`default_kappa39_below`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L299-L325) (`w407082`, `P.M15024 294–320`) assumes $20\le y$, $n\le y$, $d\le y$ and $t$ at height $0$ shift $0$, and proves the displayed `importedKappa39 … n d t` is `ImportedBelow 4 y 380`.
Height-$0$ inputs: $n,d$ (shift $0$), $(n+1)^n$ (shift $0$, `pow_below_of_le_base`, [lines 58–64](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L58-L64), `w354050`, `P.M15024 53–59`), $n+(n+1)+1$ (shift $10$), $s=n^2(t+1)-1$ (shift $10$, [lines 308–309](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L308-L309), `P.M15024 303–304`), and $u=2(n+1)^nn^2(n+(n+1)+1)(t+1)-1$ (shift $20$, [lines 310–311](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L310-L311), `P.M15024 305–306`); the two subtractions are discharged by `.of_le2 (Nat.sub_le _ _)`.
`secondMinkowskiConstant` is at shift $12$ ([lines 312–314](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L312-L314), `P.M15024 307–309`) and `wedgeRigidityConstant secondMinkowskiConstant n (n+1) d` at shift $20$ ([lines 315–317](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L315-L317), `P.M15024 310–312`).
The bracket $B$ (with `integralPointScalingConstant d` built as $2d+2$ and the $C_S\equiv0$ factor as $(0+1)$) is at shift $40$ ([lines 318–321](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L318-L321), `P.M15024 313–316`).

The last line is now forced by the combinator arithmetic.
The prefix $8n^2(t+1)$ is at height $0$ shift $6$ (pow $2$, mul $+2$, mul $+2$); times $B$ (shift $40$) gives shift $42$; `.up` four times gives height $4$, shift $42$.
`hG.add (slotLabels 1)` is height $4$, shift $\max(370,0)+2=372$; multiplying gives shift $\max(42,372)+2=374$.
The second summand $4^nn(2\cdot0+n+1)$ is at height $0$ shift $8$, raised to height $4$ at shift $8$ ([lines 323–325](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L323-L325), `P.M15024 318–320`).
One `.add` gives $\max(374,8)+2=376$, and `.mono (by decide)` widens it to the stated $380$, leaving $4$ of slack in this last step.
Feeding this at base $y+10$ through `default_kappa40_zero_below` (already traced above) then yields shift $400$, i.e. $U(j,d,0)\le2^{2^{T_4(y+400)}}=T_6(y+400)$ after the two definitional exponentiations in `ImportedBelow`.

## Compare the other rational statement

The [rational part of the conjecture](../EntryPoints/project-05/FueterPolyaConjectureB.lean#L272-L297) uses a different choice, $A=U(2,1,0)+U(3,1,0)$ with its own choice of the function $U$, and states $n>24+2A$.
The explicit theorem bounds the individual constants directly and uses a common majorant.
Its conclusion concerns injectivity alone. The impossibility of a polynomial bijection $\mathbb Q^2\to\mathbb Q$ is a separate assertion in the other project.

To inspect the numerical contradiction, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-03 P.M15143
python3 scripts/inventory.py --read . project-03 P.M15143 | cat -n | sed -n '171,203p'
```
