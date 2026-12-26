# A four-term height bound, including one zero coordinate

The [entry point](../EntryPoints/project-12/FourTermEquationA.lean#L20-L26) proves `FourTermEquation.Bound`.
Its most instructive step is a change of variables. A bound for **four nonzero terms**
can control a solution with just **three nonzero terms**. It costs one increment in
an argument of the Ackermann function.

## What is bounded

Take any number field $F$ of degree $d$ and discriminant $\Delta$.
Take a natural number $N\ge 7$ with $N\ne 8$, and two tuples $c,x\in F^4$.
Set $s_i=c_i x_i^N$. The hypotheses are

* every $c_i$ is nonzero,
* $\sum_i s_i=0$,
* $s_i+s_j\ne 0$ for every pair of distinct indices.

Let $S$ be the finite primes where **some** coefficient has multiplicative
valuation different from $1$. A zero or a pole of any coefficient contributes.
Write $W(S)=\sum_{v\in S}\log \mathrm{N}\mathfrak p_v$. Each prime contributes
once, regardless of order or how many coefficients it affects.
With $h$ the source's projective tuple `logHeight` and $A(m)=\mathrm{ack}(13,m)$,
the conclusion is

$$
N h(x)\le h(c^{-1})+A(28)W(S)+A(d+29)(1+\log|\Delta|).
$$

The reciprocal is coordinatewise. There is no division by $d$ in this statement.
See [`Statements.FourTermEquation 14–15`](../Edition/Statements/FourTermEquation.lean#L14-L15), [`Statements.FourTermEquation 22–27`](../Edition/Statements/FourTermEquation.lean#L22-L27) and
[`Statements.FourTermEquation 31–35`](../Edition/Statements/FourTermEquation.lean#L31-L35). The wrapper [`Statements.FourTermEquationProvedA 10–16`](../Edition/Statements/FourTermEquationProvedA.lean#L15-L21)
uses definitional equality for the count, bound and hypotheses. The call
[`P.M20912 35`](../Edition/P/Arithmetic/P/PlaneOcticMainAssembly.lean#L41) (`w646867`, `offLinesProof`) applies `w502001` to `v211985`. Their types in [`P.M85440 11–12`](../Edition/P/Arithmetic/P/PlaneOcticReductionStatements.lean#L16-L17)
(`v810778`, `FourNonzeroTermsHeightBound`) and [`P.M85440 38`](../Edition/P/Arithmetic/P/PlaneOcticReductionStatements.lean#L43) (`w863832`, `OffLinesFromFourNonzeroTerms`) expose the stronger hypothesis and the change from $28$ to $29$.

Throughout this guide, inline `P.Mxxxxx a–b` citations record inclusive line numbers in the original `project-12` archive, while clickable links jump to the corresponding lines in the reading edition (shifted downward by each module's opening comment header (when present), plus wrapped continuation lines in a few files).

## The nonzero case and the missing exponent

First suppose every $s_i$ is nonzero (`v774258`, [`NondegenerateZeroSum`](../Edition/P/Arithmetic/F/FourTermPowerFinitenessConjectures.lean#L27-L28), `P.M68112 21–22`).
At a prime $v$ choose $k$ maximizing the multiplicative valuation of $s_k$.
In ordinary additive notation define

$$
m_j=\mathrm{ord}_v(s_j/s_k)\ge 0.
$$

For $v\notin S$ we have $m_j=N\,\mathrm{ord}_v(x_j/x_k)$.
So every $m_j$ is either zero or at least seven, and $m_j=8$ would force $N=8$.
This is `v455516` ([`valuation_gap_and_exponent_eq_eight`](../Edition/P/Arithmetic/T/TwistedPowerFinitenessReduction.lean#L19-L29), `P.M06116 13–23`, delegating to `w413764`, [`discrete_power_gap_and_exp_neg_eight`](../Edition/P/Arithmetic/N/NumberFieldPowerValuationReduction.lean#L17-L39), `P.M70134 12–34`). Lean writes the value at order eight as `WithZero.exp (-8 : ℤ)`.

Why are **both** tests useful? The proved dichotomy `w230105` ([`height_bound_number_field`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L78-L81), `P.M84640 72–75`, wrapping `w964264`, [`ack_bound_holds`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L72-L74), `P.M84640 66–68`) — stated as `w487288` ([`PrimitiveSumRadicalBound`](../Edition/P/Arithmetic/P/PlaneOcticReductionStatements.lean#L12-L14), `P.M85440 7–9`) and re-exported at [`P.M71664 7`](../Edition/P/Arithmetic/B/BranchConfigurationInputs.lean#L13) (`w982453`) — gives two branches.

1. The ordinary bound for $h(s)$ charges primes with some $1\le m_j\le 6$, i.e.
   `WithZero.exp (-7 : ℤ) < v(s_j / s_k) < 1` (`w611714`,
   [`smallOrderCount`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L39-L41), `P.M03121 34–36`).
   They are all in $S$, so their weight is at most $W(S)$.
2. On the exceptional locus the four terms, after permutation and passage to
   an algebraic closure, satisfy `w619517`
   ([`OctavicParametrization`](../Edition/P/Arithmetic/L/LocalRealizabilityConditions.lean#L103-L105), `P.M19956 97–99`):
   write $u=\iota\circ s$ for the embedded tuple. There are $\sigma\in S_4$ and $\alpha,a,b,c_0,e$ with $\alpha^4=2$,
   $a^8=u(\sigma(0))$, $b^8=u(\sigma(1))$, $c_0^8=-u(\sigma(2))$, $e^8=-u(\sigma(3))$,
   $a^2+b^2=\alpha c_0e$ and $c_0^2+e^2=\alpha ab$ (so the permuted tuple is
   $(a^8,b^8,-c_0^8,-e^8)$; `w545194`,
   [`sum_eq_zero_of_special_form`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L39-L48), `P.M84640 33–42`,
   checks that every such tuple automatically sums to zero). The estimate `w443447`
   ([`logHeight_le_of_avoiding_eighth_power`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L187-L191), `P.M02276 181–185`)
   needs one fixed index $i$ such that $m_i\ne8$ at every prime outside $S$.
   The calculation above works for every index, so the proof takes $i=0$.

The next four subsections trace `P.M02276` together with the helpers it calls in `P.M38354` and `P.M03121`. Write $h_1(z)$ for `logHeight₁ z` (and $h_1^M$ when working over a number field $M$ of degree $d_M=[M:\mathbb Q]$), $\mathrm{ht}(z)=h_1(z)/d$ ([`ht`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L21), `P.M03121 16`), and $W(P)$ for `primeLogNormSum P` (`v655071`, [`P.M03121 17–18`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L22-L23)). In Lean's `WithZero (Multiplicative ℤ)` convention, write $v(z)$ for `v.valuation F z`; for $z\ne0$, $v(z)=\exp(-\mathrm{ord}_v(z))$, so $v(z)<1$ marks a zero and $1<v(z)$ marks a pole.

### Parametrizing the exceptional eighth-power locus

For any commutative ring $R$ and $X,Y\in R$, `P.M38354` defines the quartic-type tuple (`w582710`, [`exceptionalTuple`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L18-L19), `P.M38354 12–13`), curve relation (`w915440`, [`ExceptionalCurveEquation`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L21), `P.M38354 15`) and exceptional polynomial ([`Lw`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L23), `P.M38354 17`):

$$
\begin{aligned}
T(X,Y)&=\bigl(2X^4Y^2,\;2Y^2,\;-Y^4(X+1)^4,\;-(X+1)^4\bigr),\\
(X+1)^2(Y+1)^2&=2XY,\\
\mathrm{Lw}(W)&=(W^2+2)(W^2-4W+8)(2W^2-2W+1).
\end{aligned}
$$

It also defines `w888211` ([`AvoidsOrderEight`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L25-L26), `P.M38354 19–20`) for a prime set $S$ and $t\in F^4$ by requiring $v(t_0)\ne\exp(-8)\sup_j v(t_j)$ for every $v\notin S$.

Given a characteristic-zero field $K$ and a tuple $u\in K^4$ with $u_j\ne0$ for all $j$ satisfying `OctavicParametrization u`, `w589633` ([`exists_exceptional_parametrization`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L39-L78), `P.M38354 33–72`) notes that $a,b,c_0,e$ are all nonzero and sets

$$
X=(a/b)^2,\qquad Y=(c_0/e)^2,\qquad \lambda=\frac{b^8}{2Y^2},
$$

all nonzero (using $2\ne0$ in characteristic zero). Multiplying the two quadratic relations and squaring gives $(a^2+b^2)^2(c_0^2+e^2)^2=2a^2b^2c_0^2e^2$ (`w953553`, [`P.M38354 27–31`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L33-L37)), which implies $(X+1)^2(Y+1)^2=2XY$. Together with $(a^2+b^2)^4=2c_0^4e^4$ (`w614532`, [`P.M38354 22–25`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L28-L31)), this yields $u(\sigma(j))=\lambda\,T(X,Y)_j$ for all $j\in\{0,1,2,3\}$.

The opening section of `P.M02276` records elementary `logHeight₁` bounds over an arbitrary number field $M$ (replacing $\log 2$ by $1$ via `Real.log_two_lt_d9` and `totalWeight M = d_M`):

* `v473267` ([`logHeight_add_le_finrank`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L17-L20), `P.M02276 11–14`): $h_1(x+y)\le h_1(x)+h_1(y)+d_M$.
* `w495199` / `w353605` ([`logHeight_natCast_le3`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L22-L25), `P.M02276 16–19`, and [`logHeight_ofNat_le`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L27), `P.M02276 21`): $h_1(n)\le n\,d_M$ for $n\in\mathbb N$ by induction.
* `w072318` ([`logHeight_le_of_quadratic`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L29-L33), `P.M02276 23–27`): if $x^2=\alpha_1 x-\beta_1$ in $M$, then $h_1(x)\le h_1(\alpha_1)+h_1(\beta_1)+d_M$, from $2h_1(x)=h_1(x^2)\le h_1(\alpha_1)+h_1(x)+h_1(\beta_1)+d_M$.
* `w019388` ([`logHeight_le_sum_coords`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L35-L41), `P.M02276 29–35`): $h(t)\le\sum_{j=0}^3 h_1(t_j)$, factoring $t$ as the coordinatewise product of the four tuples placing $t_j$ at slot $j$ and $1$ elsewhere.
* `w918537` ([`logHeight_quartic_family_le`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L43-L55), `P.M02276 37–49`): for every $j\in\{0,1,2,3\}$, $h_1(T(x,y)_j)\le 4(h_1(x)+h_1(y))+4d_M$ (using $h_1(2)\le 2d_M$ and $h_1(x)\ge0$, $h_1(y)\ge0$; the third entry $-y^4(x+1)^4$ attains the full coefficient).
* `w438168` ([`logHeight_pair_bounds`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L57-L72), `P.M02276 51–66`): assuming $x\ne0$, $y\ne0$ and $(x+1)^2(y+1)^2=2xy$, note $x+1\ne0$ (else $2xy=0$) and put $w=2x/(x+1)^2$. Then $y^2=(w-2)y-1$ and $x^2=(2w^{-1}-2)x-1$; applying `w072318` gives $h_1(y)\le h_1(w)+4d_M$ and $h_1(x)\le h_1(w)+6d_M$, while $h_1(w)\le h_1(2)+h_1(x)+2h_1(x+1)\le 3h_1(x)+4d_M$. Hence

$$
h_1(y)\le 3h_1(x)+8d_M,\qquad h_1(x)+h_1(y)\le 2h_1(w)+10d_M.
$$

### Degenerate parameters and descent to $F$

Theorem `w443447` ([`logHeight_le_of_avoiding_eighth_power`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L187-L247), `P.M02276 181–241`) takes a finite prime set $S$, a function $\mathcal A:\mathbb N^4\to\mathbb N$ (named `A` in Lean, distinct from the one-variable shorthand $A(m)=\mathrm{ack}(13,m)$ above) satisfying `w295008` (`LinearDiscriminantPolynomialBound`, stated in the next subsection), a tuple $s\in F^4$ with $s_j\ne0$ for all $j$, an index $i\in\{0,1,2,3\}$, the hypothesis that `OctavicParametrization` holds for $\iota\circ s$ (where $\iota:F\to\overline F$ embeds $F$ into `AlgebraicClosure F`), and $v(s_i)\ne\exp(-8)\sup_j v(s_j)$ for all $v\notin S$. It proves

$$
h(s)\le 512\,W(S)+d\bigl(84^2\,\mathcal A(3,3,d,8)+84^3\bigr)\bigl(1+\log|\Delta|\bigr).
$$

At `P.M02276 192` ([line 198](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L198)), `w589633` produces $\sigma,X,Y,\lambda$ over $\overline F$ with $X,Y,\lambda\ne0$, $(X+1)^2(Y+1)^2=2XY$ and $\iota(s(\sigma(j)))=\lambda\,T(X,Y)_j$. Set $W=2X/(X+1)^2$.

**Degenerate branch (`P.M02276 193–215`, [lines 199–221](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L199-L221)).** Suppose $\mathrm{Lw}(W)=0$, $X^8=1$ or $Y^8=1$. Since $X$ and $Y$ are integral over $F$, the intermediate field $M=F(X,Y)\subseteq\overline F$ is finite over $F$, hence a number field. Lemma `w020287` ([`logHeight_sum_bounded_of_degenerate`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L74-L90), `P.M02276 68–84`) bounds $h_1^M(X)+h_1^M(Y)\le 36d_M$ across all five cases:

| Case | Equation or zero height | Bound on $h_1^M(W)$ | Resulting bound on $h_1^M(X)+h_1^M(Y)$ |
| --- | --- | --- | --- |
| $W^2+2=0$ | $W^2=0\cdot W-2$ | $\le 3d_M$ | $\le 16d_M$ |
| $W^2-4W+8=0$ | $W^2=4W-8$ | $\le(4+8+1)d_M=13d_M$ | $\le 36d_M$ |
| $2W^2-2W+1=0$ | $W^2=1\cdot W-2^{-1}$ | $\le 3d_M$ | $\le 16d_M$ |
| $X^8=1$ | $h_1^M(X)=0$ | — | $\le 8d_M$ (via `w438168`) |
| $Y^8=1$ | $h_1^M(Y)=0$ | — | $\le 8d_M$ (swap via `w745372`, [`P.M38354 309–311`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L315-L317)) |

Applying `w918537` gives $h_1^M(T(X,Y)_j)\le 4\cdot 36d_M+4d_M=148d_M$ for each $j$. For $u_j=s(\sigma(0))^{-1}s(\sigma(j))\in F$, cancel the nonzero scalar $\lambda$ in the algebraic closure. Injectivity then identifies the image of $u_j$ in $M$ with $T(X,Y)_0^{-1}T(X,Y)_j$, so $h_1^M(T(X,Y)_0^{-1}T(X,Y)_j)\le 296d_M$ (using inversion invariance of $h_1^M$). By `w422680` ([`height_invariant_under_embedding`](../Edition/P/Arithmetic/N/NumberFieldHeightAndCurveTransfers.lean#L19), `P.M57434 13`, proving `w583472` of [`P.M03121 27–28`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L32-L33)), $\mathrm{ht}$ is preserved under $F\hookrightarrow M$, so $h_1^F(u_j)\le 296d$. Scaling and permutation invariance of $h$ together with `w019388` give $h(s)=h(u)\le 4\cdot 296d=1184d$ (as arithmetic, $1184\le 84^3=592704$, and $W(S),\,\mathcal A(3,3,d,8),\,\log|\Delta|\ge0$).

### Where the factor $36$ comes from

<!-- passage-translation:start -->
The [five-case lemma](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L74-L90)
(`w020287`, P.M02276 68–84) assumes that $X,Y$ are nonzero and satisfy
the [curve equation](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L21-L23)
$(X+1)^2(Y+1)^2=2XY$. Write $W=2X/(X+1)^2$ and abbreviate $h_1^M$ to $h$.
At line 73 the proof gets two bounds from
[`logHeight_pair_bounds`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L57-L58) (`w438168`).

$$
\begin{aligned}
\texttt{a1} &\quad h(Y)\le 3h(X)+8d_M,\\
\texttt{a2} &\quad h(X)+h(Y)\le 2h(W)+10d_M.
\end{aligned}
$$

#### The three factors of $L_w(W)$

Lines 75–77 name $W$ and split the product defining $L_w$ (P.M38354 17).
In each case [the quadratic estimate](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L29-L33)
(`w072318`, P.M02276 23) gives

$$
W^2=aW-b \quad\Longrightarrow\quad h(W)\le h(a)+h(b)+d_M.
$$

* For $W^2+2=0$, take $a=0$ and $b=2$ (lines 78–79).
  The rewrite `logHeight₁_zero` evaluates $h(a)$. The estimate
  $h(2)\le 2d_M$ from line 71 gives $h(W)\le 3d_M$.
* For $W^2-4W+8=0$, take $a=4$ and $b=8$ (line 80).
  [The bound for integer constants](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L22-L27)
  gives $h(W)\le(4+8+1)d_M=13d_M$.
* For $2W^2-2W+1=0$, divide by two and use $a=1$ and $b=2^{-1}$
  (lines 81–82). Since $h(1)=0$ and $h(2^{-1})=h(2)$, the bound is $3d_M$.

Substitution in `a2` yields $16d_M$, $36d_M$ and $16d_M$. The second
factor accounts for the uniform constant.

#### The eighth-power cases

The local lemma `u` at line 70 applies height to $z^8=1$, so
$8h(z)=h(1)=0$. For $X^8=1$ use `a1` (line 83). For $Y^8=1$ first
swap the coordinates with `w745372` and apply the first bound of
`w438168` to $(Y,X)$ (line 84). Both give $h(X)+h(Y)\le 8d_M$.

The sharper bounds explain the table. In Lean each `linarith` call
proves the common target $h(X)+h(Y)\le 36d_M$ directly.
<!-- passage-translation:end -->

**Descent and reindexing (`P.M02276 216–225`, [lines 222–231](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L222-L231)).** Otherwise $\mathrm{Lw}(W)\ne0$, $X^8\ne1$ and $Y^8\ne1$. Every $t_j=\lambda\,T(X,Y)_j=\iota(s(\sigma(j)))$ lies in $\mathrm{range}\,\iota$.

1. **Descending $W$.** Lemma `w855911` ([`parameter_in_range_or_lw_zero`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L121-L143), `P.M38354 115–137`) notes $X+1\ne0$ and uses the two identities `w176884` ([`P.M38354 84–91`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L90-L97)) and `w204399` ([`P.M38354 93–102`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L99-L108)) to show that both $r=W^4=4t_0t_1/(t_2t_3)$ and $q=2W^3-5W^2+4W=\bigl(r+4-(t_0+t_1)^2/(t_2t_3)\bigr)/4$ (called `c` in Lean) lie in $\mathrm{range}\,\iota$. Then `w204871` ([`recover_parameter_from_powers`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L110-L119), `P.M38354 104–113`) writes

   $$
   W=-\frac{5q^2-4qr-16q-45r}{2q^2-40q+34r+64},
   $$

   whose denominator equals $4\,\mathrm{Lw}(W)\ne0$ in characteristic zero. Since $\mathrm{Lw}(W)\ne0$, $W=\iota(w_0)$ for some $w_0\in F$.
2. **Descending $X$ and $Y$.** Lemma `w941812` ([`parameters_descend_or_eighth_roots`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L166-L202), `P.M38354 160–196`) observes $X+X^{-1}=\iota(2/w_0-2)$ and $X^4=t_0/t_1$, as well as $Y+Y^{-1}=\iota(w_0-2)$ (from $(X+1)^2(Y+1)^2=2XY$) and $Y^4=t_2/t_3$. Its helper `w759405` ([`mem_range_or_pow_eight_eq_one`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L145-L164), `P.M38354 139–158`) uses the identity $Z^4=\bigl(\iota(a_0)^3-2\iota(a_0)\bigr)Z-\iota(a_0)^2+1$ for $Z\ne0$ with $Z+Z^{-1}=\iota(a_0)$ and $Z^4=\iota(b_0)$: if $\iota(a_0)^3-2\iota(a_0)\ne0$, solving gives $Z=\iota\bigl((b_0+a_0^2-1)/(a_0^3-2a_0)\bigr)$; otherwise $Z^8=1$. Because $X^8\ne1$ and $Y^8\ne1$, both lift to elements of $F$.
3. **Recovering the scalar and moving $i$ to slot $0$.** Lemma `w438109` ([`descend_and_reindex_tuple`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L346-L386), `P.M38354 340–380`) uses injectivity of $\iota$ to pull back the curve equation and the nonzero scalar $\mu_0=s(\sigma(3))/T(x,y)_3\in F$ (since $T(x,y)_3=-(x+1)^4\ne0$). It then invokes `w844718` ([`reparametrize_with_first_index`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L319-L344), `P.M38354 313–338`), branching on $\sigma^{-1}(i)\in\{0,1,2,3\}$: keeping $(\sigma,\mu_0,x,y)$ at $0$, applying $(0\;1)$ — sending $(x,y)\mapsto(x^{-1},y)$ with scalar factor $x^4$ (`w421788`, [`P.M38354 288–291`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L294-L297); `w297564`, [`P.M38354 293–298`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L299-L304)) — at $1$, applying $(0\;2)(1\;3)$ — sending $(x,y)\mapsto(y,x)$ with scalar factor $-(x+1)^4/(2x^2)$ (`w728400`, [`P.M38354 300–307`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L306-L313)) — at $2$, and composing $(0\;2)(1\;3)(0\;1)$ at $3$. This returns $\pi\in S_4$ with $\pi(0)=i$ and nonzero $\mu,x,y\in F$ (reusing the names `c, x, y` in Lean) satisfying $(x+1)^2(y+1)^2=2xy$ and $s(\pi(j))=\mu\,T(x,y)_j$. Scaling and permutation invariance plus `w019388` give $h(s)=h(T(x,y))\le\sum_{j=0}^3 h_1(T(x,y)_j)$.

### Prime count and the degree-3 separable estimate

For $x\in F$ define the weighted prime set

$$
W_f(x)=W\bigl(\{v : 1<v(x)\;\lor\;v\bigl(x(2x^2+3x+2)\bigr)<1\}\bigr).
$$

Lemma `w046142` ([`place_count_le_of_aux_bound`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L96-L185), `P.M02276 90–179`) assumes $S$ is finite, $x,y\in F$ are nonzero with $(x+1)^2(y+1)^2=2xy$, $2x^2+3x+2\ne0$, and `AvoidsOrderEight S (T(x, y))`, and proves

$$
W_f(x)\le \frac{7}{4}h_1(x)+W(S)+18d.
$$

First (`P.M02276 93–99`, [lines 99–105](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L99-L105)), completing the square $2x^2+3x+2=\bigl((4x+3)^2+7\bigr)\cdot 8^{-1}$ yields

$$
h_1(2x^2+3x+2)\le 2(4d+h_1(x)+3d+d)+d+7d+8d=2h_1(x)+32d.
$$

Next, every prime counted in $W_f(x)$ falls into $S_2\cup Z\cup P_\infty\cup Z_g$, where $S_2=\{v : v\in S\lor v(2)\ne 1\}$ (`A` in Lean), and off $S_2$ (so $v\notin S$ and $v(2)=1$) the three sets are $Z$ ($v(x)<1$), $P_\infty$ ($1<v(x)$, Lean's `Pl`) and $Z_g$ ($v(2x^2+3x+2)<1$, Lean's `w985113` / `zeroSet`), at `P.M02276 109–119` ([lines 115–125](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L115-L125)). For primes with $v(2)=1$ (hence $v(3)=v(1+2)\le 1$), `w372073` ([`curve_valuation_parity_and_order`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L422-L532), `P.M38354 416–526`) rests on the curve identity `w119191` ([`neg_cubic_eq_square`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L410-L416), `P.M38354 404–410`):

$$
-x(2x^2+3x+2)=\left(\frac{(x+1)^2(y^2-1)}{2y}\right)^2.
$$

Writing $k_x,k_g,k_s\in\mathbb Z$ for the exponents in $v(x)=\exp(k_x)$, $v(2x^2+3x+2)=\exp(k_g)$ and the right-hand base (all nonzero), this forces $k_x+k_g=2k_s$:

* If $k_x<0$ ($Z$), then $v(2x^2+3x)<1=v(2)$, so $k_g=0$ and $k_x=2k_s=-2m$ for some integer $m>0$. Moreover $v(x+1)=1$, and $(x+1)^2(y+1)^2=2xy$ forces $v(y)=1$ (a negative exponent $k_y$ would compare $0$ with $k_x+k_y<0$; a positive $k_y$ would compare $2k_y$ with $k_x+k_y<k_y$). Thus $T(x,y)$ has exponents $4k_x=-8m,0,0,0$, so $\sup_j v(T(x,y)_j)=1$ and $v(T(x,y)_0)=\exp(-8m)\sup_j v(T(x,y)_j)$. Because $v\notin S$, `AvoidsOrderEight` rules out $m=1$ (`P.M02276 125–128`, [lines 131–134](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L131-L134)), giving $m\ge 2$ and $v(x)\le\exp(-4)$.
* If $k_x>0$ ($P_\infty$), then $v(3x+2)<v(2x^2)=\exp(2k_x)$, so $k_g=2k_x$ and $3k_x=2k_s$; thus $k_x=2m$ for some $m>0$, giving $v(x^{-1})\le\exp(-2)$.
* If $k_g<0$ ($Z_g$), the two preceding clauses rule out $k_x<0$ and $k_x>0$, leaving $k_x=0$ and $k_g=2k_s=-2m$ for some $m>0$, giving $v(2x^2+3x+2)\le\exp(-2)$.

Helper `w518561` ([`mul_count_le_log_height`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L568-L620), `P.M38354 562–614`) shows that if $z\ne0$ and $v(z)\le\exp(-k)$ ($k\in\mathbb N$) for all $v$ satisfying $P(v)$, then $k\,W(P)\le h_1(z^{-1})=h_1(z)$. Applying it to $\{v : v(2)\ne 1\}$ (since $v(2)\le 1$ and $v(2)\ne 1$ give $v(2)\le\exp(-1)$ by discreteness) and to $Z,P_\infty,Z_g$ (`P.M02276 102–106, 145–179`, [lines 108–112](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L108-L112) and [151–185](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L151-L185)), and checking finiteness, yields:

| Set | Bound fed to `w518561` | Resulting weight bound |
| --- | --- | --- |
| $S_2=S\cup\{v(2)\ne1\}$ | $v(2)\le\exp(-1)$ on $v(2)\ne1$ | $W(S_2)\le W(S)+h_1(2)\le W(S)+2d$ |
| $Z$ ($v\notin S_2$, $v(x)<1$) | $v(x)\le\exp(-4)$ | $W(Z)\le\tfrac{1}{4}h_1(x)$ |
| $P_\infty$ ($v\notin S_2$, $1<v(x)$) | $v(x^{-1})\le\exp(-2)$ | $W(P_\infty)\le\tfrac{1}{2}h_1(x^{-1})=\tfrac{1}{2}h_1(x)$ |
| $Z_g$ ($v\notin S_2$, $v(2x^2+3x+2)<1$) | $v(2x^2+3x+2)\le\exp(-2)$ | $W(Z_g)\le\tfrac{1}{2}h_1(2x^2+3x+2)\le h_1(x)+16d$ |

Adding the four rows gives $\bigl(\tfrac{1}{4}+\tfrac{1}{2}+1\bigr)h_1(x)+W(S)+(2+16)d=\tfrac{7}{4}h_1(x)+W(S)+18d$ (by monotonicity `w011796`, [`P.M38354 628–643`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L634-L649), and union subadditivity `w204121`, [`P.M38354 645–655`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L651-L661)).

Returning to `w443447` (`P.M02276 226–240`, [lines 232–246](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L232-L246)), write $K_F=\mathcal A(3,3,d,8)\bigl(1+\log|\Delta|\bigr)$. Lean proves

$$
h_1(x)\le 8\bigl(W(S)+18d+d\,K_F\bigr)
$$

by splitting on whether $2x^2+3x+2=0$:

* **If $2x^2+3x+2=0$** (`P.M02276 228–233`, [lines 234–239](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L234-L239)): rewrite as $x^2=-(3\cdot 2^{-1})x-1$. Lemma `w072318` gives $h_1(x)\le h_1(3)+h_1(2)+d\le 6d\le 144d=8\cdot 18d$ (with $W(S),d\,K_F\ge0$).
* **If $2x^2+3x+2\ne0$** (`P.M02276 234–240`, [lines 240–246](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L240-L246)): lemma `w216033` ([`avoids_order_eight_of_scaled_perm`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L388-L408), `P.M38354 382–402`) transfers the order-eight avoidance from $s_i$ to $T(x,y)_0$ using $\pi(0)=i$ and $\mu\ne0$, so `w046142` gives $W_f(x)\le\tfrac{7}{4}h_1(x)+W(S)+18d$. In the opposite direction, `w295008` ([`LinearDiscriminantPolynomialBound`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L24-L31), `P.M03121 19–26`) states that for every $f\in\mathbb Z[X]$ whose image $f_{\mathbb Q}\in\mathbb Q[X]$ is separable, all $H,d,n\in\mathbb N$ with $|f_k|\le H$ for every coefficient $f_k$, every number field $F$ with $[F:\mathbb Q]=d$, and every $x\in F$ with $f_{\mathbb Q}(x)\ne0$,

  $$
  \left(\deg f_{\mathbb Q}-1-\frac{1}{n+1}\right)\mathrm{ht}(x)\le\frac{W\bigl(\{v : 1<v(x)\lor v(f_{\mathbb Q}(x))<1\}\bigr)}{d}+\mathcal A(\deg f,H,d,n)\bigl(1+\log|\Delta|\bigr).
  $$

  Lean applies this to `w379523` ([`curveCubic`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L759-L761), `P.M38354 753–755`), $f(X)=2X^3+3X^2+2X$, with $H=3$, $d=[F:\mathbb Q]$ and $n=8$, supplying four proved facts from `P.M38354`: `w335489` ([`762–764`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L768-L770), $\deg f_{\mathbb Q}=3$, matching $\deg f$ by injectivity of $\mathbb Z\to\mathbb Q$); `w012630` ([`766–774`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L772-L780), separability of $f_{\mathbb Q}$ via the Bézout identity $\bigl(-\tfrac{9}{7}X-\tfrac{18}{7}\bigr)f_{\mathbb Q}(X)+\bigl(\tfrac{3}{7}X^2+\tfrac{15}{14}X+\tfrac{1}{2}\bigr)f'_{\mathbb Q}(X)=1$); `w475141` ([`776–780`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L782-L786), $|f_k|\le 3$); and `w218187` ([`782–786`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L788-L792), $f_{\mathbb Q}(x)=x(2x^2+3x+2)$, nonzero since $x\ne0$ and $2x^2+3x+2\ne0$). Multiplying by $d>0$ clears the denominators in $\mathrm{ht}(x)$ and $W_f(x)/d$, and `norm_num` simplifies $3-1-\tfrac{1}{8+1}=\tfrac{17}{9}$, giving $\tfrac{17}{9}h_1(x)\le W_f(x)+d\,K_F$. `linarith` at `P.M02276 240` ([line 246](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L246)) combines this with `w046142`; as arithmetic, $\tfrac{17}{9}-\tfrac{7}{4}=\tfrac{5}{36}>0$ and $\tfrac{36}{5}<8$ (without forbidding $m=1$ on $Z$, the upper-bound slope would have been $\tfrac{1}{2}+\tfrac{1}{2}+1=2>\tfrac{17}{9}$).

Finally, `P.M02276 241` ([line 247](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L247)) combines $h(s)\le\sum_{j=0}^3 h_1(T(x,y)_j)$ with four copies of `w918537`, the bound $h_1(y)\le 3h_1(x)+8d$ from `w438168`, and the bound on $h_1(x)$ via `linarith`. As arithmetic, $h(s)\le 16(4h_1(x)+8d)+16d=64h_1(x)+144d\le 512\,W(S)+512\,d\,K_F+9360\,d$, and $512\le 84^2=7056$ while $9360\le 84^3=592704$.

### Combining the two branches and closing the nonzero case

Theorem `w920736` ([`logHeight_le_ack_of_local_conditions`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L250-L282), `P.M02276 244–276`) assumes $S$ is finite, `NondegenerateZeroSum s`, an index $i\in\{0,1,2,3\}$, and that for every $v\notin S$ and every $k$ maximizing $v(s_j)$ over $j$, both $v(s_i/s_k)\ne\exp(-8)$ and, for every $j$, $v(s_j/s_k)=1$ or $v(s_j/s_k)\le\exp(-7)$. It concludes

$$
h(s)\le\mathrm{ack}(13,28)\,W(S)+\mathrm{ack}(13,d+28)\bigl(1+\log|\Delta|\bigr).
$$

Lines `248–254` ([254–260](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L254-L260)) deduce `smallOrderCount s ≤ W(S)` from the second clause (using `w011796`) and convert the first clause into $v(s_i)\ne\exp(-8)\sup_j v(s_j)$ for $v\notin S$ by picking $k$ attaining the maximum on `Fin 4` and multiplying by $v(s_k)\ne0$. The proof then splits on `height_bound_number_field F s p` (`w230105`, [`P.M84640 72–75`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L78-L81)):

* On the ordinary branch (`P.M02276 260`, [line 266](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L266)), substituting `smallOrderCount s ≤ W(S)` finishes immediately.
* On the exceptional branch (`P.M02276 255–259, 261–276`, [lines 261–265](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L261-L265) and [267–282](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L267-L282)), Lean calls `w443447` at index $i$ with $\mathcal A$ given by `w949699` ([`composedConstUniform`](../Edition/P/Consequences/C/ComposedComputableHeightConstants.lean#L35), `P.M89681 29`), applied to `w365714 w602439 E.w160042`. The proof obtains its `LinearDiscriminantPolynomialBound` witness by composing `w701237` ([`explicit_height_conductor_bound`](../Edition/P/Arithmetic/E/EffectiveAbcFromExplicitVanishingBounds.lean#L37-L39), `P.M37779 25–26`), `w110834` ([`linear_disc_poly_bound_of_abc`](../Edition/P/Consequences/C/ComputableAbcConstantsForPolynomials.lean#L21-L23), `P.M52863 15–17`) and `w786419` ([`linear_discriminant_bound_of_corollary`](../Edition/P/Arithmetic/N/NumberFieldHeightAndCurveTransfers.lean#L17), `P.M57434 11`).
  * For the coefficient of $W(S)$, `P.M02276 256–257` ([lines 262–263](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L262-L263)) chains $512\le 8^8\le\mathrm{ack}(13,8)\le\mathrm{ack}(13,28)$ via `w710386` ([`add_mul_pow_le_ack_add_seven`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L38-L40), `P.M46665 33–35`) at $m=6$ and right-monotonicity of `ack`.
  * For the coefficient of $1+\log|\Delta|$, `P.M02276 261–276` ([lines 267–282](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L267-L282)) puts $x_0=\mathrm{ack}(12,d+8)$ (verifying $84\le 8^8\le\mathrm{ack}(12,8)\le x_0$ via `w710386` at $m=5$ and $d\le d+8\le x_0$). In `P.M46665`, [`Le m j x_0 a`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L48-L49) (`P.M46665 43–44`) means $a\le\mathrm{ack}(m+7)^{[j]}(x_0)$, so `Le 5 j x_0` records at most $j$ iterates of $\mathrm{ack}(12)$. Proving a helper for all $e<x_0$ and $n\le x_0$ (`P.M02276 264–270`, then instantiated at $e=3$ and $n=8$ on line `271`), `w205574` ([`graded_map_le_of_low_weight`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L83-L94), `P.M46665 78–89`) together with `w080053` and `Le.of_le_ack` (`v350253`) puts both polynomial-transfer terms at $(e,e,n)$ inside `Le 5 5 x_0` (`265–267`); the `E.explicitTotalBound` (`E.w160042`) term is bounded through its nine-fold tower estimate `E.w397164` and `tower_le_ack_four` (`w956406`) into `Le 5 10 x_0` (`268–269`), so the sum `E.w160042 d (w365714 e e n) + w602439 e e n` lies in `Le 5 11 x_0` (`270`), hence giving `Le 5 11 x_0` for $z=\mathcal A(3,3,d,8)$ (`271–272`). The tactic `w842031` ([`bound_by_arithmetic_rules`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L66-L68), `P.M46665 61–63`) then places $d(84^2 z+84^3)$ in `Le 5 19 x_0` (`273`), and line `274` finishes by $\mathrm{ack}(12)^{[19]}(\mathrm{ack}(12,d+8))=\mathrm{ack}(12)^{[20]}(d+8)\le\mathrm{ack}(13,d+28)$ via `w080053` ([`iterate_ack_le_ack_succ2`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L18-L21), `P.M46665 13–16`).

#### How the Ackermann absorption works

Three helpers in `P.M46665` do the constant bookkeeping above.
Each is traced here from its proof.
The library facts about `ack` that they call stay cited by statement.

**Sums, products and powers.** Lemma `w710386`
([`add_mul_pow_le_ack_add_seven`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L38-L40),
`P.M46665 33–35`) says that $a,b\le x$ give
$a+b$, $ab$ and $a^b$ all at most $\mathrm{ack}(m+7,x)$.
The proof first works at level four
([lines 23–36](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L23-L36)).
There $2\cdot 2^y\le\mathrm{ack}(3,y)$, so $x+x$ fits in
$\mathrm{ack}(3,x)$, $x^2$ fits after one more iterate, and
$a^b\le 2^{xb}$ fits after a third.
Three iterates of $\mathrm{ack}(3)$ are at most
$\mathrm{ack}(4,x+3)$.
Trading right argument for left argument
([lines 13–16](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L13-L16),
by induction on the traded amount) and then raising the left
argument gives $\mathrm{ack}(m+7,x)$.
This is the step that puts $512$ and $84$ below the Ackermann
scale at $m=6$ and $m=5$.

**The graded bound.** The record `Le m j x a`
([lines 48–49](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L48-L49),
`P.M46665 43–44`) means $a$ is at most $j$ iterates of
$\mathrm{ack}(m+7)$ applied to $x$.
One extra iterate absorbs a sum, a product or a power, by the
lemma above ([lines 54–56](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L54-L56)).
It also absorbs a bound at any Ackermann level $\le m+7$, and
unused iterates can be added freely
([lines 57–64](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L57-L64)).
The tactic `w842031`
([lines 66–68](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L66-L68),
`P.M46665 61–63`) repeats the sum, product, power, base ($a\le x$) and monotonicity moves.
Lemma `w205574`
([`graded_map_le_of_low_weight`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L83-L94),
`P.M46665 78–89`) then inducts on the weight $k$.
At weight zero it reads two components of the one-step descent
bound ([lines 70–81](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L70-L81)),
which unfolds each named bound and closes it with the tactic.
At weight $k+1$ it feeds the descent outputs back into the
induction hypothesis and merges the results with maxima and
sums, padding iterate counts to match.
Here $x\ge4$ and $m=0$. Weight $k$ adds $32k+30$ iterates of $\mathrm{ack}(7)$.
[For the transfer terms](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L268-L273), $e<x$, $n\le x$ and $84\le x$. Start at $j=0$ and $k=e$. The next lemma bounds those iterates by $\mathrm{ack}(8,x+32e+30)$.
The arithmetic tactic bounds $x+32e+30$ in four iterates of $\mathrm{ack}(12)$. Since $8\le12$, `Le.of_le_ack` uses one further iterate to give `Le 5 5 x` for each transfer term.

**Iterates collapse to one level.** Lemma `w080053`
([`iterate_ack_le_ack_succ2`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L18-L21),
`P.M46665 13–16`) says $n$ iterates of $\mathrm{ack}(m)$
starting at $b$ stay below $\mathrm{ack}(m+1,b+n)$.
The proof inducts on $n$.
Zero iterates use $b\le\mathrm{ack}(m+1,b)$.
Each further iterate rewrites
$\mathrm{ack}(m+1,b+n+1)$ as $\mathrm{ack}(m)$ applied to
$\mathrm{ack}(m+1,b+n)$, and monotonicity in the right
argument finishes.
This turns the nineteen iterates of $\mathrm{ack}(12)$ above
into the single bound $\mathrm{ack}(13,d+28)$.

After a mixed-exponent theorem `w785177` ([`logHeight_powers_le_ack`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L284-L297), `P.M02276 278–291`) — which assumes a finite prime set $S$, tuples $c,x\in F^4$ and $n\in\mathbb N^4$ with $n_j\ge 7$ for all $j$, $n_i\ne 8$ for at least one $i$, `NondegenerateZeroSum (j ↦ c_j x_j^{n_j})`, and for every $v\notin S$ that $v(c_j)=1$ and $v(x_j)\le 1$ for all $j$ with $v(x_l)=1$ for some $l$, passing that index $i$ to `w920736` to prove $h(j\mapsto c_j x_j^{n_j})\le\mathrm{ack}(13,28)\,W(S)+\mathrm{ack}(13,d+28)(1+\log|\Delta|)$ — the uniform-exponent theorem `w973136` ([`exponent_mul_logHeight_le_ack`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L300-L311), `P.M02276 294–305`) takes $N\in\mathbb N$ with $N\ge 7$ and $N\ne 8$, tuples $c,x\in F^4$, and `NondegenerateZeroSum (j ↦ c_j x_j^N)`. It extracts $c_j\ne0$, writes $x^N=c^{-1}s$ coordinatewise so $N h(x)\le h(c^{-1})+h(s)$, and calls `w920736` with $i=0$, $S=\{v : \exists j,\,v(c_j)\ne 1\}$ (finite by `w900915`, [`finite_setOf_valuation_ne_one`](../Edition/P/Arithmetic/T/TwistedPowerFinitenessReduction.lean#L14-L17), `P.M06116 8–11`), and `v455516` at $t=1$. This yields the desired estimate with $A(d+28)$, exported as `FourNonzeroTermsHeightBound` at [`P.M71664 9`](../Edition/P/Arithmetic/B/BranchConfigurationInputs.lean#L15) (`v211985`, `four_nonzero_terms_height_bound`). At $N=8$ the order test breaks down. This explains the exclusion in this argument without deciding the bound at that exponent.

## The function-field and local inputs

The dichotomy `w230105` ends in an `OctavicParametrization` branch. This section follows the proof one level down, into `P.M07758` ([`FourPointHypothesesAssembly`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L103-L178)). That module combines imported reductions into twelve theorems. What follows is an outline. Each paragraph states what a Lean statement says and which results it is built from. Long proofs are summarized and marked as summaries. Constants appear only where the Lean text has them.

### Where the assembly enters

`ack_bound_holds` (`w964264`) is proved from `w703992` ([`uniform_count_consequences_hold`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L62-L68), `P.M84640 56–62`). Its type `v534810` ([`HeightBoundStatement2`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L45-L48), `P.M03121 40–43`) has the shape of `w230105`. For every number field $F$ and every `NondegenerateZeroSum s`, either $\iota\circ s$ has an octavic parametrization or $h(s)$ is bounded by a multiple of `smallOrderCount s` plus a discriminant term. The proof applies `uniform_count_consequences_of_bounds` ([`P.M59884 23`](../Edition/P/Arithmetic/U/UniformCountConsequencesAssembly.lean#L28)). Its type `UniformCountReduction` ([`P.M03121 120–121`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L125-L126)) has seventeen propositional hypotheses. The tenth is `v028199` ([`ApproximationDichotomy`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L102-L103), `P.M03121 97–98`). For every plane-curve model `IsPlaneCurveModel n c f Φ L x y` over $\mathbb C$, it asserts either a weighted place-count inequality `w133511` ([`PlaceCountInequality`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L70-L73), `P.M03121 65–68`) or an `OctavicParametrization` of the tuple `fourLinearForms c 1 x y` in $\overline L$. Another hypothesis, `w733592` ([`GenericRelationSpecialization`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L106-L107), `P.M03121 101–102`), carries that octavic parametrization back to $\iota\circ s$ over $F$. This is the exceptional branch of `w230105`.

At [`P.M84640 61`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L67), `ApproximationDichotomy` is supplied as `approximation_dichotomy_of_curve_inputs four_polynomial_degree_bound_char_zero low_genus_model_exists function_field_main_theorem`. The first function ([`P.M29548 4665`](../Edition/P/Arithmetic/C/ComplexCurvePlacesAndDiophantineBounds.lean#L4671)) has type `w625959` ([`ReductionImplication`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L124), `P.M03121 119`):

$$
\texttt{CharZeroFourPolynomialDegreeBound}\to\texttt{LowGenusModelExistence}\to\texttt{LowGenusQuadrilateralConclusion}\to\texttt{ApproximationDichotomy}.
$$

So the guide needs three results from `P.M07758`. The other nine theorems feed these three. Separately, `BranchConfigurationInputs` reuses `low_genus_model_exists` and `quadratic_cover_case` at [`P.M71664 11–14`](../Edition/P/Arithmetic/B/BranchConfigurationInputs.lean#L17-L20).

### Valuations, derivations and three kinds of solution

The function-field arguments use the value group `Γ = WithZero (Multiplicative (ℝ ×ₗ ℤ))` ([`P.M67850 7–10`](../Edition/P/Arithmetic/V/ValuationComplexesAndApproximateDerivations.lean#L13-L16)). For $\gamma\ne0$, `size2 γ` is the real component and `secondaryOrder γ` (`w875373`) is **minus** the integer component. Among nonzero values with the same `size2`, a smaller `secondaryOrder` gives a larger value in the lexicographic order. So `secondaryOrder` behaves like an order of vanishing, with the same sign as $\mathrm{ord}_v$ in the guide. A valuation is *geometric* (`w877358`, [`IsGeometricValuation`](../Edition/P/Arithmetic/D/DerivationAtlasStructures.lean#L16), `P.M20165 10`) when every `size2` is $0$ and constants have `secondaryOrder` $0$.

For $u\in F^4$ and a valuation $w$, write $M_w(u)$ for `n746359` ([`maxCoordValuation`](../Edition/P/Arithmetic/S/SeventhPowerDifferentialInvariants.lean#L35), `P.M57097 28`), the supremum of $w(u_i)$ over $i\in\{0,1,2,3\}$. The quantity `v121985` ([`normalizedCoordOrder`](../Edition/P/Arithmetic/F/FourTermValuationAndSymbolConditions.lean#L81), `P.M22735 72`) is `secondaryOrder (w (u i)) − secondaryOrder (M_w(u))`. When all four coordinates are nonzero, at a geometric place this is $\mathrm{ord}(u_i)-\min_j\mathrm{ord}(u_j)\ge0$. It is the function-field version of the guide's $m_j$. The predicate [`AtNormalizedPlaces K u P`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L22) (`P.M60413 17`) requires `P i (normalizedCoordOrder v u i)` at every geometric $v$ that has an element of `secondaryOrder` $1$. The recurring hypothesis is `AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e)`. This is the analogue of “every $m_j$ is zero or at least seven”.

Two more structures recur:

* `v090508` ([`IsApproximateDerivation2 p w δ`](../Edition/P/Arithmetic/V/ValuationComplexesAndApproximateDerivations.lean#L20-L23), `P.M67850 14–17`). The defects of additivity and of the Leibniz rule for $\delta$ are at most $w(p)$ times the natural size, and $w(\delta p-p)\le w(p)^2$.
* `v895175` ([`DirectionalValuationSystem`](../Edition/P/Arithmetic/V/ValuationComplexesAndApproximateDerivations.lean#L25-L42), `P.M67850 19–36`). It has a “projected” valuation $w_0$ with all `secondaryOrder`s zero and $w_0(p)<1$, plus a family $w_d$ indexed by a type `Dir` with the same `size2` as $w_0$. For each $g$, only finitely many $d$ give $w_d(g)$ a nonzero `secondaryOrder`, and these orders sum to zero (field `sum`). It also carries approximate derivations $\delta_0,\delta_d$ and a compatibility bound `compat` with the derivation $D$.

Three different structures are named `NondegenerateSolution`. They must be kept apart:

| Namespace | Equation | Extra conditions |
| --- | --- | --- |
| `DiophantineExamples` (`w897359`, [`P.M22735 30–34`](../Edition/P/Arithmetic/F/FourTermValuationAndSymbolConditions.lean#L35-L39)) | $\sum_i u_i=0$ | $u_i\ne0$, $u_i+u_j\ne0$ for $i\ne j$, some $D(u_i/u_j)\ne0$ |
| `ValuationComplexes` ([`P.M57097 9–13`](../Edition/P/Arithmetic/S/SeventhPowerDifferentialInvariants.lean#L15-L19)) | $\sum_i a_i^7=0$ | $a_i\ne0$, $a_i^7+a_j^7\ne0$ for $i\ne j$, some bracket $\ne0$ |
| `OcticBounds` ([`P.M58569 10–14`](../Edition/P/Arithmetic/O/OcticPairingAndValuationBounds.lean#L16-L20)) | $a_0^8+a_3^8=a_1^8+a_2^8$ | $a_i\ne0$, $a_0^8\ne a_1^8$, $a_0^8\ne a_2^8$, $a_0^8+a_3^8\ne0$, $B_{ij}\ne0$ for **every** $i\ne j$ |

Here the bracket is `v132842` ([`derivativeBracket D a i j`](../Edition/P/Arithmetic/S/SeventhPowerDifferentialInvariants.lean#L21), `P.M57097 15`), $B_{ij}=a_iD(a_j)-a_jD(a_i)$.

### The three statements used downstream

**A polynomial degree bound.** The statement [`CharZeroFourPolynomialDegreeBound`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L12-L17) (`P.M60413 7–12`) asserts `FourPolynomialDegreeBound k` for every field $k$ of characteristic zero. That bound reads as follows. Take $u_0,\dots,u_3\in k[X]$, $m\in k[X]$ and $d,r\in\mathbb N$. Suppose:

* $\sum u_i=0$, every $u_i\ne0$, and $u_i+u_j\ne0$ for $i\ne j$;
* no irreducible polynomial divides all $u_i$;
* $d>0$ and some $\deg u_i=d$;
* each $u_i$ has degree $d$, or degree below $d$ with $\deg u_i+7\le d+r$;
* $m\ne0$, and $\pi\mid u_i$ with $\pi$ irreducible implies $\pi^7\mid u_im$.

Then $14\le\deg m+r$. Theorem `four_polynomial_degree_bound_char_zero` ([`P.M07758 136–137`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L141-L142)) proves it in two steps. First, `w035431` ([`PadicClosureReduction`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L156), `P.M60413 151`) gives the bound over `PadicAlgCl 2`. Its inputs are an existence result for valuation complexes on rational function fields, the square-basis existence `ratfunc_square_basis_existence`, and `LocalAndDirectionalHypotheses` (below). Second, [`PadicToCharZeroDegreeReduction`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L157) (`P.M60413 152`) transfers the bound to every field of characteristic zero.

**`w040873` (`LowGenusModelExistence`).** The statement ([`P.M85346 43–44`](../Edition/P/Arithmetic/C/CubicTransferAndDiagonalCurveReductions.lean#L49-L50)) concerns a function field $L$ of a curve over a characteristic-zero field $k$, in the sense of [`IsCurveFunctionField`](../Edition/P/Arithmetic/C/CubicTransferAndDiagonalCurveReductions.lean#L15-L16). Suppose $L$ has `genus2 k L ≤ 1` and a point in `points2 k L`. Then $L=k(t)$ for some $t$, or $L$ has a model $y^2=f(t)$ with $f$ squarefree of degree $3$ ([`HasSimpleOrCubicModel`](../Edition/P/Arithmetic/C/CubicTransferAndDiagonalCurveReductions.lean#L47-L48)). Theorem `low_genus_model_exists` ([`P.M07758 108–110`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L113-L115)) proves it by applying `w746519` ([`LowGenusModelOfDimensionAndGenus`](../Edition/P/Arithmetic/C/CubicTransferAndDiagonalCurveReductions.lean#L101), `P.M85346 95`) to two inputs:

* the pole-space formula `v209832` ([`EventualPoleSpaceDimension`](../Edition/P/Arithmetic/C/CubicTransferAndDiagonalCurveReductions.lean#L30-L33), `P.M85346 24–27`): for $n$ large, $\dim V_n+g=n\,[L:k(t)]+1$, where $V_n$ is the space of functions with poles bounded by $n$ times the poles of $t$;
* the hyperelliptic formula `w113691` ([`QuadraticModelGenusFormula`](../Edition/P/Arithmetic/C/CubicTransferAndDiagonalCurveReductions.lean#L28-L29), `P.M85346 22–23`): $g=\lfloor(\deg f-1)/2\rfloor$ for a `QuadraticPolynomialModel` $y^2=f(t)$ with $f$ squarefree and $\deg f>0$.

Theorem `quadratic_cover_case` ([`P.M07758 103–106`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L108-L111)) derives the hyperelliptic formula from the second component of [`HyperellipticGenusFormula`](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L66-L67) (`P.M52362 60–61`).

**`LowGenusQuadrilateralConclusion`** ([`P.M29179 8–10`](../Edition/P/Arithmetic/Q/QuadrilateralProofDependencies.lean#L14-L17)). Let $L/\mathbb C$ be a curve function field of genus at most $1$. Let $u\in L^4$ satisfy $\sum u_i=0$, $u_i\ne0$, $u_i+u_j\ne0$ for $i\ne j$, and have some transcendental ratio $u_i/u_j$. If `AtNormalizedPlaces ℂ u (fun _ e => e = 0 ∨ 7 ≤ e)` holds, then the image of $u$ in $\overline L$ satisfies `OctavicParametrization`. This is the function-field analogue of the guide's exceptional locus.

Theorem `function_field_main_theorem` ([`P.M07758 165–171`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L170-L176)) applies `quadrilateral_reduction_of_curve_inputs`. That theorem has type [`ReductionImpliesQuadrilateral`](../Edition/P/Arithmetic/Q/QuadrilateralProofDependencies.lean#L109-L111) (`P.M29179 70`). Its six inputs are `LowGenusModelExistence`, `CharZeroFourPolynomialDegreeBound`, a 2-adic transfer statement [`TwoAdicTransferWithCommonCondition`](../Edition/P/Arithmetic/Q/QuadrilateralProofDependencies.lean#L55-L56), [`VanishingOrdersZeroOrEight`](../Edition/P/Arithmetic/Q/QuadrilateralProofDependencies.lean#L50-L52), `v748001` ([`CurveFunctionFieldLift`](../Edition/P/Arithmetic/Q/QuadrilateralProofDependencies.lean#L92-L97), `P.M29179 59–63`) and `LowGenusFermatClassification`. In order:

* `VanishingOrdersZeroOrEight` (`P.M29179 36–37`) applies to a `DiophantineExamples.NondegenerateSolution` in a curve function field with `RegularDerivationWithConstantKernel D` and compatible place lifts. It upgrades normalized orders in $\{0\}\cup[7,\infty)$ to orders in $\{0,8\}$.
* `CurveFunctionFieldLift` starts with a curve function field $F/K$ over an algebraically closed field of characteristic zero, `RegularDerivationWithConstantKernel D`, and a geometric valuation $v$ with some nonzero secondary order. Assume every $u_i$ is nonzero, $u_0=1$, and $8$ divides every normalized order. It gives a $K$-embedding $j:F\to L$ into a curve function field of genus at most one with $a_i^8=j(u_i)$. It also gives a point $O$ of $L$ with $j(g)\in O$ exactly when $v(g)\le1$.

*Summary of the proof* ([`P.M61462 837–869`](../Edition/P/Arithmetic/Q/QuadrilateralCurveReduction.lean#L843-L875)). `LowGenusModelExistence` splits the argument into two cases.

1. **$L=\mathbb C(t)$** ([lines 846–851](../Edition/P/Arithmetic/Q/QuadrilateralCurveReduction.lean#L846-L851)). The proof clears denominators to get a primitive polynomial tuple. It turns the order hypothesis into polynomial degree constraints. Then `CharZeroFourPolynomialDegreeBound` gives `False`.
2. **A cubic model** ([lines 852–875](../Edition/P/Arithmetic/Q/QuadrilateralCurveReduction.lean#L852-L875)). The proof chooses a ring isomorphism $\mathbb C\simeq$ `PadicAlgCl 2`. The 2-adic transfer embeds $L$ into a field $F$ with a derivation $D$. The image of $u$ there is a `NondegenerateSolution`, and the order condition carries over. `VanishingOrdersZeroOrEight` gives orders $0$ or $8$. Next, `CurveFunctionFieldLift` gives eighth roots in a genus-$\le1$ field. `LowGenusFermatClassification` yields the parametrization, which the proof then descends to the image of $u$ in $\overline L$.

The remaining inputs are `four_point_hypotheses_hold`, `empty_index_and_auxiliary_bounds`, the atlas theorems, and `low_genus_fermat_classification`. They enter the second case through these slots.

### Local and directional estimates

The two propositions `Loc` and `LocalAndDirectionalHypotheses` concern solutions in `DiophantineExamples`. The second includes the first and adds estimates for directional valuations. Two definitions specify which data the estimates apply to.

* [`Val P`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L46-L48) (`P.M60413 41–43`) quantifies $P$ over algebraically closed $K$ of characteristic zero, nondegenerate $u$, a valuation $w$ with $w(2)<1$, an approximate derivation $\delta$ and a quadratic correction $q$.
* [`ForallCorrectedSquareSteps`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L49-L52) quantifies over a `DirectionalValuationSystem` admitting a derivative control parameter. It requires a quadratic correction at the projected valuation and one in every direction.

The central quantities ([`P.M22735 36–38`](../Edition/P/Arithmetic/F/FourTermValuationAndSymbolConditions.lean#L41-L43)) are built from $\lambda(g)=D(g)/g$ (`logDeriv2`):

$$
\mathrm{pp}_{ij}=\frac{w\bigl(u_iu_j\,\lambda(u_i/u_j)^7\bigr)}{M_w(u)^2},\qquad
\texttt{pairValuationSup}=\sup_{i,j}\mathrm{pp}_{ij},\qquad
\texttt{pairValuationMax}=\max(\mathrm{pp}_{01},\mathrm{pp}_{23}).
$$

These are `f670928` and `o153732` in the archive. As arithmetic (not a Lean statement), $u_iu_j\lambda(u_i/u_j)=-B_{ij}(u)$, so $\mathrm{pp}_{ij}=w\bigl(B_{ij}^7/(u_iu_j)^6\bigr)/M_w^2$. A strict gap `pairValuationMax < pairValuationSup` says that the pairing $\{0,1\},\{2,3\}$ is not the dominant one. `HasSubmaximalPairing` asks for such a gap after applying `permutePairing`, which either fixes the tuple or swaps index $1$ with $2$ or $3$. The radius `w492462` ([`pairingGrowth`](../Edition/P/Arithmetic/F/FourTermValuationAndSymbolConditions.lean#L52-L54), `P.M22735 47–49`) is defined by cases:

* if some pairing has a gap, it is the explicit maximum `localValuationBound` of powers of `pairValuationSup`, `pairValuationMax`, `pairMaxRatio` and a symbol size, evaluated at the permuted tuple;
* otherwise it is a $14$th power of a maximum.

Here `v081207` ([`pairMaxRatio`](../Edition/P/Arithmetic/S/SeventhPowerDifferentialInvariants.lean#L38), `P.M57097 31`) is $\min\bigl(\max(w(a_0),w(a_1)),\max(w(a_2),w(a_3))\bigr)/M_w$.

**`Loc`** ([`P.M60413 142`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L147)) is the conjunction of six statements:

1. `LocalSymbolBounds`: existence of quadratic corrections, $w(2)$-bounds on a quadratic symbol, bounds on two weighted symbol sums, and a directional comparison of quadratic symbols.
2. `RadiusProperties` ([`P.M60413 70–71`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L75-L76)): `pairingGrowth` is nonzero and invariant under all permutations of $u$, and under a strict gap it equals `localValuationBound`.
3. `RadiusDimInvariant`: `size2` of the radius is the same for every $w_d$ as for $w_0$.
4. `AdmissibleValueEstimates`.
5. `AdmissibleValueDifferenceBound`. Items 4 and 5 bound `nu2` of admissible auxiliary values by the radius, or differences of them by $w(2)^{49}$ times the radius.
6. `StrictPairingGapEstimates` ([`P.M60413 79–83`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L84-L88)). Under a strict gap and `AuxiliaryValuesBelowRadius`, it gives, among other strict inequalities, `pairingGrowth` in closed form: $(\texttt{pairMaxRatio}\cdot\texttt{pairValuationSup})^{14}$ outside `LocalConfiguration`, and $(\cdots)^6\,\texttt{symbolOrMinorSize}^8$ inside it.

The hypothesis `AuxiliaryValuesBelowRadius` ([`P.M22735 55`](../Edition/P/Arithmetic/F/FourTermValuationAndSymbolConditions.lean#L62-L63)) requires that `nu2` of every admissible auxiliary value of every permutation of $u$ is strictly below `pairingGrowth`.

Theorem `four_term_local_estimates : Loc` ([`P.M07758 122–125`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L127-L130)) builds `LocalSymbolBounds` from four results, then `RadiusProperties` from it. It feeds both to four reductions for items 3–6. Items 3 and 4 use `translation_selection` and `admissible_estimates_reduction`. Item 5 also uses item 4, passed to `error_comparison_of_three_hypotheses`. Item 6 follows from `strict_pairing_gap_reduction_holds`. This `translation_selection` is the one in `LexicographicValuationCaseAssembly`, of type `RadiusDimInvarianceReduction`. It is not the `OcticBounds` theorem of the same name used below.

**`LocalAndDirectionalHypotheses`** ([`P.M60413 143`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L148)) is `Loc` together with nine further statements:

* Four `Sub…` case statements. Each concludes `Sub u S`: the directional radius orders `secondaryOrder (pairingGrowth (w_d))` are bounded by a finitely supported $f:\mathrm{Dir}\to\mathbb Z$ with $\sum_d f(d)\le0$ ([`P.M60413 26–28`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L31-L33)).
* `SubForCorrectedSteps`, the unconditional `Sub`.
* `DirectionalOrderNonnegativity`.
* `RadiusOrderLowerBound`. With integer parameters $n,e,a$ describing a place, it gives $98n-14\max(7e-a,0)\le$ `secondaryOrder` of the radius.
* `AuxiliaryOrderAndSevenDivisibility`. Auxiliary values have nonnegative order, and order $0$ forces $7$ to divide every normalized order.
* `ComparisonSetRepresentations`. Suppose two valuations have the same unit ball on a bounded Laurent-product set. Then the radius, and each auxiliary value, is attained for both valuations at one common element of that set.

In `four_point_hypotheses_hold` ([`P.M07758 127–130`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L132-L135)), `SubForCorrectedSteps` comes from `sub_from_pairing_cases_holds` ([`P.M20444 73–99`](../Edition/P/Arithmetic/P/PairingCaseAssembly.lean#L79-L105)). It splits into four cases:

1. If `AuxiliaryValuesBelowRadius` fails, use the unbounded-keys case.
2. If some pairing has a gap, permute it to $\{0,1\},\{2,3\}$. The permutation invariance from `RadiusProperties` keeps the radius orders. Then use the strict-gap case.
3. Otherwise, if all pair sums have valuation below $M_{w_0}$, use the small-pair-sums case.
4. Otherwise, use the maximal-pair-sum case.

**`empty_index_and_auxiliary_bounds : EmptyIndexAndAuxiliaryBounds`** ([`P.M07758 132–134`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L137-L139)). The statement ([`P.M90886 67–68`](../Edition/P/Arithmetic/D/DyadicResidueGapAndFourthPowerReductions.lean#L72-L73)) says the following for every square-step graph $C$ of directional systems over a solution with orders $0$ or $\ge7$:

* all vertices share one radius value, every directional radius order is $0$, and the active index set is empty;
* every auxiliary value at every $w_{x,d}$ is at most $w_{x,d}(2)^{49}$ times the radius.

The proof of `empty_index_and_bounds_reduction` ([`P.M78037 9–32`](../Edition/P/Arithmetic/E/EmptyIndexAndBoundsAssembly.lean#L14-L37)) runs in three steps:

1. `UniformGraphDichotomy` (`DiophantineExamples` version, [`P.M60413 128–129`](../Edition/P/Arithmetic/F/FourPolynomialDegreeAndPlaceReductions.lean#L133-L134)) gives a uniform active set $I$. It also gives one of two alternatives: $7$ divides all normalized orders, or the auxiliary bound holds.
2. If $I\ne\emptyset$, the active-pair statement makes $I$ either all of $\{0,1,2,3\}$ or a pair with a strict gap. The full-index and pair-index exclusions rule out both, so $I=\emptyset$.
3. The divisibility alternative is ruled out by the two empty-index exclusions applied to the exponents $(7,7,7,7)$. Lean checks that these are `AdmissibleOddExponents`: $\sum1/7<2$ and $1/7+1/7+1/7<1$. So the auxiliary bound remains.

### The octic chain and `LowGenusFermatClassification`

**The statement** ([`P.M72668 6–8`](../Edition/P/Arithmetic/O/OcticFermatGenusOneClassification.lean#L12-L14)). Let $L/\mathbb C$ be a curve function field of genus at most $1$. Let $a\in L^4$ satisfy $a_0^8+a_3^8=a_1^8+a_2^8$, and suppose $a$ is not a constant vector times one function. Then one of four things holds: $a_0^8=a_1^8$; $a_0^8=a_2^8$; $a_0^8+a_3^8=0$; or $(a_0^8,-a_1^8,-a_2^8,a_3^8)$ satisfies `OctavicParametrization`. In this namespace `signedEighthPowers a` is that tuple ([`P.M19956 100`](../Edition/P/Arithmetic/L/LocalRealizabilityConditions.lean#L106)).

**Assembly.** Theorem `low_genus_fermat_classification` ([`P.M07758 154–162`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L159-L167)) applies `cone_classification`. That theorem has type [`FermatClassificationReduction`](../Edition/P/Arithmetic/O/OcticFermatGenusOneClassification.lean#L16) (`P.M72668 10`). Its five inputs are:

1. `LowGenusModelExistence`;
2. a 2-adic transfer statement `TwoAdicDerivationAndComplexExistence`;
3. `wronskian_criterion2`. Assume `RegularDerivationWithConstantKernel D` in characteristic zero and a weighted octic relation $\sum c_ia_i^8=0$. Suppose every $c_i$ and $a_i$ is nonzero, every sum of two distinct terms is nonzero and some bracket is nonzero. Then $B_{ij}\ne0$ whenever $i\ne j$, pair maxima are balanced, and at each geometric place $u$ some $g$ with $u(g)\le1$ has $u(Dg)=1$.
4. `rational_field_derivation_exists`;
5. `w325710` ([`PairingCriterionOfMatchedBasic`](../Edition/P/Arithmetic/D/DiagonalOcticFinitenessReductions.lean#L21), `P.M88889 15`). For every `OcticBounds.NondegenerateSolution` in a curve function field over an algebraically closed ultrametric normed field $K$ of characteristic zero with $\|2\|=1/2$, a regular derivation with constant kernel and an existing complex, it gives `OctavicParametrization (signedEighthPowers a)`.

Input 5 is built by `paired_quadratics_of_local_inputs` ([`P.M88889 50–53`](../Edition/P/Arithmetic/D/DiagonalOcticFinitenessReductions.lean#L56-L59)) from `combined_stage_bounds` and further inputs.

*Summary of `cone_classification`* ([`P.M67929 170–217`](../Edition/P/Arithmetic/F/FunctionFieldOcticClassification.lean#L176-L223)). The proof assumes that all four conclusions fail.

* If $L=\mathbb C(t)$, `rational_field_derivation_exists` gives a geometric place where $u(g)\le1$ implies $u(Dg)<1$. The Wronskian input produces a $g$ with $u(g)\le1$ and $u(Dg)=1$, which is a contradiction.
* If $L$ has a cubic model, the proof uses a ring isomorphism $\mathbb C\simeq$ `PadicAlgCl 2` (`w808991`) to pass to the 2-adic setting. It checks $\|2\|=1/2$ and applies `PairingCriterionOfMatchedBasic`. It then pulls the eighth roots back as constant multiples of the $a_i$.

**`combined_stage_bounds : UniformGraphDichotomy ∧ FlatMinorScaleBound`** ([`P.M07758 143–150`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L148-L155)). Here both are the `OcticBounds` versions. Both quantify by [`ForallStepGraphs`](../Edition/P/Arithmetic/O/OcticFourTermFinitenessAssembly.lean#L114-L118) (`P.M60787 108–112`) over the following data:

* an `OcticBounds.NondegenerateSolution` $a$ with balanced pair maxima;
* $\zeta=\iota(z)$ with $z^8=-1$;
* a complex $C$ satisfying `Core C`, whose vertices $x$ carry directional systems $S_x$. Its underlying set $B$ contains the coordinates, the pairwise sums and differences of eighth powers, and the derivative brackets (`octicBaseSet D a ⊆ B`).

The two statements say:

* [`UniformGraphDichotomy`](../Edition/P/Arithmetic/O/OcticFourTermFinitenessAssembly.lean#L121-L123) (`P.M60787 115–117`). There is a single $X\ne0$ for which one of two alternatives holds. Either every $w_{x,d}$ satisfies `IsSelectionBound` with $X$, or there are $i,L$ such that every vertex is `Flat` at $X$ after reordering by $i$ and satisfies `HasCommonMinorBoundAndLamApprox … L`.
* [`FlatMinorScaleBound`](../Edition/P/Arithmetic/O/OcticFourTermFinitenessAssembly.lean#L124-L125) (`P.M60787 118–119`). For any $X,i,L$ satisfying the flat and `HasCommonMinorBoundAndLamApprox` conditions at every vertex, $w_{x,0}(2)\,L^2\le X$ at each vertex.

*Assembly.* Let $r$ be `dyadic_octic_approximation_bounds`. Its type `v667774` ([`DyadicOcticApproximationBounds`](../Edition/P/Arithmetic/O/OcticFourTermFinitenessAssembly.lean#L43-L49), `P.M60787 37–43`) bounds, for $w(2)<1$ and approximate $\delta$,

$$
w\Bigl(4\bigl(a_0^7\delta a_0+a_3^7\delta a_3-a_1^7\delta a_1-a_2^7\delta a_2\bigr)+\tfrac12\bigl(a_0^4+a_3^4-a_1^4-a_2^4\bigr)^2\Bigr)\le w(2)\,M_w(a)^8
$$

on the octic relation. It also bounds a companion expression for $B$ near $1$.

From $r$, the proof derives the choice statement $c$ and the selection nondegeneracy $t$. `top_level_reduction` ([`P.M39827 610`](../Edition/P/Arithmetic/O/OcticComplexMaximumReduction.lean#L616)) then combines $t$ with five inputs to get `CoreAttainsTopLevel`:

* `UniformTopDimension`;
* `TopDominanceRigidity`;
* `BoundaryValuationNonneg`;
* `BoxIntegrality`;
* `EquivalentValuationsAgree`.

The first component comes from `block_propagation_reduction` ([`P.M54612 1187`](../Edition/P/Arithmetic/O/OcticBlockValuationPropagation.lean#L1192)). It adds `SegmentOutputsTransfer`, `FullTransfersToFlat`, `NonFullDichotomy` and `CrossPairApproximationBound`. The second comes from `flat_block_iteration_reduction` ([`P.M20191 1790`](../Edition/P/Arithmetic/O/OcticFlatBlockDescent.lean#L1795)). Its type [`SubmoduleIterationReduction`](../Edition/P/Arithmetic/O/OcticLocalReductionAssembly.lean#L11) (`P.M04114 6`) needs, besides the common inputs, only flat approximation bounds, swap invariance and the contracted-flat case. In particular it does not need the `DirectionalValuationBounds` and `QuadrilateralBound` hypotheses of the older `FlatLowerBoundReduction` ([`P.M60787 133`](../Edition/P/Arithmetic/O/OcticFourTermFinitenessAssembly.lean#L139)). Most of these inputs carry the prefix `Hypotheses2` ([`P.M60787 129`](../Edition/P/Arithmetic/O/OcticFourTermFinitenessAssembly.lean#L135)), meaning “assuming $r$, the choice statement and selection nondegeneracy”.

#### The octic valuation quantities

Fix a valuation $w$, an approximate derivation $\delta$ and $M=M_w(a)$. The following come from `ValuationComplexes` ([`P.M57097 15–32`](../Edition/P/Arithmetic/S/SeventhPowerDifferentialInvariants.lean#L21-L39)) and are shared with `OcticBounds`:

* `f670928` `normalizedBracketSup` $=\sup_{i,j}w(B_{ij})/M^2$.
* `o153732` `normalizedBracketPairMax` $=\max\bigl(w(B_{01}),w(B_{23})\bigr)/M^2$.
* `v015178` `deletedRowDerivativeMinor D a b k` is the $3\times3$ determinant with rows $(a_i,\,D a_i,\,b_i)$ for $i\ne k$, in increasing order.

The following come from `OcticBounds` ([`P.M58569 16–61`](../Edition/P/Arithmetic/O/OcticPairingAndValuationBounds.lean#L22-L67)):

* `m768693` [`scaledDeletedRowMinor`](../Edition/P/Arithmetic/O/OcticPairingAndValuationBounds.lean#L32) $k=4\cdot$ `deletedRowDerivativeMinor D a (δ∘a) k`, and `normalizedCubicMinor` $k$ is its valuation over $M^3$.
* `e721402` `firstPairMaxRatio` $=\max(w(a_0),w(a_1))/M$.
* `o097893` `normalizedOcticDifference` $=w(a_0^8-a_1^8)/M^8$.
* `LocalConfiguration` means `normalizedOcticDifference` $<w(4)\,\texttt{pairMaxRatio}^8$.
* `w022940` `IsAdmissibleBlock` is a two-branch test on `firstPairMaxRatio < 1`. It compares the bracket and cubic minors with `normalizedBracketSup`.
* `primaryBoundSquared` takes a maximum of the bracket product squared, `octicPairingBoundTerm` and a conditional squared symbol value. When this maximum is at or below the threshold in `secondaryBound`, the latter uses the bracket product. Above the threshold it uses `chartBoundSup`.
* `v157470` `selectedColumn a ζ (i,s)` applies one of three reorderings, $a$, $(a_0,a_2,a_1,a_3)$ or $(a_0,\zeta a_3,a_2,\zeta a_1)$, and swaps the pairs when $s$ is true. As arithmetic, because $\zeta^8=-1$, each reordering again satisfies an octic relation of the same shape. So the three reorderings put each of the three pairings of the indices into positions $\{0,1\}$.
* `selectedPrimaryBoundSquared` and `v676901` `selectedSecondaryBound` evaluate those bounds at a chosen admissible column (`h.choose`). Failing that, they use a column with `firstPairMaxRatio < 1`, and otherwise a fallback.
* `v426013` `IsSelectionBound X` means that no column is admissible, the selected primary bound equals $X^2$, and the secondary bound is at most $w(2)X$.

The `GaussNorm` modules define two further quantities:

* `o153732` [`unitBallNu`](../Edition/P/Arithmetic/V/ValuationUnitBallAndCoefficientBounds.lean#L17) (`P.M51151 12`) restricts [`nu2 K t`](../Edition/P/Arithmetic/A/AttainedGaussNormCalculus.lean#L30) (`P.M86628 24`) to its unit ball. The class [`HasAttainedConstantBound`](../Edition/P/Arithmetic/A/AttainedGaussNormCalculus.lean#L16-L17) provides, for each $g$, a constant $c$ with $w(g)\le w(c)$ for all Gauss valuations centred at $t$, with equality for one. Then `nu2 K t g` is $\|c\|$ for the chosen $c$.
* `m768693` [`weightedLogDerivMinor`](../Edition/P/Arithmetic/L/LogarithmicDerivativeCrossTerms.lean#L22-L23) (`P.M03130 16–17`) is $a_0a_1a_2a_3\cdot4\Delta$. Here $\Delta$ is one of $\Delta(2,3;1,3)$, $\Delta(2,3;0,3)$, $\Delta(0,1;1,3)$ or $\Delta(0,2;1,2)$, with $\Delta(i,j;k,l)=(\mu_i-\mu_j)(\lambda_k-\lambda_l)-(\mu_k-\mu_l)(\lambda_i-\lambda_j)$, $\mu=\delta(a)/a$ and $\lambda=D(a)/a$.

This section does not trace where these two `GaussNorm` quantities are used. The archive reuses the spelling `o153732` (and `f670928`, `m768693`) for unrelated names in different modules. The archive codes above are module-local.

#### The main estimate modules

Each main theorem below is `Hypotheses2 P` for the stated $P$, except the first. The case splits are read from the final proof terms; the thousands of supporting lines are not summarized.

| Module | Main theorem and statement | Case structure of the final proof |
| --- | --- | --- |
| `P.M44014` OcticSingularRootValuationEstimates | [`translation_selection`](../Edition/P/Arithmetic/O/OcticSingularRootValuationEstimates.lean#L6608-L6609) (`6602–6603`): `TranslationGivesSelection`. Assuming $r$ and the choice statement, the selected primary bound is nonzero at $w_0$ and every $w_d$ with equal `size2`, and admissibility at $w_0$ transfers to $w_d$ | [`translation_selection_of_cases`](../Edition/P/Arithmetic/O/OcticSingularRootValuationEstimates.lean#L964) (`958`) uses three file-local statements. First, the same column is admissible at $w_0$ and $w_d$ and satisfies `normalizedOcticDifference` $<$ `firstPairMaxRatio`$^8$ at $w_d$. The lemma equates the `size2` of `primaryBoundSquared` at that column for both valuations ([`577–583`](../Edition/P/Arithmetic/O/OcticSingularRootValuationEstimates.lean#L583-L589)). Second, none at $w_0$ but one at $w_d$ ([`653–658`](../Edition/P/Arithmetic/O/OcticSingularRootValuationEstimates.lean#L659-L664)). Third, none at either, with `firstPairMaxRatio < 1` for some column at $w_d$ only ([`916–923`](../Edition/P/Arithmetic/O/OcticSingularRootValuationEstimates.lean#L922-L929)). Each gives equal `size2`. When such a column also exists at $w_0$, [`threshold_case_of_valuation_case`](../Edition/P/Arithmetic/O/OcticSingularRootValuationEstimates.lean#L931-L962) (`925–956`) handles it directly. The local names `ContractedFlatCase` and `DirectionalValuationBounds` shadow different global definitions |
| `P.M51276` OcticUniqueSingularRootValuationEstimates | [`main_frame_reduction`](../Edition/P/Arithmetic/O/OcticUniqueSingularRootValuationEstimates.lean#L12964-L12985) (`12958–12979`): `SegmentOutputsTransfer`. If `Top` holds and `IsSelectionBound X` holds at $w_0$, then it holds at every $w_d$ | The proof first shows that for all $d$: no column has `firstPairMaxRatio < 1` at $w_d$, no block is admissible at $w_d$, and $X^2\le$ `normalizedBracketSup`$(w_d)^4$. It splits on whether every $w_0(a_i-a_j)<M_{w_0}$. Then `segment_outputs_of_top_no_admissible_block` concludes |
| `P.M72043` OcticTopDominanceFrameReduction | [`TopDominanceFrameReduction`](../Edition/P/Arithmetic/O/OcticTopDominanceFrameReduction.lean#L7651-L7670) (`7645–7664`): `TopDominanceRigidity`. Assume `IsGlobalPrimaryBound S a ζ X`. If $w_0(2)X<$ the secondary bound at $w_0$ and no $w_d$ exceeds it, then there is no nonconstant reduction and all secondary bounds are equal | A witness lemma ([`7617–7641`](../Edition/P/Arithmetic/O/OcticTopDominanceFrameReduction.lean#L7623-L7647)) gives $g$ and $k>0$ with $w_0(g)M^k$ equal to the secondary bound and $w_d(g)M_d^k\le\max(\cdot,w_0(2)X)$. It splits on whether a block is admissible at $w_0$, then on the primary threshold or on `firstPairMaxRatio < 1`. Then `secondaryOrder`$(w_0(2)X)=0$ |
| `P.M35371` NonFullFrameValuationReduction | [`frame_reduction_non_full_dichotomy`](../Edition/P/Arithmetic/N/NonFullFrameValuationReduction.lean#L8807-L8824) (`8802–8819`): `NonFullDichotomy` ([`P.M60787 75–79`](../Edition/P/Arithmetic/O/OcticFourTermFinitenessAssembly.lean#L81-L85)) | A linear chain of steps. The one split ([`8810–8812`](../Edition/P/Arithmetic/N/NonFullFrameValuationReduction.lean#L8815-L8817)) is strict inequality versus equality in `normalizedOcticDifference` $\le w_0(4)\,$`firstPairMaxRatio`$^8$ for the selected column |
| `P.M80847` UniformTopDimensionFrameReduction | [`frame_reduction_uniform_top_dimension`](../Edition/P/Arithmetic/U/UniformTopDimensionFrameReduction.lean#L9839-L9903) (`9833–9897`): `UniformTopDimension`. `size2` of $\max(\text{secondary bound},\,w_0(2)X)$ is the same at every $w_d$ as at $w_0$ | The proof asks whether some block is admissible at $w_0$. If one is, it splits on [`SmallPrimaryBound`](../Edition/P/Arithmetic/U/UniformTopDimensionFrameReduction.lean#L236-L238) (`230–232`, primary $\le(w(2)(\texttt{firstPairMaxRatio}\cdot\texttt{normalizedBracketSup})^2)^2$) at $w_0$ and at $w_d$, giving four subcases. If none is, it splits on admissibility at $w_d$, then on `firstPairMaxRatio < 1` at $w_0$ and at $w_d$ |

`OcticPairingAndValuationBounds` and `SeventhPowerDifferentialInvariants` contain only definitions.

### The 2-adic chart inputs

The atlas theorems work for any prime $p$. They use a field $F$ over $K=$ `PadicAlgCl p` and a $K$-derivation $D$.

* `w961102` `toChartAtlas : importedCharts` ([`P.M07758 112`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L117); statement [`P.M85346 57–58`](../Edition/P/Arithmetic/C/CubicTransferAndDiagonalCurveReductions.lean#L63-L64)). Take an approximate logarithm and an integral annulus presentation $(z,c,\eta,\Phi)$ with $Dz\ne0$. Then there is an admissible transformation that is adapted to $\eta$, together with a coprime rational unit factorization. The theorem comes from `chart_construction_of_path_approximation` applied to three p-adic inputs.
* `small_alpha_local_case` and `large_alpha_local_case` ([`P.M07758 114–116`](../Edition/P/Arithmetic/F/FourPointHypothesesAssembly.lean#L119-L121)). Both take an approximate logarithm `isApproxLog p l` and a normalized model $y^2+\alpha xy+y=x^3$ (`w624042`, [`P.M20165 43–47`](../Edition/P/Arithmetic/D/DerivationAtlasStructures.lean#L49-L53)). Here $x$ is transcendental over $K$, $x,y$ generate $F$, and $Dx=2y+\alpha x+1$. The two ranges are $\|\alpha\|\le1$ with $\|\alpha^3-27\|=1$, or $\|\alpha\|>1$. In each range they produce a `SquareStepRayCover` with admissible factorizations ([`P.M68678 57–60`](../Edition/P/Arithmetic/A/AtlasAndRadiusGraphReductions.lean#L62-L65)). Both theorems use `toChartAtlas`, boundary germ valuations, Gauss comparison and the smooth-cubic derivation flow.

These feed the two 2-adic transfer inputs above, `TwoAdicTransferWithCommonCondition` and `TwoAdicDerivationAndComplexExistence`.

## Recovering a solution with a zero

Two zero coordinates would violate the pair condition. If there is exactly one,
write the other terms as $t,u,v$ with $t+u+v=0$. Choose $t$ different from
both $u$ and $v$. Such a choice is possible because three equal nonzero
terms cannot sum to zero in characteristic zero ([`P.M08018 213–228`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L219-L234)).
Replace the four terms by

$$
(2t,-t,u,v).
$$

The sum remains zero. Pair sums are $\pm t$, $\pm(t-u)$ and $\pm(t-v)$,
all nonzero ([`P.M08018 122–136`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L128-L142)). For instance, over $\mathbb Q$ take
$c=(1,1,-2,1)$ and $x=(1,1,1,0)$. Choosing $t=-2$ gives $(-4,2,1,1)$.

For indices $a,b,e$ carrying $t,u,v$, use
$x'=(x_a,x_a,x_b,x_e)$ and $c'=(2c_a,-c_a,c_b,c_e)$.
Every nonzero coordinate survives, giving $h(x)\le h(x')$ ([`P.M08018 150–172`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L156-L178)).
Two costs remain.

* Multiply $(c')^{-1}$ by the common scalar $2$. The result is the corresponding
  selection of $c^{-1}$ times $(1,-2,2,2)$. Thus $h((c')^{-1})\le h(c^{-1})+d\log2$
  ([`P.M08018 138–148`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L144-L154)).
* New bad primes lie over $2$. Their total weight is at most $d\log2$
  ([`P.M08018 74–109`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L80-L115) and [`P.M08018 174–211`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L180-L217)).

The inequality $d+A(28)d+A(d+28)\le A(d+29)$ in [`P.M08018 29–37`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L35-L43) pays for both.
[`P.M08018 232–270`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L238-L276) joins the nonzero case to the four possible positions of a zero.

### How Lean decides which term to split

Write $P=c_px_p^N$, $Q=c_qx_q^N$ and $R=c_rx_r^N$. In
[`P.M08018 213–217`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L219-L223), the indices $p,q,r$ cover every nonzero
coordinate, the three terms are nonzero and $P+Q+R=0$. The proof
of `v918387` calls `v537254` with the term to split in the first
position. Its hypotheses `hab` and `hae` say that this term differs
from each of the other two ([`P.M08018 150–156`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L156-L162)).

| Test in order | Indices passed to `v537254` | Term split | Source |
| --- | --- | --- | --- |
| $P=Q$ | $r,p,q$ | $R$ | [`P.M08018 218–222`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L224-L228) |
| $P\ne Q$ and $P=R$ | $q,p,r$ | $Q$ | [`P.M08018 223–227`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L229-L233) |
| $P\ne Q$ and $P\ne R$ | $p,q,r$ | $P$ | [`P.M08018 228`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L234) |

In the first row, either $R=P$ or $R=Q$ would force $3P=0$.
The field has characteristic zero, so this contradicts `hp` ($P\ne0$).
To read the two `linear_combination` calls, treat an equality as its
left side minus its right side. The two expressions below are identically
$3P$, and the corresponding hypotheses make every parenthesis zero.

$$
\begin{aligned}
(P+Q+R)+(P-Q)-(R-P)&=3P,\\
(P+Q+R)+2(P-Q)-(R-Q)&=3P.
\end{aligned}
$$

Lean divides by three in each case. The second row exchanges $Q$ and
$R$ in these calculations. In the last row $Q$ and $R$ may be equal.

With the selected order $t,u,v$, `w814917` proves the conditions for
$(2t,-t,u,v)$ ([`P.M08018 122–136`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L128-L142)). Its sum is $t+u+v=0$.
Each entry is nonzero, including $2t$ since the field has characteristic
zero. The six pair sums fall into three opposite pairs.

$$
\begin{aligned}
2t+(-t)&=t,         & u+v&=-t,\\
2t+u&=t-v,          & -t+v&=-(t-v),\\
2t+v&=t-u,          & -t+u&=-(t-u).
\end{aligned}
$$

Thus $t\ne0$, $t\ne u$ and $t\ne v$ suffice. In [`P.M08018 159–164`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L165-L170),
`v537254` rewrites the terms from $c'$ and $x'$ in precisely this order
and applies `w814917`.

## Reading the source

References give module names and inclusive lines in the Alpöge–Anonymous–Claude
archive `project-12`, while links point to the corresponding lines in the
reading edition. Without downloading the tarball, recover archive lines or
locate a module with `scripts/edition.py`:

```sh
python3 scripts/edition.py --find project-12 P.M02276
python3 scripts/edition.py --line project-12 P.M02276 181
python3 scripts/edition.py --restore project-12 P.M02276 | nl -ba | sed -n '181,241p'
```

With the tarball available, use the
[inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-12 P.M08018
python3 scripts/inventory.py --read . project-12 P.M08018 | cat -n | sed -n '122,165p'
```

For different uses of a zero coordinate compare the finite sets in
[Erdős–Szemerédi](ErdosSzemeredi.md). The count of polynomial outputs in
[Polynomial values](PolynomialValues.md) concerns a different meaning of “value”
from the prime valuations here. This is a source reading without a Lean rebuild
or independent verification of the proved estimates it calls.
