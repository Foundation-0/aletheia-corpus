# Effective Ridout and the two extra factors of a binary form

Suppose $x/y$ approximates a real algebraic number. What if much of $x$ or $y$
is made up of powers of a few primes? The Ridout bound measures this by
multiplying the real approximation error by a product of local norms. The key
to seeing that product in the proof is to follow **three** integer factors
through one prime-factor count.

## The precise inequality

Take natural $d\ge2$ and $t\ge0$, and put $\varepsilon=1/(t+1)$. Let
$f\in\mathbb Z[X]$ have degree $d$, be irreducible over $\mathbb Q$, and have
a real root $\alpha$. Take any finite set of primes $S$, any nonzero integer
$x$ of either sign, and any positive integer $y$ coprime to $x$. Write

$$
L=\sum_i |f_i|,\qquad \sigma=\sum_{p\in S}\log p,\qquad
P_S=\prod_{p\in S}|x|_p |y|_p.
$$

Use natural logarithms and the normalization $|p|_p=1/p$.
The explicit constant in `Statements.EffectiveRidout 44–51` is easiest to
read by breaking up the right-associated powers.

$$
b=(2d+4)^{24(t+1)^2+2},\qquad z=(d+t+2)^b,\qquad C=2^{(z+2)^{16000}}.
$$

Then `Statements.EffectiveRidout 16` and `Statements.EffectiveRidout 28–36` give

$$
\log y\ge C(1+\log L+\sigma)
\quad\Longrightarrow\quad
y^{-2-\varepsilon}<|\alpha-x/y|P_S.
$$

The cutoff is inclusive and the conclusion strict. Adding a prime dividing
$x$ or $y$ makes the conclusion stronger and increases the required cutoff.
For $x=-12$, $y=25$, $S=\{2,5\}$ we have $P_S=1/(4\cdot25)=1/100$ and
$\sigma=\log10$. This illustrates the weighting only. Such a small denominator
does not meet the cutoff. With $S=\varnothing$ the product is one. Compare
[Effective Roth](EffectiveRoth.md), which has a different threshold and allows
unreduced fractions.

## The imported estimate

The [adapter](../EntryPoints/project-03/EffectiveRidout.lean#L20-L33) follows
`Statements.EffectiveRidoutProved 4–17`. It identifies five definitions by
`rfl` and uses `w079463` directly. In `P.M59793 81–82` the projection
`.2.2.2.1` selects the fourth component of `P.M86714 22–26`.
`P.M41319 155–165` constructs that component by feeding a binary-form
estimate with primes removed to the Ridout implication. The actual implication
is `P.M29870 106–107`, supplied with two lemmas at `P.M29870 269`.

For a nonzero integer $m$, let $V_S(m)=\sum_{p\notin S}v_p(m)\log p$.
The original estimate counts each prime with multiplicity capped at $n-1$.
Split that sum into primes in $S$ and those outside. The former contribute
at most $(n-1)\sigma$, the latter at most $V_S(m)$
(`P.M65598 10–16` and `P.M96789 8–27`).

Write $H=\log\max(|x|,y)$. For an integral homogeneous binary form $G$
of degree $D$ squarefree over $\mathbb Q$, the resulting estimate has the form

$$
(D-\kappa-2\beta)H<V_S(G(x,y))+(n-1)\sigma.
$$

It requires coprimality, $G(x,y)\ne0$, admissible parameters and a lower
bound on $H$ depending on the coefficient norm. See `P.M21204 15–18`,
`P.M65598 20–22` and `P.M65598 34–37`. The capped estimate itself is
a substantive input to this reduction.

### Why the same constant works after splitting the sum

<!-- passage-translation:start -->
The [three prime sums](../Edition/P/Roth/T/TruncatedRadicalAndSUnitBounds.lean#L16-L22)
come from `P.M65598 10–16`. The proof uses the same constant and admissibility
condition on both sides. It only changes the expression on the right of
the inequality. Here is how the names in the archive match the formulas.

| Symbol | Source anchor | Formula or abbreviated signature | Mathematical meaning |
| --- | --- | --- | --- |
| `w372658` | `P.M65598:10–11` | `def w372658 (r : ℕ) (m : ℤ) : ℝ := ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l` | the capped prime-factor sum at cap `r` |
| `w832505` | `P.M65598:13–14` | `def w832505 (S : Finset ℕ) (m : ℤ) : ℝ := ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l` | the guide's `V_S(m)`, primes outside `S` with full multiplicity |
| `w990363` | `P.M65598:16` | `def w990363 (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l` | the guide's `σ`, sum of `log p` over `S` |
| `w285561` | `P.M65598:20–22` | `def w285561 (n d) (κ β C) (F) : Prop := ∀ x y, IsCoprime x y → F(x,y) ≠ 0 → C * (1 + log (coeffNorm F)) ≤ log H → (d − κ − 2β) * log H < w372658 (n−1) (F(x,y))` | the capped estimate predicate, before the split |
| `w235207` | `P.M65598:34–37` | same shape, conclusion `(d − κ − 2β) * log H < w832505 S (F(x,y)) + ((n−1 : ℕ) : ℝ) * w990363 S` | the split estimate predicate, after the split |
| `w767777` | `P.M96789:8–23` | `theorem w767777 (r) (S) (m) : w372658 r m ≤ w832505 S m + (r : ℝ) * w990363 S` | the splitting inequality |

#### The split in [P.M96789 8–23](../Edition/P/Roth/T/TruncatedCountReduction.lean#L14-L29)

`w767777` is proved by splitting the prime-factor sum at membership in `S`
(lines 11–12, `Finset.sum_filter_add_sum_filter_not` and
`Finset.sdiff_eq_filter`). The part outside `S` is bounded termwise by
`min_le_right` (line 23): the capped multiplicity `min r (factorization l)`
is at most the full multiplicity, so that part is at most `w832505 S m`. The
part inside `S` is bounded by `min_le_left` (lines 14–18): each capped
multiplicity is at most the cap `r`, giving at most
`∑ l ∈ primeFactors ∩ S, r * log l`, and enlarging the index set to all of
`S` (nonnegative terms, lines 19–21) gives `r * w990363 S`. Adding the bounds gives
`w372658 r m ≤ w832505 S m + r * σ`. At cap `r = n−1`, primes in `S` contribute at most `(n−1)σ`. Primes outside
contribute at most `V_S(m)`.

#### Passing from the capped estimate to the split estimate

[The implication](../Edition/P/Roth/T/TruncatedCountingAuxiliaryFramework.lean#L122-L123)
(`w966372`, `P.M77217 116–117`) is uniform in an admissibility predicate
`adm` and a constant function `C`. Its [hypothesis and conclusion](../Edition/P/Roth/P/ParametrizedAdmissibilityBounds.lean#L18-L24)
are `w999191 adm C` and `w001968 adm C` respectively (`P.M35311 12–18`).
Both take $n\ge 2$, $d\ge 3$, a natural $t$, and $\kappa$ with
$\mathrm{adm}(n,d,\kappa)$. Both set $\beta=1/(t+1)$.

[The proof](../Edition/P/Roth/T/TruncatedCountReduction.lean#L31-L33)
(`w755930`, `P.M96789 25–27`) applies the assumed capped bound, then uses
`.trans_le` with the splitting inequality. This preserves the strict
inequality without changing the cutoff or the coefficient norm. In
`P.M21204 15`, `w696871 x y` is the maximum of the absolute values of
the coordinates. The guide's $H$ is its logarithm.

The split predicate requires every member of $S$ to be prime.
The splitting lemma itself works for any finite set of natural numbers.
The underscore after `S` in line 26 discards the primality proof.
The later Ridout argument uses it, for example to prove nonnegativity
of the log sum in `P.M29870 127`.

This passage assumes the capped estimate for homogeneous forms squarefree
over $\mathbb Q$ (`P.M21204 17–18`). It does not derive the estimate or
the admissibility criterion.
<!-- passage-translation:end -->

## Why the degree increases by two

Set $F(X,Y)=\sum_i f_i X^iY^{d-i}$ and $G(X,Y)=XYF(X,Y)$
(`P.M56035 10–11` and `P.M61493 11–17`). The nonzero leading and constant
coefficients keep $Y$ and $X$ from already dividing $F$ (`P.M47374 52–96`).
The resulting form has degree $D=d+2$, remains squarefree over $\mathbb Q$,
and has the same coefficient norm $L$. Also $F(x,y)=y^df(x/y)\ne0$ by
irreducibility and $d\ge2$ (`P.M29870 106–125`).

Removing the primes of $S$ from the product $mxy$ gives

$$
V_S(mxy)\le \log|m|+\log|x|+\log y+\log P_S,
\qquad P_S\ge1/(|x|y).
$$

The first inequality retains all prime factors of $m$ as an upper bound.
The factors of $x,y$ over $S$ cancel via $\log P_S$.
See `P.M61493 19–23` and `P.M95698 30–84`. Apply this with $m=F(x,y)$.

## Recovering the exponent

For $e=|\alpha-x/y|\le1$, the root bound $|\alpha|\le L$ gives
$|x/y|\le L+1$. A polynomial difference estimate then yields

$$
\log|F(x,y)|\le d\log y+K+\log e,\qquad
K=\log d+\log L+d\log(L+1).
$$

The proof establishes $e>0$ before taking logs (`P.M29870 174–185` and
`P.M29870 207–226`). Set
$n=12(\lfloor\log_2 D\rfloor+1)(t+1)^2+2$,
$\kappa=2+2\varepsilon/3$ and $\beta=\varepsilon/12$.
The [parameter definitions](../Edition/P/Roth/B/BinaryFormGrowthBoundFramework.lean#L31-L33) (`P.M10391 25–27`)
give $n$ and the step $12t+11$ that yields $\beta$. The
[application](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L192-L210)
(`P.M29870 187–205`) checks the cutoff and uses the estimate with left side $(d-5\varepsilon/6)H$.

The cutoff also pays for $K+(n-1)\sigma\le\varepsilon\log y/6$
(`P.M29870 227–246`). To see the cancellation, first use $\log|x|\le H$.

$$
(d-1-5\varepsilon/6)H
< (d+1+\varepsilon/6)\log y+\log(eP_S).
$$

Since $d-1-5\varepsilon/6\ge0$ and $H\ge\log y$, this gives precisely
$(-2-\varepsilon)\log y<\log(eP_S)$ (`P.M29870 20–25`).

For $e>1$, split at $|x|=2Ly$. Below that size use $P_S\ge1/(|x|y)$
directly. Above it, $e\ge |x|/(2y)$ by the root bound. Both give
$eP_S\ge1/(2Ly^2)$, sufficient because $\log(2L)<\varepsilon\log y$
(`P.M29870 161–173` and `P.M29870 247–266`).

## Why the dimension grows quadratically in $t+1$

The [first alternative](../Edition/P/Roth/P/ParametrizedAdmissibilityBounds.lean#L16)
for admissibility requires $\kappa\ge2$ and
[$D(4(\kappa-1))^n\le\kappa^{2n}$](../Edition/P/Roth/A/AdmissibleKappaFormBoundsCopy.lean#L40).
Dividing by $\kappa^{2n}$ gives $Dq^n\le1$, where
$q=4(\kappa-1)/\kappa^2$. How many factors of $q$ suffice to halve the product?

In `P.M29870 27–104`, write $T=t+1$. With $\kappa=2+2/(3T)$, the
[choice of $M=3T(3T+2)$](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L32-L60)
gives $q(1+1/M)=1$. Since $T\ge1$, we have $M\le15T^2$.
[Bernoulli’s inequality](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L61-L84)
gives

$$
(1+1/M)^{4T^2}\ge1+4T^2/M\ge19/15.
$$

Cubing gives at least $2$, so $q^{12T^2}\le1/2$.
Now $r=\lfloor\log_2 D\rfloor+1$ such blocks suffice because $D<2^r$.
The [last step](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L85-L109)
uses $0\le q\le1$ to discard the extra two powers in $n=12T^2r+2$.
They [ensure $n\ge2$](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L204-L209)
when the proof applies the estimate to $XYF$.

### Why the first alternative is admissible: three facts about a binomial tail

The auxiliary estimate itself does not state admissibility as
$Dq^n\le1$. It uses a binomial tail. For natural $n$ and real $s$ put

$$
B_n(s)=\sum_{i=0}^{n-1}\binom{2n-1}{n+i}s^{n+i}(1-s)^{n-1-i},
$$

which is [`binomialUpperTail`](../Edition/P/Roth/A/AdmissibleKappaFormBoundsCopy.lean#L16-L17)
(`w027890`, `P.M21204 10–11`). For $0\le s\le1$ it is the probability of at least
$n$ successes in $2n-1$ independent trials with success probability $s$.
The [binomial form of admissibility](../Edition/P/Roth/A/AdmissibleKappaFormBoundsCopy.lean#L19)
(`ThueSiegelAdmissible`, `w449064`, `P.M21204 13`) asks for $\kappa\ge2$ and
$D\,B_n(1/\kappa)\le1$. The Lean variable `d` is the degree, written $D$ here.

Two predicates on $(n,D,\kappa)$ appear in the chain.
[`ExtendedAdmissibleKappa`](../Edition/P/Roth/T/TruncatedRadicalAndSUnitBounds.lean#L24)
(`w680457`, `P.M65598 18`) is the binomial form, or else $n=2$ with
$\sqrt{2D}\le\kappa$. The auxiliary existence statement
[`binomialFactorAuxExistence`](../Edition/P/Roth/T/TruncatedCountingAuxiliaryFramework.lean#L104)
(`w351741`, `P.M77217 98`) and the split bound
[`SUnitSplitBoundWith`](../Edition/P/Roth/T/TruncatedRadicalAndSUnitBounds.lean#L49-L51)
(`w178029`, `P.M65598 43–45`) are stated for it.
[`SimpleOrSqrtKappa`](../Edition/P/Roth/P/ParametrizedAdmissibilityBounds.lean#L16)
(`w975574`, `P.M35311 10`) has the first alternative of this section in place of
the binomial form, and the same clause for $n=2$. The Ridout implication takes
a split bound for this second predicate. Three short modules connect the two.

#### The tail is at most $q^n$ (`P.M24449`)

For $n\ge1$ and $0\le s\le\tfrac12$,
[`binomial_upper_tail_le_pow`](../Edition/P/Roth/B/BinomialTailAdmissibility.lean#L13-L67)
(`w214969`, `P.M24449 8–62`) proves

$$
B_n(s)\le(4s(1-s))^n.
$$

Write $n=m+1$. Since $s\le1-s$ we have $s^i\le(1-s)^i$, so every term obeys
$s^{m+1+i}(1-s)^{m-i}\le s^{m+1}(1-s)^m$
([lines 18–37](../Edition/P/Roth/B/BinomialTailAdmissibility.lean#L18-L37), `P.M24449 13–32`).
The coefficients $\binom{2m+1}{m+1+i}$ with $0\le i\le m$ are the upper half
of row $2m+1$ of Pascal's triangle. Splitting `Nat.sum_range_choose` at
$m+1$ bounds their sum by the whole row, $2^{2m+1}$
([lines 38–47](../Edition/P/Roth/B/BinomialTailAdmissibility.lean#L38-L47), `P.M24449 33–42`).
The factor $2(1-s)\ge1$ then completes the power
([lines 49–67](../Edition/P/Roth/B/BinomialTailAdmissibility.lean#L49-L67), `P.M24449 44–62`):

$$
B_{m+1}(s)\le2^{2m+1}s^{m+1}(1-s)^m
\le2^{2m+2}s^{m+1}(1-s)^{m+1}=(4s(1-s))^{m+1}.
$$

[`admissible_kappa_of_simple`](../Edition/P/Roth/B/BinomialTailAdmissibility.lean#L69-L88)
(`w296109`, `P.M24449 64–83`) takes $s=1/\kappa$. From $\kappa\ge2$ we get
$0\le s\le\tfrac12$, and $4s(1-s)=4(\kappa-1)/\kappa^2=q$, so

$$
D\,B_n(1/\kappa)\le D\,\frac{(4(\kappa-1))^n}{\kappa^{2n}}\le1.
$$

The last step is the first alternative divided by $\kappa^{2n}>0$. For $n=0$
the sum is empty and `simp` closes the goal.
[`admissibility_implies_binomial`](../Edition/P/Roth/B/BinomialTailAdmissibility.lean#L90-L94)
(`w349279`, `P.M24449 85–89`) applies this to the left alternative of
`SimpleOrSqrtKappa` and copies the right one. That proves
[`admissibilityImpliesBinomial`](../Edition/P/Roth/T/TruncatedCountingAuxiliaryFramework.lean#L135)
(`w780902`, `P.M77217 129`): `SimpleOrSqrtKappa` implies
`ExtendedAdmissibleKappa`.

#### Depth two: from the tail back to $\sqrt{2D}$ (`P.M11013`)

For $n=2$ the sum has two terms, and
[`binomial_upper_tail_two`](../Edition/P/Roth/B/BinomialDepthTwoSqrtBound.lean#L13-L15)
(`w372635`, `P.M11013 8–10`) expands them:

$$
B_2(s)=3s^2(1-s)+s^3=3s^2-2s^3.
$$

[`binomial_depth_two_sqrt_bound`](../Edition/P/Roth/B/BinomialDepthTwoSqrtBound.lean#L17-L36)
(`w515683`, `P.M11013 12–31`) proves
[`binomialDepthTwoSqrtBound`](../Edition/P/Roth/F/FactorAuxiliaryAndCountingReductions.lean#L108)
(`w834345`, `P.M04309 103`): if $D\ge1$, $\kappa\ge2$ and $D\,B_2(1/\kappa)\le1$,
then $\sqrt{2D}\le\kappa$. The proof does not use $D\ge1$. With
$s=1/\kappa\le\tfrac12$,

$$
B_2(s)-2s^2=s^2(1-2s)\ge0,
$$

so $2D/\kappa^2\le D\,B_2(1/\kappa)\le1$. Multiplying by $\kappa^2$ gives
$2D\le\kappa^2$, and `Real.sqrt_le_sqrt` with `Real.sqrt_sq` gives the claim.

The consumer is
[`binomial_factor_aux_of_estimates`](../Edition/P/Roth/F/FactorAuxiliaryAndCountingReductions.lean#L134-L149)
(`w774928`, `P.M04309 129–144`), which splits `ExtendedAdmissibleKappa`. In the
binomial alternative with $n=2$ the bound just proved turns the hypothesis
into $\sqrt{2D}\le\kappa$, the form that the depth-two existence statement
[`depthTwoFactorAuxExistence`](../Edition/P/Roth/F/FactorAuxiliaryAndCountingReductions.lean#L117-L121)
(`w488101`, `P.M04309 112–116`) takes. The square-root alternative uses that statement
directly. The binomial alternative with $n\ge3$ goes to the parameter
selection below.

#### Scaling: $B_n(cs)\le c\,B_n(s)$ (`P.M48624`)

[`BinomialUpperTailScaling`](../Edition/P/Roth/B/BinaryWittAuxiliaryConstructionCriteria.lean#L104-L105)
(`w654539`, `P.M58536 98–99`) says that for $n\ge1$, $0\le c\le1$ and
$0\le s\le\tfrac12$,

$$
B_n(cs)\le c\,B_n(s).
$$

It is a hypothesis of the parameter selection
[`binomialFactorParameterSelection`](../Edition/P/Roth/F/FactorAuxiliaryAndCountingReductions.lean#L110-L115)
(`w231687`, `P.M04309 105–110`), whose last clause is a strict bound on the tail
at a rational point. The step that needs scaling is
[`binomial_tail_strict_bound`](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L20-L64)
(`w801942`, `P.M02091 15–59`). Its real parameter `e` is written $a$ here. Let
$n\ge1$, $\kappa\ge2$, $D\,B_n(1/\kappa)\le1$, $a>0$, $\eta>0$,
$8n/a\le\eta$, $s\ge0$ and $\kappa s\le1-\eta$. Scaling with $c=\kappa s$ at the point
$1/\kappa$ gives $B_n(s)\le\kappa s\,B_n(1/\kappa)$
([lines 29–34](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L29-L34), `P.M02091 24–29`),
so $D\,B_n(s)\le\kappa s\le1-\eta<\exp(-\eta)$. Also
$(1+4/a)^{2n-1}\le\exp(4/a)^{2n-1}\le\exp(8n/a)\le\exp(\eta)$. Hence

$$
D\,(1+4/a)^{2n-1}B_n(s)<\exp(8n/a-\eta)\le1.
$$

Admissibility controls the tail only at the real point $1/\kappa$. Scaling
transfers that control to a smaller point $s$, and the factor
$\kappa s\le1-\eta$ that comes with it absorbs $(1+4/a)^{2n-1}$.
[`binomial_factor_parameter_selection`](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L66-L211)
(`w066494`, `P.M02091 61–206`) applies the lemma with $a=e$ and
$s=(\nu+2)/(e+4)$ for its natural-number parameters `e` and `ν`
([lines 197–198](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L197-L198), `P.M02091 192–193`).
The choice of those parameters is traced below.

[`binomial_upper_tail_scaling`](../Edition/P/Roth/B/BinomialUpperTailConvexity.lean#L69-L74)
(`w607924`, `P.M48624 63–68`) derives scaling from two facts: $B_n$ is convex on
$[0,\tfrac12]$, and $B_n(0)=0$ because every term carries a positive power
of $s$ ([lines 66–67](../Edition/P/Roth/B/BinomialUpperTailConvexity.lean#L66-L67), `P.M48624 60–61`).
The convexity inequality at the points $s$ and $0$ with weights $c$ and
$1-c$ reads $B_n(cs+(1-c)\cdot0)\le c\,B_n(s)+(1-c)B_n(0)$.

Convexity goes through the Bernstein polynomials
$b_{N,k}(z)=\binom Nk z^k(1-z)^{N-k}$. With $n=m+1$,

$$
B_{m+1}=\sum_{i=0}^{m}b_{2m+1,\,m+1+i}.
$$

The right side is
[`upperTailPoly`](../Edition/P/Roth/B/BinomialUpperTailConvexity.lean#L16-L17)
(`w576151`, `P.M48624 10–11`), and the identity is
[`binomialUpperTail_eq_eval`](../Edition/P/Roth/B/BinomialUpperTailConvexity.lean#L19-L26)
(`w195660`, `P.M48624 13–20`). Mathlib's `bernsteinPolynomial.derivative_succ` gives
$b_{2m+1,k+1}'=(2m+1)(b_{2m,k}-b_{2m,k+1})$. Summed over $k=m,\dots,2m$,
the differences telescope (`Finset.sum_range_sub'`) to
$b_{2m,m}-b_{2m,2m+1}$, and $b_{2m,2m+1}=0$ because $2m<2m+1$
(`bernsteinPolynomial.eq_zero_of_lt`). Therefore

$$
B_{m+1}'(z)=(2m+1)\,b_{2m,m}(z)=(2m+1)\binom{2m}{m}(z(1-z))^m.
$$

The first equality is
[`derivative_upperTailPoly`](../Edition/P/Roth/B/BinomialUpperTailConvexity.lean#L28-L39)
(`w375887`, `P.M48624 22–33`), and the second is evaluated in
[lines 44–49](../Edition/P/Roth/B/BinomialUpperTailConvexity.lean#L44-L49) (`P.M48624 38–43`).
For $0\le x\le y\le\tfrac12$ we have $0\le x(1-x)\le y(1-y)$, so the
derivative is monotone on $[0,\tfrac12]$. That is
[`derivative_upperTailPoly_monotoneOn`](../Edition/P/Roth/B/BinomialUpperTailConvexity.lean#L41-L53)
(`w505658`, `P.M48624 35–47`). `MonotoneOn.convexOn_of_deriv` turns continuity on
the closed interval, differentiability and a monotone derivative on the
interior $(0,\tfrac12)$ into convexity, which is
[`binomialUpperTail_convexOn`](../Edition/P/Roth/B/BinomialUpperTailConvexity.lean#L55-L64)
(`w550601`, `P.M48624 49–58`).

#### Where the three facts enter

[`assemble_auxiliary_estimate`](../Edition/P/Roth/D/DiophantineConstantChainAssembly.lean#L19-L22)
(`w399955`, `P.M86714 13–16`) passes `binomial_upper_tail_scaling` and
`binomial_depth_two_sqrt_bound` as the first and fourth arguments of
`binomial_factor_aux_of_estimates`, and so proves
`binomialFactorAuxExistence`.
[`constant_chain_bounds`](../Edition/P/Roth/D/DiophantineConstantChainAssembly.lean#L28-L32)
(`w925279`, `P.M86714 22–26`) passes `admissibility_implies_binomial` as the last
argument of `explicit_bounds_of_reductions`. There
[`sUnitSplitBoundFor_mono_adm`](../Edition/P/Roth/R/ReductionChainToMainBounds.lean#L139-L141)
(`w405308`, `P.M41319 133–135`) narrows the split bound from
`ExtendedAdmissibleKappa` to `SimpleOrSqrtKappa`
([line 171](../Edition/P/Roth/R/ReductionChainToMainBounds.lean#L171), `P.M41319 165`),
and the Ridout implication is applied to the result.

### Choosing the binomial factor parameters ($n\ge3$)

In [the parameter selection](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L66-L211)
(`w066494`, `P.M02091 61–206`), use the tail scaling bound above. Assume
$n\ge3$, $D\ge3$, `ThueSiegelAdmissible n D κ`, and $2\beta\le D-\kappa$ for $\beta=1/(t+1)$.
The problem is to find a point $s=(\nu+2)/(e+4)$ far enough **below**
$1/\kappa$ for the strict tail bound, while keeping $t_0=\nu+4-4n$
large enough for the factor estimate with exponent $\kappa+\beta$.

#### Leave room before rounding

The proof [sets the size parameters](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L69-L80)
(`P.M02091 64–75`) to

$$
e=32nD^2(t+1),\qquad K=(D-1)(n+2)(e+1),\qquad
h=\operatorname{certificateDegreeBound}(2(n-1),e)+K+4n.
$$

It also takes the grouping radius $r=2n(D+1)(t+1)$ and the prescribed
auxiliary degree bound $k$ (`truncatedAuxDegreeBound`). Put
$\eta=\beta/(4\kappa)$. The identities $\beta e=32nD^2$ and
$4\kappa\eta=\beta$ govern the two bounds. Since $0<\beta\le1$ and
$\kappa\ge2$, we have $0<\eta\le1/8$, so
$(\kappa+\beta)(1-\eta)\ge\kappa+\beta/2$
([lines 121–133](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L121-L133),
`P.M02091 116–128`).

Set $x_*=(1-\eta)(e+4)/\kappa$ (Lean's `x`). Because $\kappa\le D$,
the term $16\kappa nD$ is at most $16nD^2=\beta e/2$. Thus

$$
\kappa(e+4+16nD)\le(\kappa+\beta/2)(e+4)
 \le(\kappa+\beta)(1-\eta)(e+4),
\qquad
e+4+16nD\le(\kappa+\beta)x_*\le D x_*.
$$

This is [the room available before taking the floor](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L134-L149)
(`P.M02091 129–144`), where the last inequality uses
$\kappa+\beta\le D$. In particular $x_*\ge16n$. The proof
[takes $N=\lfloor x_*\rfloor$](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L150-L165)
(`P.M02091 145–160`), gets $4n+2\le N$, and sets
$\nu=N-2$ and $t_0=N+2-4n$. The lower bound on $N$ ensures these
natural subtractions do not truncate the intended values.

#### The floor serves both bounds

From $N\le x_*$ we get $\kappa N\le(1-\eta)(e+4)$, hence
$2(\nu+2)\le e+4$ by $\kappa\ge2$.
[The same bound](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L166-L176)
(`P.M02091 161–171`) yields $t_0\le e$ and then $Dt_0\le K$.
For $s=N/(e+4)$, the upper bound on $N$ gives $\kappa s\le1-\eta$.
Also $\kappa\eta e=8nD^2$, so $\kappa\le D^2$ gives $8n/e\le\eta$.
These are the two inequalities that
[let the proof invoke the strict tail lemma](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L184-L198)
(`P.M02091 179–193`).

In the other direction, $x_*<N+1$ gives $t_0-2>x_*-(4n+1)$.
Multiplying by $\kappa+\beta$ costs at most $D(4n+1)$ out of the
$16nD$ reserved above, so $(\kappa+\beta)(t_0-2)\ge e+4$.
The [degree bound gives $4(D+2)/k\le1$](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L177-L183)
(`P.M02091 172–178`). Together these give the last inequality in
[`factorParameterConditions`](../Edition/P/Roth/T/TruncatedCountingAuxiliaryFramework.lean#L94-L97)
(`w526686`, `P.M77217 88–91`):

$$
e+3+\frac{4(D+2)}k\le(\kappa+\beta)(t_0-2).
$$

The theorem [packages the factor conditions](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L200-L209)
(`P.M02091 195–204`), using $\beta r=2n(D+1)$ for the grouping radius.
It [packages the certificate conditions](../Edition/P/Roth/B/BinomialFactorParameterSelection.lean#L210-L211)
(`P.M02091 205–206`) separately. For
[`BinaryCertificateParameters`](../Edition/P/Roth/B/BinaryWittAuxiliaryConstructionCriteria.lean#L107-L109)
(`w977675`, `P.M58536 101–103`), the relation
$t_0+4(n-1)=\nu$ follows from the definitions, the lower bound on $K$
follows from $t_0\le e$, and the bound on $h$ holds by its definition.
The degree bound $k$ covers $5h+e$ and $(2D)^3$.

In [the $n\ge3$ branch of the auxiliary existence proof](../Edition/P/Roth/F/FactorAuxiliaryAndCountingReductions.lean#L143-L148)
(`P.M04309 138–143`), the
[`BinomialTailAuxiliaryCriterion`](../Edition/P/Roth/B/BinaryWittAuxiliaryConstructionCriteria.lean#L54-L56)
(`w078308`, `P.M58536 48–50`) uses $e>0$, $2(\nu+2)\le e+4$, and
the strict inequality to supply the common weighted auxiliary. The assembly
then uses it and the certificate conditions to obtain the uniform factor
auxiliary bound. This branch is where
`assemble_auxiliary_estimate` uses `binomial_factor_parameter_selection`;
the $n=2$ branch uses the depth-two construction instead.

### From the strict tail bound to an auxiliary polynomial

#### Unit cubes bound the lattice counts

The [lattice comparison](../Edition/P/Roth/W/WeightedLatticeCountVersusVolume.lean#L114-L115)
(`P.M38481 108–109`) works in any dimension $N$ with positive weights
$w_j$. For a set of coordinates $X$, write $C(E)$ for the number of
$m\in\mathbb N^N$ with $\sum_j w_jm_j\le E$, and $C_X(E,V)$ for the count
with the additional restriction $\sum_{j\in X}w_jm_j<V$. Write $S(E)$ and
$S_X(E,V)$ for the corresponding real regions in the nonnegative orthant.
The two inequalities go in opposite directions.

Attach to each lattice point $m$ the half-open box
$\prod_j[m_j,m_j+1)$. Each box has volume one, and different boxes are
disjoint: if a real point lies in both, its coordinatewise floors give
both lattice points. Hence the volume of the union is the count
([unit cubes](../Edition/P/Roth/W/WeightedLatticeCountVersusVolume.lean#L15-L41),
`P.M38481 9–35`). The relevant sets of lattice points are finite
because each coordinate satisfies $m_j\le E/w_j$
([finiteness and the volume bound](../Edition/P/Roth/W/WeightedLatticeCountVersusVolume.lean#L43-L66),
`P.M38481 37–60`).

* [Lower bound on $C(E)$](../Edition/P/Roth/W/WeightedLatticeCountVersusVolume.lean#L68-L83)
  (`P.M38481 62–77`): take the floor of each coordinate of any
  $u\in S(E)$. Since the weights are positive, the weighted sum can only
  go down. The resulting lattice point is counted by $C(E)$, so its
  cube covers $u$ and $\operatorname{vol}S(E)\le C(E)$.
* [Upper bound on $C_X(E,V)$](../Edition/P/Roth/W/WeightedLatticeCountVersusVolume.lean#L85-L112)
  (`P.M38481 79–106`): every point of a cube based at a counted $m$
  adds at most $\sum_jw_j$ to the full sum and at most $\sum_{j\in X}w_j$
  to the restricted sum. Thus
  $C_X(E,V)\le\operatorname{vol}S_X(E+\sum_jw_j,V+\sum_{j\in X}w_j)$.
  The restricted inequality stays strict because it was strict at $m$.
  The enlarged region is bounded coordinatewise, so its volume is finite.

In the Witt count, the first comparison will bound the number of available
monomials from below and the second will bound the number of conditions
from above. Only the upper comparison pays for enlarging the cutoffs.

#### Why the volume ratio is a binomial tail

For $n\ge1$, $N=2n-1$, $|X|=n$, $E>0$ and $0\le V\le E$, the
[weighted simplex formula](../Edition/P/Roth/T/TruncatedSimplexVolumeFormula.lean#L242-L287)
(`P.M89663 236–281`) gives

$$
\operatorname{vol} S(E)=\frac{E^N}{N!\prod_j w_j},\qquad
\operatorname{vol} S_X(E,V)=\frac{E^N}{N!\prod_j w_j}\,B_n(V/E).
$$

The change of variables $v_j=w_j u_j$ sends both regions to their
unweighted versions. Its positive determinant is $\prod_j w_j$, so
both volumes in the original coordinates acquire the same reciprocal
factor ([diagonal change of variables](../Edition/P/Roth/T/TruncatedSimplexVolumeFormula.lean#L242-L264),
`P.M89663 236–258`).

For the unweighted full simplex in dimension $m$, the volume is
$E^m/m!$: slicing by one coordinate $t$ integrates $(E-t)^{m-1}/(m-1)!$
from $0$ to $E$, starting with volume one in dimension zero
([full simplex induction](../Edition/P/Roth/T/TruncatedSimplexVolumeFormula.lean#L89-L127),
`P.M89663 83–121`). For the truncated simplex, let $a$ be the number
of restricted coordinates and $b$ the number of others. The
[unweighted truncated volume](../Edition/P/Roth/T/TruncatedSimplexVolumeFormula.lean#L181-L223)
(`P.M89663 175–217`) for $0<V\le E$ is

$$
F_{a,b}(E,V)=\sum_{j=0}^{b}
 \frac{V^{a+j}(E-V)^{b-j}}{(a+j)!\,(b-j)!}.
$$

For $a=0$ the restriction is vacuous and the sum collapses to $E^b/b!$
by the binomial theorem. To add a restricted coordinate $t$, the remaining
slice has cutoffs $E-t$ and $V-t$ for $0<t<V$. Their difference is still
$E-V$. Integrating term by term over $0\le t\le V$ changes
$(V-t)^{a+j}/(a+j)!$ into $V^{a+j+1}/(a+j+1)!$
([base case and integral step](../Edition/P/Roth/T/TruncatedSimplexVolumeFormula.lean#L138-L174),
`P.M89663 132–168`).

For $a=n$ and $b=n-1$, factor $E^{2n-1}/(2n-1)!$ out of this sum.
The factorial ratio in term $j$ is $\binom{2n-1}{n+j}$; the remaining
powers are $(V/E)^{n+j}(1-V/E)^{n-1-j}$. This is exactly
[$B_n(V/E)$](../Edition/P/Roth/T/TruncatedSimplexVolumeFormula.lean#L225-L240)
(`P.M89663 219–234`). At $V=0$ the strict restriction makes the
region empty, and the tail also vanishes since every power of $V/E$
has positive exponent ([the zero case](../Edition/P/Roth/T/TruncatedSimplexVolumeFormula.lean#L268-L278),
`P.M89663 262–272`).

#### The strict tail bound gives a strict monomial count

Fix a prime $p$. Let $A$ be the set of exponent vectors of total Witt
weight exactly $e$, and let $R\subseteq A$ consist of those with weight
in the first slot strictly less than $\nu$
([the index sets](../Edition/P/Roth/W/WittIndexSetsAndWeightPreservation.lean#L16-L21),
`P.M64716 10–14`). The strict count needed for the auxiliary is
$D|R|<|A|$. The lattice model has dimension $2n-1$, not $2n$,
because one exponent is determined by the exact weight.

The [coordinate enumeration](../Edition/P/Roth/B/BinomialTailWittIndexComparison.lean#L15-L55)
(`P.M35427 10–50`) leaves out level zero in the second slot, retaining
all $n$ first-slot coordinates as the set $X$. A free coordinate at
level $\ell_j$ has weight $w_j=p^{\ell_j-(n-1)}$; the omitted weight
is $p^{-(n-1)}$
([the weights](../Edition/P/Roth/B/BinomialTailWittIndexComparison.lean#L66-L93),
`P.M35427 61–88`). Given free exponents $m_j$ with $\sum_j w_jm_j\le e$,
the omitted exponent must be

$$
e p^{n-1}-\sum_j p^{\ell_j}m_j.
$$

It is a nonnegative integer by the bound on the free weight. The
[completion and projection](../Edition/P/Roth/B/BinomialTailWittIndexComparison.lean#L150-L248)
(`P.M35427 145–243`) give $C(e)\le |A|$ by completing each free
vector, and $|R|\le C_X(e,\nu)$ by forgetting the omitted coordinate.
Projection is injective because $e$ determines the omitted exponent,
and it preserves the first-slot weight because no first-slot coordinate
was dropped.

In each slot the free weights are distinct powers of $1/p$, whose
finite sum is at most $2$ since $p\ge2$
([geometric bounds](../Edition/P/Roth/B/BinomialTailWittIndexComparison.lean#L107-L148),
`P.M35427 102–143`). Consequently the enlargement in the lattice
estimate costs at most $4$ in the full sum and $2$ in the first-slot
sum. With $N=2n-1$, the [lattice-to-volume calculation](../Edition/P/Roth/B/BinomialTailWittIndexComparison.lean#L250-L311)
(`P.M35427 245–306`) now reads

$$
D C_X(e,\nu)
\le D\,\operatorname{vol}S_X(e+4,\nu+2)
= \left[D(1+4/e)^N B_n\!\left(\frac{\nu+2}{e+4}\right)\right]
  \operatorname{vol}S(e)
< \operatorname{vol}S(e)\le C(e).
$$

Here $2(\nu+2)\le e+4$ places the cutoff in the range of the volume
formula, and $e>0$ makes the full volume positive, so the strict tail
bound on the bracket stays strict after multiplication.
Finally [the Witt count comparison](../Edition/P/Roth/B/BinomialTailWittIndexComparison.lean#L313-L333)
(`P.M35427 308–328`) inserts the two bounds on $|A|$ and $|R|$ and
casts back to a strict inequality of natural numbers.

#### From the count to one polynomial for all the forms

The count is used over the algebraic closure of the prime field at $p$.
Let $W$ be the polynomial space of exact weight $e$, with monomial basis
indexed by $A$. Inside $W$, take the span of the monomials indexed by
$A\setminus R$. Every one of these has first-slot weight at least $\nu$.
For such a monomial, keep only its first-slot exponents: this factor
is the evaluation at the first Witt variable of a one-slot monomial
of weight at least $\nu$, so it is a generator of the corresponding
weight ideal. Multiplying by the remaining monomial and taking linear
combinations keeps the result in the ideal
([membership from first-slot weight](../Edition/P/Roth/A/AuxiliaryPolynomialDimensionCount.lean#L34-L94),
`P.M87136 28–88`).

For each Witt linear form $l_i=\alpha_i X+\beta_i Y$, at least one of
$\alpha_i,\beta_i$ has nonzero zeroth coefficient and is a unit. The
[primitive lift](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L198-L211)
(`P.M93850 171–184`) completes the row $(\alpha_i,\beta_i)$ by $(0,1)$
if $\alpha_i$ is a unit by this criterion, or $(1,0)$ in the other case.
The resulting determinant is $\alpha_i$ or $-\beta_i$. The substitution
is injective, preserves exact weight, and sends membership in the first
Witt variable's weight ideal to membership in the weight ideal of $l_i$.

Let $U_i$ be the image of the span indexed by $A\setminus R$ under that
substitution. The [dimension calculation](../Edition/P/Roth/A/AuxiliaryPolynomialDimensionCount.lean#L105-L129)
(`P.M87136 99–123`) uses injectivity to keep $\dim U_i=|A|-|R|$, so
each $U_i$ has codimension $|R|$ in $W$ and lies in the required ideal.
Adjoining an intersection with $U_i$ lowers the dimension by at most
$|R|$: the dimension of the sum of the two spaces is at most $\dim W$,
and the dimensions of sum and intersection add up to the sum of
their dimensions. [Inducting over the forms](../Edition/P/Roth/A/AuxiliaryPolynomialDimensionCount.lean#L130-L160)
(`P.M87136 124–154`) gives

$$
\dim\left(W\cap\bigcap_i U_i\right)\ge |A|-D|R|>0.
$$

A nonzero element $Q$ of that intersection has exact weight $e$ and
belongs to the weight ideal of every $l_i$. The
[index-count criterion](../Edition/P/Roth/A/AuxiliaryPolynomialDimensionCount.lean#L162-L167)
(`P.M87136 156–161`) applies the dimension argument for every prime $p$
and every such family of forms.

[The proof of the binomial criterion](../Edition/P/Roth/B/BinomialAuxExistence.lean#L14-L15)
(`P.M95229 9–10`) takes `binomialWittCountComparison` as an input.
It specializes this comparison at each prime and passes the strict count to `aux_exists_of_index_count`.
[The chain assembly](../Edition/P/Roth/D/DiophantineConstantChainAssembly.lean#L19-L22)
(`P.M86714 13–16`) supplies the comparison by applying `witt_count_lt_of_lattice_estimates`
to the lattice bounds and the simplex volume formula. The strict tail bound then yields the common auxiliary in the $n\ge3$ branch.

### Why the substitution in the primitive lift works

#### Composition reverses matrix multiplication

Write $K$ for the algebraic closure of the prime field and
$\mathbf X=(X_0,X_1)^{\mathsf T}$ for the two Witt variables. For
$B\in M_2(W(K))$, let $\sigma_B$ be the algebra endomorphism of the
coordinate polynomial ring denoted by
[`matrixAction`](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L73-L88)
(`P.M93850 64–76`). On a generator $X_{\ell,j}$, with $j<n$, it takes
Witt coefficient $j$ of entry $\ell$ of $B\mathbf X$. The matrix acts
on Witt vectors, while $\sigma_B$ acts on polynomials in their
coordinates.

The [composition lemma](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L90-L111)
(`P.M93850 78–95`) checks equality on the coordinate generators.
To compute $\sigma_B(\sigma_C(X_{\ell,j}))$, apply $\sigma_B$ to the
coefficients of $C\mathbf X$. Since $\sigma_B$ fixes $K$, this commutes
with applying $C$ over the polynomial ring. For each input variable,
the image under the coefficient map and the corresponding entry of
$B\mathbf X$ agree after truncation at $n$: their coefficients below
$n$ agree by the definition of $\sigma_B$. The action of $C$ respects
this truncated equality, so coefficient $j<n$ is the one from
$C(B\mathbf X)$. Thus the algebra maps compose as

$$
\sigma_B\circ\sigma_C=\sigma_{CB},
$$

with the matrix factors in the opposite order. No equality of the
untruncated vectors is needed.

The [identity and injectivity lemmas](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L113-L126)
(`P.M93850 97–109`) first check $\sigma_I=\mathrm{id}$ on the
generators. When $\det B$ is a unit, $BB^{-1}=I$, so
$\sigma_{B^{-1}}\circ\sigma_B=\sigma_{BB^{-1}}=\mathrm{id}$. The
left inverse proves the injectivity used by the primitive lift.

#### Converting the integral grading to normalized Witt weight

The substitution proof grades $X_{\ell,j}$ by the integer $p^j$.
For an exponent vector $a$, write $d(a)=\sum_{\ell,j}a_{\ell,j}p^j$.
The name [`degreeFiltration`](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L20-L30)
(`P.M93850 14–23`) does not mean that its piece $F_N$ contains
all degrees at most $N$: it is the additive subgroup of polynomials
homogeneous of weighted degree $N$. Multiplying elements of $F_N$
and $F_M$ gives an element of $F_{N+M}$.

By the [coordinate weight definition](../Edition/P/CoordinateModels/W/WeightedWittCoordinatePolynomials.lean#L39-L41)
(`P.M36453 34–36`), the normalized weight of $X_{\ell,j}$ is
$p^{j+1}/p^n$ in either slot. In
[`index_weight_eq_scaled_weight`](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L33-L39)
(`P.M93850 26–32`), Lean compares the two finite support sums
term by term and factors out the common scalar:

$$
\operatorname{indexWeight}(p,1,a)=d(a)\frac{p}{p^n}.
$$

Thus [`totalDegree_le_of_mem_filtration`](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L41-L48)
(`P.M93850 34–41`) yields an equality of weights on the support,
despite the `le` in its name. For each $a$ with nonzero coefficient in
$P\in F_N$, homogeneity gives $d(a)=N$; the scaling identity then gives
normalized weight $Np/p^n$. This lets the substitution proof work in the
integral grading and return to `exactWeight` at the end.

#### From homogeneous coordinates to exact weight

The [input degree lemmas](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L50-L66)
(`P.M93850 43–57`) put constants in $F_0$ and Witt coefficient
$j$ of each $X_\ell$ in $F_{p^j}$. For $j<n$ the coefficient is a
generator of degree $p^j$; for $j\ge n$ it is zero. The
[filtered matrix action lemma](../Edition/Q/AdditionalResults/T/TeichmullerScalingAndFilteredWitt.lean#L228-L237)
(`Q.M31110 219–228`) gives the same degree condition for each row
of $B\mathbf X$: a lifted matrix entry has all coefficients in $F_0$,
so Witt multiplication by it leaves the degree parameter $1$ unchanged,
and the Witt sum of the row terms retains that parameter. Here
parameter $1$ means that coefficient $j$ lies in $F_{1\cdot p^j}$.
This is how
[`matrix_action_coord_homogeneous`](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L128-L135)
(`P.M93850 111–117`) shows that $\sigma_B(X_{\ell,j})$ is homogeneous
of the same degree as $X_{\ell,j}$.

For a monomial $cX^a$, the
[monomial lemma](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L137-L148)
(`P.M93850 119–130`) expands its image as $c$ times the product
of the substituted generators raised to their exponents. Each power
contributes $a_{\ell,j}p^j$ to the degree, and $c$ contributes zero,
so the product is homogeneous of degree $d(a)$.
[`matrix_action_preserves_weight`](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L150-L159)
(`P.M93850 132–140`) writes $Q$ as a sum over its support. If $Q$
has exact weight $\gamma$, the scaling identity puts the image of
each supported monomial in the same `exactWeight` submodule at
$\gamma$. Closure under sums gives the result for $\sigma_B(Q)$.
This part uses no invertibility of $B$; invertibility is needed for
injectivity, not for membership in the submodule.

#### Transporting the first-slot weight ideal

For a Witt vector $f$ with polynomial coefficients, let
$\operatorname{ev}_f$ denote evaluation of a one-slot coordinate
polynomial at the first $n$ coefficients of $f$.
[`weightIdeal2`](../Edition/P/Roth/B/BinaryWittAuxiliaryConstructionCriteria.lean#L26-L28)
(`P.M58536 20–22`) takes the ideal span of the images
$\operatorname{ev}_f(P)$ for $P$ in the one-slot `weightAtLeast`
submodule at $t$. The bound $t$ is imposed on $P$ before evaluation.

The [evaluation lemmas](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L161-L175)
(`P.M93850 142–152`) first check on the one-slot generators that
$\sigma_B\circ\operatorname{ev}_{X_0}=\operatorname{ev}_{(B\mathbf X)_0}$.
Indeed, a generator in position $j$ goes to $X_{0,j}$ under
$\operatorname{ev}_{X_0}$, then to coefficient $j$ of $(B\mathbf X)_0$
under $\sigma_B$. Expanding the two-term matrix row identifies
$(B\mathbf X)_0$ with $L=B_{00}X_0+B_{01}X_1$, with matrix entries
lifted to the Witt vectors over the coordinate ring.

In [`matrix_action_bound`](../Edition/P/Roth/W/WittMatrixActionWeightFiltration.lean#L177-L194)
(`P.M93850 154–167`), Lean proves the source ideal is contained in the
comap of the target ideal along $\sigma_B$. For a source generator
$g=\operatorname{ev}_{X_0}(P)$, the same witness $P$ gives
$\sigma_B(g)=\operatorname{ev}_L(P)$, a target generator at the same
$t$. Checking this on generators suffices for the ideal inclusion by
`Ideal.span_le`. This transports ideal membership without requiring
the linear form to be homogeneous in the first-slot weight alone.
For the matrix with first row $(\alpha,\beta)$ and unit determinant,
`primitive_lift_exists` packages this transport together with
injectivity and preservation of exact total weight.

### The auxiliary construction at depth two

#### Choosing the parameters without a lattice count

In this section $d$ is the degree of the binary form $F$, rather than
the degree of the univariate polynomial in the Ridout statement. Put
$\beta=1/(t+1)$, $k=\operatorname{truncatedAuxDegreeBound}(2,d,t)$ and
$r=\operatorname{factorGroupingRadius}(2,d,t)$.
[`depth_two_parameter_choice`](../Edition/P/Roth/D/DepthTwoParameterChoice.lean#L13-L41)
(`P.M91274 8–36`) chooses

$$
t_0=\nu=2(3d+4)(t+1),\qquad
a=d+\nu+2,\qquad K=a^3,\qquad h=1,\qquad
e=\left\lceil\sqrt{2d}\,(\nu+\tfrac12)+1\right\rceil.
$$

The ceiling makes $e$ large enough for the root approximation certificate.
Its upper bound $e<\sqrt{2d}(\nu+1/2)+2$, together with
$\sqrt{2d}\le 2d$, gives $e\le2d(\nu+1)+2$. Lean bounds this by $2a^2$
and then shows $K+e\le a^8$.
The [depth-two degree budget](../Edition/P/Roth/D/DepthTwoParameterChoice.lean#L42-L67)
(`P.M91274 37–62`) has the summand
$(r^2+1)(\operatorname{rothIndexBound}(2,d,t)+a^8+1)$.
This covers $(r^2+1)(K+e)$ and gives $a^5\le k$.
The same estimate also pays for $8d(d+1)\le k$ and
$4(d+2)/k\le1$ via bounds by $a^3$.

The [last parameter inequality](../Edition/P/Roth/D/DepthTwoParameterChoice.lean#L68-L98)
(`P.M91274 63–93`) converts the ceiling's upper bound into
$e+3+4(d+2)/k\le(\kappa+\beta)(\nu-2)$. Replacing
$\sqrt{2d}(\nu+1/2)$ by $\sqrt{2d}(\nu-2)$ costs
$\tfrac52\sqrt{2d}\le5d$, and the other terms cost at most $6$.
The term $\beta(\nu-2)=2(3d+4)-2/(t+1)\ge6d+6$ covers this loss,
while $\sqrt{2d}\le\kappa$ covers the main term. Finally
$r=4(d+1)(t+1)$ gives $\beta r=4(d+1)$, the radius inequality
for $n=2$.

#### Getting a nonvanishing binary certificate at a good prime

Before choosing the point or the prime, the
[depth-two construction](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryConstruction.lean#L71-L90)
(`P.M78530 65–84`) takes a nonzero bad-prime integer $\Delta$
from the good-reduction bound at weights $(1,1)$. To fit its height into
$k(1+\log\operatorname{binaryCoeffNorm} F)$, Lean first removes the
maximum with $1$ in the norm bound: $F(1,0)\ne0$ implies that $F$
has a nonzero integer coefficient, hence its norm is at least $1$.
It then uses the numerical budget $8d(d+1)\le k$.

At a prime $p>k$ with $p\nmid xyF(x,y)\Delta$, the
[certificate call](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryConstruction.lean#L91-L106)
(`P.M78530 85–100`) uses $a^5\le k$ to obtain $a^5<p$
and $d<p$. Since $p\nmid\Delta$, the latter inequality gives good
reduction. The resulting
[`RootApproxCertificate`](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryComponents.lean#L17-L27)
(`P.M25128 11–21`) has the form
$\mathcal A=\operatorname{Frob}(Y)^K B$, where $\operatorname{Frob}(Y)$
is the Witt Frobenius substitution of the second variable. It has
exact weight $E\le K+e$, with $B$ of weight at most $E-K$.

In the [certificate proof](../Edition/P/Roth/R/RootApproxCertificateComponents.lean#L98-L142)
(`P.M02504 92–136`), the auxiliary polynomial gives $B$ by reindexing,
and its degree bound divided by $p$ pays for the weight beyond $K$.
The expansion for a Frobenius power $K'\le K$ expresses
$\operatorname{Frob}(Y)^{K'}B$ using products of the zeroth and first
coefficients of the Witt evaluation of $F$. Every such product has
one-slot weight $\nu$: the exponents are $p(\nu-j)$ and $j$, and
the two weights are $1/p$ and $1$. This puts $\mathcal A$ in the
weight ideal of $F$ at $\nu$. Finally the evaluation of the Frobenius
factor is nonzero because $p\nmid y$, and $B$ has nonzero evaluation
by the auxiliary polynomial's pairing condition.

#### Replacing the certificate by a weighted graph representative

Put $R=r^2+1$ and let $J_b$ denote the product of the relation space
at degree bound $b$ with the weight-at-most-$b$ submodule of the
factor-system ring. The [graph approximation](../Edition/P/Roth/B/BoundedGraphApproximation.lean#L18-L64)
(`P.M04727 12–58`) starts with a homogeneous lift $Q$ of
$\mathcal A$ and splits its support according to whether the weight
in the auxiliary graph slot is at least $1$. The substitution sends
that slot to the coefficients of the graph relation, so the part
with weight at least $1$ lands in $J_b$. The image of the part
with auxiliary weight less than $1$ is the representative $P$.
The lift has combined weight at least $\nu$ in the auxiliary and
value slots, so in the latter part the value slot already has
weight at least $\nu-1$. The substitution preserves this lower bound
by leaving that slot in place.

The [application at depth two](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryConstruction.lean#L107-L119)
(`P.M78530 101–113`) takes $b=K+e$, not the full budget $k$.
By the [graph approximation specification](../Edition/P/Roth/F/FactorAuxiliaryAndCountingReductions.lean#L65-L77)
(`P.M04309 60–72`), $P$ then has total weight at most $K+e$,
value-slot weight at least $\nu-1$ and $\tau$-weight at most

$$
\lambda\big((1+s)E-(\nu-1)((1+s)d-M)\big).
$$

Both upper bounds are weakened for the final witness: $K+e\le k$
for total weight, and $E\le K+e$ for the $\tau$-bound since
$\lambda(1+s)\ge0$. The difference $\operatorname{rename}(\mathcal A)-P$
lies in $J_{K+e}\subseteq J_k$. Lean gets this inclusion by enlarging
the weight bound in each factor of the submodule product. It retains
the original total bound $K+e$ on $P$ as well, for the group-power
constraints.

#### Imposing the factor powers on the graph representative

The [factor constraints](../Edition/P/Roth/T/TruncatedCountingAuxiliaryFramework.lean#L45-L51)
(`P.M77217 39–45`) at level zero ask for powers of the cofactor
slot $Y_c$ and of the group slots $U_j$, where $0\le j<R$. The
prescribed exponents are $K$ for $\operatorname{Frob}(Y_c)$ and
$(j-1)(\nu-2)$ for $\operatorname{Frob}(U_j)$, with subtraction
in $\mathbb N$. The other base constraint at this level has exponent
zero. The proof establishes the power conditions up to the relation
space, not literal divisibility of $P$.

For the cofactor constraint, the
[Frobenius power reduction](../Edition/P/Roth/F/FrobeniusPowerFactorReduction.lean#L66-L102)
(`P.M49727 61–97`) uses the relation
$\rho=\operatorname{Frob}(Y)-\operatorname{Frob}(Y_c)\operatorname{Frob}(Y_d)$,
where $Y_d$ is the divisor slot. In the expansion of
$(\operatorname{Frob}(Y)-\rho)^K$, the term with no $\rho$ is
$\operatorname{Frob}(Y)^K$. After multiplication by the renamed
$B$, every term with a positive power $\rho^i$ belongs to $J_k$:
the relation factor has weight $i$, and the remaining factor has
weight at most $(K-i)+(k-K)$. This gives the desired cofactor
power modulo $J_k$. The
[depth-two application](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryConstruction.lean#L120-L135)
(`P.M78530 114–129`) obtains the required weight bound $k-K$ on
$B$ from $E-K\le k-K$, then transfers the result from
$\operatorname{rename}(\mathcal A)$ to $P$ by subtracting their
difference in $J_k$.

For the group powers, the
[depth-two weight checks](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryConstruction.lean#L136-L148)
(`P.M78530 130–142`) use $(j+1)(K+e)\le R(K+e)\le k$
and rewrite the value-slot minimum $\nu-1$ as
$(\nu-2)+1$. These are the side inequalities for the group-power
reduction with $g=\nu-2$, in addition to depth positivity and
the total bound $K+e$ on $P$. In the
[final constraint check](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryConstruction.lean#L153-L164)
(`P.M78530 147–158`), Lean combines the cofactor and group cases
with the base exponent-zero case, where the Frobenius power is $1$
and the total bound $k$ on $P$ suffices.

#### Evaluating the representative and closing the depth-two branch

At the integer factor-system point, the
[relation check](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryConstruction.lean#L34-L61)
(`P.M78530 28–55`) proves all relations vanish before passing to
Witt coordinates. The value slot is $F(x,y)$ by evaluation after
renaming, and the divisor and cofactor slots multiply to $y$
by the splitting theorem and $y>0$. In the group indexed by $j$,
the grouping theorem gives $U_j^j\mid F(x,y)$; the other slot is
the exact quotient, so their product recovers the value slot.

[`relation_ideal_vanishes`](../Edition/P/Roth/W/WittRelationIdealVanishing.lean#L50-L67)
(`P.M13869 44–60`) sends each Witt coefficient of an evaluated
relation to zero. The relation-space weight is measured in the
relation coordinates before substitution. Its lower bound of $1$
rules out a constant term, so the polynomial vanishes when those
coefficients are set to zero. Multiplying by the other weight-bounded
factor still evaluates to zero, placing $J_k$ in the kernel. The
[evaluation compatibility lemma](../Edition/P/Roth/F/FactorSystemEvalCompat.lean#L14-L24)
(`P.M32421 9–19`) checks that the two renamed binary variables still
evaluate to the Witt coordinates of $x,y$. Hence
[`depth_two_factor_aux_of_estimates` at the point](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryConstruction.lean#L149-L152)
(`P.M78530 143–146`) uses $\operatorname{rename}(\mathcal A)-P\in J_k$
to conclude that $P$ has the same nonzero evaluation as $\mathcal A$.
This is why replacing the certificate by $P$ does not lose the
nonvanishing witness.

The [component assembly](../Edition/P/Roth/D/DepthTwoFactorAuxiliaryComponents.lean#L53-L59)
(`P.M25128 47–53`) takes $h,e,\nu$ from the parameter theorem
and passes its bounds, including $R(K+e)\le k$ and $2\le r$, to the
uniform auxiliary construction. It returns the factor parameter
conditions and the uniform nonvanishing bound together.
[`depth_two_factor_aux_exists`](../Edition/P/Roth/M/MainBoundsAssembly.lean#L56-L58)
(`P.M24323 50–52`) supplies those components to produce the depth-two
existence theorem used in the binomial and square-root alternatives
above.

## Where the explicit constant enters

The working cutoff is defined in `P.M77217 14–17`. `P.M59793 39–49`
bounds $2^{2(n-1)}$ by $b$, and `P.M59793 58–79` compares the full
working cutoff with $C$. The final step uses monotonicity in the threshold
since $1+\log L+\sigma$ is nonnegative (`P.M59793 8–20`).

## Tracing the three chains in full

Three computations are compressed above: $f\mapsto G=XYF$ with the primes of $S$ removed from $mxy$; the derivation of $y^{-2-\varepsilon}<eP_S$ from the split estimate; and domination of the working cutoff by $C=2^{(z+2)^{16000}}$. Each is traced in the reading edition (archive range alongside).

### From $f$ to $G=XYF$, and removing the primes of $S$

The [homogenization](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L16-L17)
(`homogenize5`, `w946152`, `P.M56035 10–11`) is
$F(X,Y)=\sum_{i\in\operatorname{supp}f}f_iX^iY^{d-i}$, with
[value the expected sum](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L32-L34).
Casting to any field $K$ ($y\ne0$ in $K$, $\deg f\le d$) gives
$F(x,y)=y^df_K(x/y)$
([`cast_eval_homogenize_eq_mul_eval_div`](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L36-L48)).

The norm is preserved exactly:
$\operatorname{binaryCoeffNorm}F=L$. The
[coefficient formula](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L60-L61)
gives $f_k$ at $\operatorname{single}_0(k)+\operatorname{single}_1(d-k)$,
and [`padded_tensor_homogenize`](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L78-L101)
shows $i\mapsto\operatorname{single}_0(i)+\operatorname{single}_1(d-i)$
injective (evaluate a `Finsupp` at $0$), the support of $F$ in its image,
and `sum_subset`/`sum_image` reindexing the sum to $\sum_i|f_i|$;
homogeneity is [`homogenize_is_homogeneous6`](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L103-L111).

The augmented form
[`augmentedHomogenization`](../Edition/P/Roth/R/RidoutReductionConditions.lean#L17)
(`w742595`, `P.M61493 11`) is $F\cdot X_0X_1$; its target
([`AugmentedHomogenizationProperties`](../Edition/P/Roth/R/RidoutReductionConditions.lean#L21-L23),
`w659245`, `P.M61493 15–17`) says: $\deg f=d$, $d\ge2$, $f$ irreducible
over $\mathbb Q$ imply $G=XYF$ squarefree homogeneous of degree $d+2$
with the same norm $L$.

Squarefreeness comes first for $F$ over $\mathbb Q$
([`squarefree_map_homogenize_of_irreducible`](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L134-L136),
`P.M56035 128–198`). Under `binaryFinSuccEquiv` (`finSuccEquiv ℚ 1`),
$F$ becomes $P$ with coefficient $C(f_i)X_1^{d-i}$ of $X^i$, writing $X_1$ for the remaining variable
([lines 142–154](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L142-L154)),
unit leading coefficient $C(f_d)$, and $X_1\mapsto1$ recovering
$f_{\mathbb Q}$ ([lines 155–177](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L155-L177)).
If $a^2\mid F$ then $A^2\mid P$ with $A$ of unit leading coefficient, so
specialization preserves degree and $A_{\rm spec}^2\mid f_{\mathbb Q}$;
irreducibility forces $a$ a unit
([lines 178–204](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L178-L204)).

Then $X_0,X_1\nmid F$: $F(1,0)=f_d$
([`eval_one_zero_homogenize_binary`](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L18-L27),
`P.M47374 12–21`), $F(0,1)=f_0$
([`eval_zero_one_homogenize_binary`](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L29-L37),
`P.M47374 23–31`), and $f_0\ne0$
([`coeff_zero_ne_zero_of_irreducible`](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L44-L56),
`w212696`, `P.M47374 38–50`): $f_0=0$ gives $X\mid f_{\mathbb Q}$, hence
$d=1$, contra $d\ge2$. In the main proof
([`augmented_homogenization_properties`](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L58-L102),
`w328592`, `P.M47374 52–96`), $X_0\nmid F$ follows from $F(0,1)=f_0\ne0$
([lines 81–85](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L81-L85));
$X_1\nmid FX_0$ since evaluation at $(1,0)$ kills both $X_1\mid F$
($f_d\ne0$) and $X_1\mid X_0$ ([lines 86–93](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L86-L93)).
Two `squarefree_mul_iff` steps give $FX_0X_1$ squarefree
([lines 94–97](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L94-L97));
homogeneity is $d+1+1=d+2$ ([lines 70–74](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L70-L74)),
and `support_mul_X`/`coeff_mul_X` keep the norm unchanged
([lines 98–102](../Edition/P/Roth/A/AugmentedHomogenizationProperties.lean#L98-L102)).

Values: $G(x,y)=F(x,y)xy$
([`eval_form_eq_mul_xy`](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L16-L18),
`w955431`, `P.M29870 11–13`), and $F(x,y)\ne0$ for $y\ne0$
([`eval_homogenize_ne_zero_of_irreducible`](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L206-L221),
`P.M56035 200–215`): else $f_{\mathbb Q}$ has root $x/y$, forcing degree
$1<d$. Since $x\ne0$ as well, $G(x,y)\ne0$.

For nonzero integers $m,x,y$ and a finite set of primes $S$, the two estimates are packaged as
[`PadicProductLogBounds`](../Edition/P/Roth/R/RidoutReductionConditions.lean#L25-L29)
(`w508174`, `P.M61493 19–23`):
$V_S(mxy)\le\log|m|+\log|x|+\log|y|+\log P_S$ and $1/(|x||y|)\le P_S$.
Tools: $\log|z|_l=-v_l(z)\log l$ ([`log_padic_norm_int`](../Edition/P/Roth/P/PadicProductLogBounds.lean#L13-L19), `w845451`, `P.M95698 8–14`) and $\log n=V_S(n)+\sum_{l\in S}v_l(n)\log l$ ([`log_nat_split_finset`](../Edition/P/Roth/P/PadicProductLogBounds.lean#L21-L33), `w850690`, `P.M95698 16–28`). The proof
([`padic_product_log_bounds`](../Edition/P/Roth/P/PadicProductLogBounds.lean#L35-L89),
`w629130`, `P.M95698 30–84`) expands
$\log P_S=-\sum_{l\in S}(v_l(x)+v_l(y))\log l$
([lines 39–52](../Edition/P/Roth/P/PadicProductLogBounds.lean#L39-L52)),
uses $\log|z|=V_S(z)+\sum_{l\in S}v_l(z)\log l$, $V_S(z)\ge0$
([lines 54–58](../Edition/P/Roth/P/PadicProductLogBounds.lean#L54-L58)),
and additivity $v_l(mxy)=v_l(m)+v_l(x)+v_l(y)$
([lines 63–69](../Edition/P/Roth/P/PadicProductLogBounds.lean#L63-L69)).
Dropping the $m$-terms over $S$
([lines 70–78](../Edition/P/Roth/P/PadicProductLogBounds.lean#L70-L78))
and splitting $\log|mxy|$
([lines 79–84](../Edition/P/Roth/P/PadicProductLogBounds.lean#L79-L84))
yields the first bound by `linarith`: the logarithmic $S$-parts of $x,y$ sum
to $-\log P_S$, so subtracting them contributes $+\log P_S$. The second compares logs with $V_S\ge0$
([lines 85–89](../Edition/P/Roth/P/PadicProductLogBounds.lean#L85-L89)).
At $m=F(x,y)$
([lines 170–178](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L170-L178),
`P.M29870 165–173`) this is $V_S(G(x,y))\le\log|F(x,y)|+\log|x|+\log y+\log P_S$ and $\log P_S\ge-\log|x|-\log y$.

### The Ridout implication in `P.M29870`

[`truncated_bound_to_ridout_of`](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L111-L112)
(`w477964`, `P.M29870 106–107`) takes exactly the two propositions
above; [`truncated_bound_to_ridout`](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L274) (`w231124`, `P.M29870 269`) feeds it `augmented_homogenization_properties` and `padic_product_log_bounds`. With
$n=12(\lfloor\log_2(d+2)\rfloor+1)(t+1)^2+2$ and step $s=12t+11$
([`chernoffDimensionParameter`/`chernoffStepParameter`](../Edition/P/Roth/B/BinaryFormGrowthBoundFramework.lean#L31-L36),
`w591814`, `w149115`, `P.M10391 25–27`), set $\varepsilon=1/(t+1)$,
$\kappa=2+2\varepsilon/3$, $\beta=\varepsilon/12$:
$2/(3(t+1))=2\varepsilon/3$, $1/(12t+12)=\varepsilon/12$,
$0<\varepsilon\le1$, $\varepsilon(t+1)=1$
([lines 134–141](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L134-L141)).

The cutoff
`(d+6)(C n (d+2) s + 8(d+4)(t+1)) + 6(t+1)n`
([`ridoutHeightBound`](../Edition/P/Roth/T/TruncatedCountingAuxiliaryFramework.lean#L22-L23),
`w591566`, `P.M77217 16–17`; unfolded at
[lines 144–146](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L144-L146))
dominates $C n (d+2) s$ ([lines 147–151](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L147-L151)).
Hence the hypothesis $\text{cutoff}\cdot(1+\log L+\sigma)\le\log y$ gives $(8(d+6)(d+4)+6n)(1+\log L+\sigma)\le\varepsilon\log y$
([`hCoeffBound`, lines 152–165](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L152-L165),
`P.M29870 147–160`), since $\varepsilon(t+1)=1$ absorbs the
$8(d+4)(t+1)$ and $6(t+1)n$ terms; also $\log2+\log L<\varepsilon\log y$
([lines 166–169](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L166-L169)).

$e=|\alpha-x/y|>0$ precedes all logs of $e$
([lines 184–187](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L184-L187)):
$e=0$ forces $F(x,y)=0$. The goal
$\log y\cdot(-2-\varepsilon)<\log(eP_S)$ becomes
$y^{-2-\varepsilon}<eP_S$ by
[`rpow_lt_of_log_mul_lt2`](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L20-L23)
(`w736692`, `P.M29870 15–18`).

**Close regime $e\le1$.** $\log y,\log|x|\le H:=\log\max(|x|,y)$
([lines 192–194](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L192-L194)).
The split estimate applies to $G$: rewriting
$\operatorname{binaryCoeffNorm}G=L$,
$C n (d+2) s\,(1+\log L)\le\text{cutoff}\cdot(1+\log L+\sigma)\le\log y\le H$
([`hRidoutBound`, lines 195–201](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L195-L201)),
with $x,y$ coprime, $G(x,y)\ne0$, $2\le n$ and admissibility from
`simpleOrSqrt_approximationDepth` ([lines 202–208](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L202-L208)).
Rewriting $G(x,y)=F(x,y)xy$, $\kappa=2+2\varepsilon/3$,
$\beta=\varepsilon/12$ makes the left side $(d-5\varepsilon/6)H$
([lines 209–211](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L209-L211)).

$|\alpha|\le L$ ([line 182](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L182))
plus $e\le1$ give $|x/y|\le L+1$
([lines 212–215](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L212-L215)).
The Lipschitz bound $|u^i-v^i|\le iR^i|u-v|$ ($1\le R$, $|u|,|v|\le R$), by
induction from $u^{i+1}-v^{i+1}=u(u^i-v^i)+v^i(u-v)$
([`abs_pow_sub_pow_le_mul_abs_sub`](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L273-L294),
`P.M56035 267–288`), summed with $i\le d$ and $R^i\le R^d$ (using $1\le R$), gives
$|f(u)-f(v)|\le dLR^d|u-v|$
([`abs_eval_sub_eval_le_mul_abs_sub`](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L296-L320),
`P.M56035 290–314`). At $u=x/y$, $v=\alpha$, $R=L+1\ge1$:
$|F(x,y)|\le y^ddL(L+1)^de$
([lines 216–221](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L216-L221)),
and logs split into

$$
\log|F(x,y)|\le d\log y+K+\log e,\quad
K=\log d+\log L+d\log(L+1)
\quad\text{([lines 226–231](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L226-L231))}.
$$

The cutoff pays for $K+(n-1)\sigma\le\varepsilon\log y/6$
([lines 232–249](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L232-L249),
`P.M29870 227–244`): $\log d\le d-1$, $\log(L+1)\le1+\log L$ (from
$L+1\le2L$), $(n-1)\le n$, $12d\le8(d+6)(d+4)$ and nonnegative cross
terms close by `linarith` against `hCoeffBound`.

Assembly is
[`exponent_inequality_assembly`](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L25-L30)
(`w635714`, `P.M29870 20–25`): with $a=\log y$, $h=H$,
$\mathrm{off}=V_S(G(x,y))$, $l_F=\log|F(x,y)|$, $N=n-1$,

$$
\begin{aligned}
(d-\tfrac{5\varepsilon}6)h&<\mathrm{off}+N\sigma
\le l_F+\log|x|+a+\log P_S+N\sigma\\
&\le da+K+\log e+h+a+\log P_S+N\sigma
\le (d+1+\tfrac\varepsilon6)a+h+\log(eP_S).
\end{aligned}
$$

Thus $(d-1-\frac{5\varepsilon}6)h<(d+1+\frac\varepsilon6)a+\log(eP_S)$;
and $(d-1-\frac{5\varepsilon}6)(h-a)\ge0$ ($d\ge2$, $\varepsilon\le1$)
gives $(d-1-\frac{5\varepsilon}6)a$ below the left side, i.e.
$a(-2-\varepsilon)<\log(eP_S)$. Instantiation:
([lines 250–251](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L250-L251)).

**Far regime $e>1$.** Only $\log P_S\ge-\log|x|-\log y$ and, for
$|x|>2Ly$, the reverse triangle inequality are used. Aim at
$-(\log2+\log L)-2\log y\le\log e+\log P_S$
([lines 255–256](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L255-L256));
with $\log2+\log L<\varepsilon\log y$ this is the goal by `linarith`
([line 271](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L271)).
If $|x|\le2Ly$, $\log|x|\le\log(2L)+\log y$ and $\log e>0$ suffice
([lines 257–260](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L257-L260)).
Else $|\alpha|\le L\le|x|/(2y)$ and $\big||x/y|-|\alpha|\big|\le e$ give $|x|/(2y)\le e$, so $\log e+\log P_S\ge-\log2-2\log y$
([lines 261–270](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L261-L270)).

Three helpers above were used at their statements. Their proofs are short.

The root bound $|\alpha|\le L$ is
[`abs_root_le_coefficient_norm`](../Edition/P/Roth/H/HomogenizedRootApproximation.lean#L228-L271)
(`w529157`, `P.M56035 222–265`). If $|\alpha|\le1$ there is nothing to
prove, since $L\ge1$. Otherwise split the leading term off
$f(\alpha)=0$. The leading coefficient is a nonzero integer, so its
absolute value is at least one.

That gives $|\alpha|^d\le|\sum_{i<d}f_i\alpha^i|$. The triangle
inequality bounds the sum by $\sum_{i<d}|f_i||\alpha|^{d-1}$, using
$|\alpha|>1$ and $i\le d-1$ for every remaining index. The coefficient
sum is at most $L$. Cancelling $|\alpha|^{d-1}>0$ leaves $|\alpha|\le L$.

The floor $1\le L$ comes from
[`one_le_padded_tensor_of_ne_zero2`](../Edition/P/Roth/N/NonzeroBinaryFormNorm.lean#L13-L23)
(`w981920`, `P.M30919`). A nonzero integral form has a nonzero
coefficient. That coefficient contributes at least one to the sum of
absolute coefficients. Every other term is nonnegative. The guide
reaches $L$ through the norm preservation
$\operatorname{binaryCoeffNorm}F=L$ and $F(x,y)\ne0$, so $F\ne0$ applies.

The logarithm step is
[`rpow_lt_of_log_mul_lt2`](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L20-L23)
(`w736692`, `P.M29870 15–18`). For positive $y$ and $B$,
$\log y\cdot e<\log B$ gives $y^e<B$. The proof writes $y^e$ as
$\exp(e\log y)$ and $B$ as $\exp(\log B)$. Strict monotonicity of the
exponential finishes it. Here the exponent is $-2-\varepsilon$ and $B$ is
$|\alpha-x/y|P_S$, positive because the distance and the local product are.

### From the working cutoff to the explicit constant

[`truncatedBoundToRidout`](../Edition/P/Roth/T/TruncatedCountingAuxiliaryFramework.lean#L128)
(`P.M77217 122`) says a split bound for `SimpleOrSqrtKappa` with constant $C$ yields Ridout
with cutoff $\operatorname{ridoutHeightBound}C$. The explicit chain
realizes it at $C=\operatorname{truncatedCountHeightBound}B$ as the
fourth component of a five-tuple
([`explicit_bounds_of_reductions`](../Edition/P/Roth/R/ReductionChainToMainBounds.lean#L161-L171),
`w128601`, `P.M41319 155–165`):
$\langle h,hs,h_{\rm cons}\,\_\,hs,hR\,\_\,(\text{split-mono }hK\,hs),hA\,\_\,(\text{radical-mono }hK\,h)\rangle$,
so `.2.2.2.1` is the $hR$ component.
[`constant_chain_bounds`](../Edition/P/Roth/D/DiophantineConstantChainAssembly.lean#L28-L32)
(`w925279`, `P.M86714 22–26`) is the same for any
`uniformIntegerVanishing B`, with `truncated_bound_to_ridout` as $hR$.

Dominating the working cutoff uses
[`explicitRidoutConstant`](../Edition/P/Roth/E/ExplicitRidoutConstantBound.lean#L12)
(`w121076`, `P.M59793 6`), $C=2^{((d+t+2)^b+2)^{16000}}$,
$b=(2d+4)^{24(t+1)^2+2}$ (right-associated, §1). Monotonicity finishes:
pointwise $C_0\le C_0'$ ($d\ge2$) transfers Ridout bounds
([`ridout_with_mono`](../Edition/P/Roth/E/ExplicitRidoutConstantBound.lean#L21-L26),
`w363436`, `P.M59793 15–20`), since $1+\log L+\sigma\ge0$
([`log_coefficient_norm_nonneg`](../Edition/P/Roth/E/ExplicitRidoutConstantBound.lean#L14-L19),
`w793198`, `P.M59793 8–13`).

Numerically, $2^{2(n-1)}\le b$
([`ridout_exponent_power_bound`](../Edition/P/Roth/E/ExplicitRidoutConstantBound.lean#L45-L55),
`w460085`, `P.M59793 39–49`): with $r=\lfloor\log_2(d+2)\rfloor+1$,
$2^r\le2(d+2)=2d+4$ (`Nat.pow_log_le_self`) and
$2(n-1)=24(t+1)^2r+2$, so
$2^{2(n-1)}=(2^r)^{24(t+1)^2}\cdot4\le(2d+4)^{24(t+1)^2}(2d+4)^2=b$.
With `Poly y e a := a ≤ (y+2)^e`, `ExpPoly y e a := a ≤ 2^(y+2)^e`
([lines 11–12](../Edition/P/Arithmetic/E/ExplicitExponentialConstantBounds.lean#L11-L12)),
$\operatorname{rothBaseParameter}(n,d+2,s)+1\le(d+t+2)^{30}$
([`ridout_base_succ_poly_bound`](../Edition/P/Roth/E/ExplicitRidoutConstantBound.lean#L28-L43),
`w261784`, `P.M59793 22–37`) raised to $2^{2(n-1)}\le b$ inside
$\operatorname{certificateDegreeBound}(2(n-1))\,N=(N+1)^{2^{2(n-1)}}$
([definition](../Edition/P/Roth/B/BinaryFormGrowthBoundFramework.lean#L16),
`w858573`, `P.M10391 11`) gives `Poly z 30 _`, $z=(d+t+2)^b$:
enlarge exponent (`Nat.pow_le_pow_right`), commute powers
(`pow_right_comm`) to $z^{30}\le(z+2)^{30}$
([`certificate_degree_poly_bound`](../Edition/P/Roth/E/ExplicitRidoutConstantBound.lean#L57-L62),
`w748045`, `P.M59793 51–56`).

[`default_ridout_const_le_explicit`](../Edition/P/Roth/E/ExplicitRidoutConstantBound.lean#L64-L85)
(`w757078`, `P.M59793 58–79`) uses $d+t+2\le z$, generalizes
$(d+t+2)^b$ to $z$, unfolds `ridoutHeightBound`,
`truncatedCountHeightBound`, `rothIndexBound`, `hTwoBound`, and closes
the `ExpPoly z 16000 _` goal (bound $\le2^{(z+2)^{16000}}$) by
`ExpPoly.mono` from the certificate bound and `Poly z 1 d/t/log₂(d+2)`.
Then [`ridout_with_explicit_constant`](../Edition/P/Roth/E/ExplicitRidoutConstantBound.lean#L87-L88)
(`w079463`, `P.M59793 81–82`) is `ridout_with_mono` applied to
`(constant_chain_bounds uniform_integer_vanishing_default).2.2.2.1`,
and the adapter checks five definitions by `rfl` and the entire target by one further `rfl`
([`EffectiveRidoutProved`](../Edition/Statements/EffectiveRidoutProved.lean#L9-L22))
against [`Statements.EffectiveRidout`](../Edition/Statements/EffectiveRidout.lean#L30-L51).

References give inclusive lines in the Alpöge–Anonymous–Claude archive
`project-03`. With the sources available, use the
[inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-03 P.M29870
python3 scripts/inventory.py --read . project-03 P.M29870 | cat -n | sed -n '185,246p'
```

This walkthrough traces the source without rebuilding Lean or independently
checking the imported binary-form theorem.
