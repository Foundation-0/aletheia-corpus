# Skolem’s problem and the first zero

A late zero can have two explanations. The entire residue class may vanish, or there may be an exceptional cancellation.
The central estimate in this proof rules out exceptional cancellations beyond a computable threshold.
One additional period then suffices to search for a first zero.

The [entry point](../EntryPoints/project-03/SkolemProblem.lean#L78-L100) collects seven results from the Alpöge–Anonymous–Claude archive `project-03`.
Write **S** for [`Statements.SkolemProblem`](../Edition/Statements/SkolemProblem.lean). Its conjunction ([**S** 172–179](../Edition/Statements/SkolemProblem.lean#L172-L179)) has three themes.

| Clauses | Input | Conclusion |
| --- | --- | --- |
| 1, 2 | Two lists of integers | Decide existence of a zero and compute a finite description of all zeros |
| 3, 4, 6 | Order $N$ and size bound $M$ | Explicit computable bound on a first zero, and periodicity of the zero predicate beyond the bound |
| 5, 7 | Simple recurrence in the second convention below | Decide nonnegativity, with explicit thresholds for eventual and global nonnegativity |

This guide follows the source and identifies where it imports its arithmetic estimates. It does not independently verify the estimates or run the algorithms.
Line numbers printed in the text are inclusive `project-03` archive lines; each reading-edition link jumps to the matching lines in `Edition/`, where most files carry an opening header and occasional wrapped lines.

## Which way does the coefficient list go?

For zero detection let $N$ be the length of the coefficient list $c$ and store a window of $N$ consecutive terms.
The state shifts left and appends

$$
u_{m+N}=\sum_{i=0}^{N-1}c_i u_{m+N-1-i}.
$$

This is `Fin.rev` in [**S** 20–33](../Edition/Statements/SkolemProblem.lean#L20-L33). The initial list is read with a default of zero and only its first $N$ positions matter.
When $N=0$ the sequence is identically zero. No separability or nonzero constant term is required.

The sign questions in [**S** 47–55](../Edition/Statements/SkolemProblem.lean#L47-L55) and [142–158](../Edition/Statements/SkolemProblem.lean#L142-L158) instead use
$u_{m+k}=\sum_{i<k}a_i u_{m+i}$, with a list promise of equal lengths.
For matching lengths, reverse the **coefficients** to describe the same sequence. Keep the initial terms in their original order.

For example, take coefficients `[2, -1]` and initial terms `[1, 0]`.

* The zero convention gives $1,0,-1,-2,-3,\ldots$ since $u_m=1-m$. The characteristic polynomial is $(X-1)^2$. The zero at $1$ is isolated.
* With the same lists the sign convention gives $1,0,2,-2,6,\ldots$ since $u_{m+2}=2u_m-u_{m+1}$.
* With coefficients `[-1, 2]` the sign convention gives the first sequence again. Its repeated root excludes it from the simple sign theorem here.

## The last coefficient may vanish

The proof works by induction on order in [`P.M55575 17–41`](../Edition/P/Roth/R/RecurrenceZeroBoundInduction.lean#L22-L46).
Suppose the order is $n+1$. If $c_n=0$, the oldest term plays no role in the next step.
The shifted sequence $v_j=u_{j+1}$ has order $n$ with coefficients $c_0,\ldots,c_{n-1}$ and initial terms $u_1,\ldots,u_n$.
[`P.M49425 21–48`](../Edition/P/Roth/R/RecurrenceLastCoefficientZero.lean#L27-L54) proves the shift identity, including the drop to order zero.

The induction needs a threshold that pays for the shift and a new period divisible by the previous period.
Both checks occur in [`P.M55575 25–36`](../Edition/P/Roth/R/RecurrenceZeroBoundInduction.lean#L30-L41).
For example, `[1, 0]` with initial terms `[0, 3]` gives $0,3,3,\ldots$. Dropping the initial term preserves the tail but loses a zero. The prefix search below keeps it.

## Splitting the nonsingular recurrence

Assume now that the order $N$ is positive and $c_{N-1}\ne0$.
Over the splitting field $K$ of $X^N-\sum_i c_i X^{N-1-i}$ the sequence has the form

$$
D u_j=\sum_i P_i(j)\alpha_i^j,\qquad D\ne0.
$$

[`P.M40951 11–21`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L16-L26) fixes the polynomial and notation. [`P.M24575 17–46`](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L22-L51) enumerates the distinct nonzero roots $\alpha_i$, records their multiplicities and uses interpolation to obtain $D$ and the $P_i$.
For a root of multiplicity $e_i$, a nonzero $P_i$ has degree below $e_i$.
[`P.M24575 47–80`](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L52-L85) checks the recurrence on the terms $j^h\alpha_i^j$ and uses agreement of the first $N$ terms.
The bounds on the algebraic integers and their conjugates are in [`P.M75280 59–68`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L65-L74).

The action of the Galois group on the roots gives $[K:\mathbb Q]\le N!$, and the roots generate $K$ ([`P.M50225 24–58`](../Edition/P/Roth/R/RecurrenceBoundFromRootCriterion.lean#L29-L63)).
Write $F=N!$ and

$$
L=\big((2F)^{F+1}\big)!.
$$

This is `skolemPeriod` in [**S** 57](../Edition/Statements/SkolemProblem.lean#L57) and [69–72](../Edition/Statements/SkolemProblem.lean#L69-L72).

### Why does the period contain a second factorial?

Let $d=[K:\mathbb Q]$ and let $w$ be the order of the torsion subgroup of
the units of $\mathcal O_K$. This group is cyclic, so $K$ contains a root
of unity of order $w$. Its cyclotomic polynomial is irreducible over $\mathbb Q$,
giving [$\varphi(w)\le d$](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L50-L59)
(`P.M67970 44–53`).

For each prime $p\mid w$, write $a+1$ for its multiplicity. Since
$\varphi(p^{a+1})$ divides $\varphi(w)$, the proof gets
[two bounds from one inequality](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L17-L38).

$$
p^a(p-1)\le d
\quad\Longrightarrow\quad
p\le d+1,\qquad p^{a+1}\le 2p^a(p-1)\le 2d.
$$

The first bound puts all the primes in $[1,d+1]$, so there are at most
$d+1$ factors in the [product of their prime powers](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L39-L48)
(`P.M67970 11–42`). The second bounds each factor by $2d$. Thus
$w\le (2d)^{d+1}\le (2F)^{F+1}$.

[Every root of unity in $K$](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L61-L73)
has order dividing $w$ (`P.M67970 55–67`). Taking the
[factorial of the upper bound](../Edition/P/Roth/R/RecurrenceZeroIndexAssembly.lean#L33-L39)
(`P.M28172 27–33`) turns the inequality into divisibility. We have $w\mid L$,
so $\zeta^L=1$ for every such root, with $L$ depending only on $N$.

For each $0\le r<L$, substitute $j=Lm+r$ and collect equal powers $b=\alpha_i^L$.

$$
D u_{Lm+r}=\sum_b Q_b(m)b^m,\qquad
Q_b(X)=\sum_{\alpha_i^L=b}\alpha_i^r P_i(LX+r).
$$

[`P.M10217 48–68`](../Edition/P/Roth/E/ExponentialPolynomialProgressionBounds.lean#L53-L73) drops identically zero $Q_b$. Distinct remaining bases have no root of unity as their quotient.
Indeed, if $(\alpha_i^L/\alpha_j^L)^h=1$ for some positive $h$, then $\alpha_i/\alpha_j$ is torsion, so already $\alpha_i^L=\alpha_j^L$.

## Why a sufficiently late zero forces the entire class to vanish

Read [`P.M75280 92–104`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L98-L110) for the precise implication. Its proof is `w366719` in [`P.M28172 25–86`](../Edition/P/Roth/R/RecurrenceZeroIndexAssembly.lean#L31-L92).
An empty sum gives zero at every index of this class. Otherwise suppose the sum vanishes at $m$.

**Every polynomial evaluates to zero.** Choose any surviving $Q_b$. Its leading coefficient is a nonzero algebraic integer, so some embedding gives it absolute value at least one.
All coefficients have absolute value at most a common $R$ in that embedding.
The Cauchy root bound gives $m\le R+1$ ([`P.M97121 10–49`](../Edition/P/Roth/I/IntegerRootCoefficientBound.lean#L16-L55)). This is the branch in [`P.M28172 49–54`](../Edition/P/Roth/R/RecurrenceZeroIndexAssembly.lean#L55-L60).

**At least one polynomial evaluates to a nonzero value.** Here the proof uses the arithmetic estimate in [`P.M44426 86–99`](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L92-L105).
For $n$ bases, polynomial degrees bounded by $e$ and field degree $d$, the estimate bounds the index by

$$
|m|\le A(n,e,d)\big(1+h_e(b,Q)+\log|\operatorname{disc} K|\big).
$$

Here $h_e$ is the height of the base tuple plus the sum of the heights of the coefficient tuples through degree $e$.
The estimate requires the non-torsion quotient condition **and** a nonzero evaluation. This explains the preceding branch.
A second estimate ([`P.M44426 139–144`](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L146-L151)) bounds the log discriminant by $C(n_0,d)$ times one plus the height of a generating tuple of length $n_0$.
The proof uses the original roots as generators, even if grouping the powers eliminated some of them.

[`P.M28172 55–86`](../Edition/P/Roth/R/RecurrenceZeroIndexAssembly.lean#L61-L92) bounds these contributions and obtains a contradiction above the class threshold.
[`P.M50225 59–71`](../Edition/P/Roth/R/RecurrenceBoundFromRootCriterion.lean#L64-L76) translates back from $m$ to $j$ by division with remainder and cancels $D$.
The resulting theorem controls whether a term is zero. The values $u_j$ themselves need not become periodic.

### Tracing the cancellation and height bounds (`P.M28172`, `P.M50225`)

**Inputs and hypotheses (`P.M28172`).** [`exp_poly_residue_collapse_of_inputs`](../Edition/P/Roth/R/RecurrenceZeroIndexAssembly.lean#L31-L92) (`w366719`, `P.M28172 25–86`) proves the reduction `w852687` (`ExpPolyResidueCollapseReduction`, [`P.M75280 102–104`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L108-L110)). It takes arbitrary natural-number functions $A(n,e,d)$ and $C(n,d)$ together with five reduction parameters — all proved in upstream modules and later supplied in [`P.M85133 27–38`](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L33-L48), [`P.M59839 19–25`](../Edition/P/Roth/C/ComputableSkolemZeroSets.lean#L25-L31), and (for the explicit bound) [`P.M74068 115–118`](../Edition/P/Roth/E/ExplicitSkolemFactorialBound.lean#L120-L123): the integer-root bound `w160102` (`IntRootHouseBoundSpec`, [`P.M75280 73–75`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L79-L81)), the log-house height bound `w115898` (`FormHeightLeLogHouseSpec`, [`P.M75280 77–79`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L83-L85)), residue splitting `w525530` (`ExpPolyNondegenSubseqSpec`, [`P.M75280 81–90`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L87-L96)), the exponential-polynomial zero bound `w955737 A` ([`P.M44426 99`](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L105)), and the discriminant bound `w937905 C` ([`P.M44426 144`](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L151)). Its hypotheses are a number field $K$, natural numbers $N,M,n\in\mathbb N$ with $d=[K:\mathbb Q]\le N!$ and $n\le N$, injective nonzero $\alpha:\operatorname{Fin} n\to K$ that are algebraic integers with house at most $M+1$ (meaning $|\sigma(\alpha_i)|\le M+1$ for every embedding $\sigma:K\hookrightarrow\mathbb C$) and generate $K$ over $\mathbb Q$, polynomials $P:\operatorname{Fin} n\to K[X]$ with strict bound $\operatorname{natDegree}(P_i)<N$ and every coefficient integral with house at most $R_0=N!\bigl(N^N(M+1)^N\bigr)^N$ (`w620534`, [`P.M40951 28`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L33)), a residue $r<L=\bigl((2N!)^{N!+1}\bigr)!$ (`w558593`, [`P.M40951 26`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L31)), and $m\in\mathbb N$ satisfying the **strict** bound $B_0<m$ below. Under $\sum_i P_i(Lm+r)\alpha_i^{Lm+r}=0$, it proves vanishing at $Lm'+r$ for every $m'\in\mathbb N$.

**Period divisibility and grouping (`P.M28172 27–38`).** Since $L$ is a factorial, $L>0$. [`exists_bounded_torsion_exponent`](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L68-L73) (`w821790`, `P.M67970 62–67`) gives $L_t$ with $0<L_t\le (2d)^{d+1}$ killing every root of unity in $K$. The monotonicity helper [`torsion_bound_mono`](../Edition/P/Roth/R/RecurrenceZeroIndexAssembly.lean#L16-L22) (`w807252`, `P.M28172 10–16`, splitting $b=0$ from $b>0$) applies $d\le N!$ to get $L_t\le (2N!)^{N!+1}$, so $L_t\mid L$ and every root of unity $\zeta\in K$ satisfies $\zeta^L=1$ (lines 29–33). Calling `w525530` (lines 34–36) rewrites $\sum_i P_i(Lj+r)\alpha_i^{Lj+r}$ as $\sum_{s<n'} Q_s(j)\beta_s^j$ for **all** $j\in\mathbb N$ (updating both the vanishing hypothesis at $m$ and the goal at $m'$ on line 36), with $n'\le n$, nondegenerate $\beta$ ($\beta_s\ne 0$ and $(\beta_s/\beta_t)^q\ne 1$ for $s\ne t$ and $q>0$), each $Q_s\ne 0$ with $\operatorname{natDegree}(Q_s)<N$, each $\beta_s$ integral with house at most $(M+1)^L$, and every coefficient of $Q_s$ integral with house at most

$$
R = N^2 (M+1)^L (2L)^N R_0
$$

(`w103718` and `w014511`, [`P.M40951 30–33`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L35-L38)). If $n'=0$, the empty sum vanishes for all $m'$ directly (lines 37–38).

**The two contradiction branches (`P.M28172 39–86`).** Suppose now $n'>0$. Then $0<n'\le n\le N$, so $N\ge 1$ and $1\le R$ in $\mathbb N$ and $\mathbb R$ (lines 40–45). Unfolding `levelBound` (`w822122`, [`P.M40951 41–43`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L46-L48)) writes the strict hypothesis $B_0<m$ as

$$
B_0 = \bar A\bigl(1 + L(M+1) + NR + \bar C(M+2)\bigr) + R + 1 < m,
$$

where $\bar A=\sum_{a=0}^N\sum_{b=0}^{N!} A(a,N,b)$ and $\bar C=\sum_{a=0}^N\sum_{b=0}^{N!} C(a,b)$ (`w650601` and `w939136`, [`P.M40951 35–39`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L40-L44)).

* If $Q_s(m)=0$ for all $s$ (lines 49–54), applying `w160102` to $Q_0$ at $m\in\mathbb Z$ — using $n'>0$, $Q_0\ne 0$, $1\le R$, and the coefficient house bound $R$ — gives $m\le R+1$. Because the $\bar A(\cdots)$ summand is nonnegative, this contradicts $B_0<m$.
* If $Q_s(m)\ne 0$ for some $s$ (lines 55–86), applying `w955737 A` at parameters $(n',N,d)$ — weakening $\operatorname{natDegree}(Q_s)<N$ to $\le N$ — gives $m\le A(n',N,d)\bigl(1+h_N(\beta,Q)+\log|\operatorname{disc} K|\bigr)$. Combining `w115898` (`formHeight2 x ≤ log S` for $1\le S$ and house-bounded integral entries) with $\log x\le x$ for $x>0$ (line 58) yields three bounds (lines 59–77):

  $$
  \mathrm{formHeight2}(\beta)\le\log\bigl((M+1)^L\bigr)=L\log(M+1)\le L(M+1),
  $$

  $$
  \sum_{s<n'}\mathrm{formHeight2}\bigl((Q_s.\mathrm{coeff}\,j)_{j\le N}\bigr)\le n'R\le NR,
  $$

  $$
  \mathrm{formHeight2}(\alpha)\le\log(M+1)\le M+1 \implies \log|\operatorname{disc} K|\le C(n,d)(M+2)\le \bar C(M+2).
  $$

  Here the first uses $1\le (M+1)^L$, the second uses $1\le R$ and $n'\le n\le N$, and the third applies `w937905 C` to the generating tuple $\alpha$ followed by the single-term double-sum bound [`le_double_range_sum`](../Edition/P/Roth/R/RecurrenceZeroIndexAssembly.lean#L24-L29) (`w633393`, `P.M28172 18–23`) with $n\le N$ and $d\le N!$. The same lemma gives $A(n',N,d)\le\bar A$ from $n'\le N$ and $d\le N!$ (lines 78–79), so $m\le\bar A\bigl(1+L(M+1)+NR+\bar C(M+2)\bigr)$, contradicting $B_0<m$ since $R+1\ge 2>0$ (lines 80–86).

**Splitting field and Galois bound (`P.M50225 9–58`).** [`recurrence_poly_monic_nat_degree`](../Edition/P/Roth/R/RecurrenceBoundFromRootCriterion.lean#L14-L23) (`w671659`, `P.M50225 9–18`) proves that `w127038` (`reverseStateCharacteristicPolynomial`, [`P.M40951 11–12`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L16-L17)) is monic of `natDegree` $N$, because every term $c_i X^{N-1-i}$ has degree strictly below $N$. [`zeros_periodic_of_exp_poly_repr_and_residue_collapse`](../Edition/P/Roth/R/RecurrenceBoundFromRootCriterion.lean#L25-L76) (`w905623`, `P.M50225 20–71`) proves `w729227` (`LastNonzeroZerosPeriodicReduction`, [`P.M75280 112–114`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L118-L120)): for order $N+1$ with $c_N\ne 0$ and $|c_i|,|u_0(i)|\le M$ for all $i\in\operatorname{Fin}(N+1)$, given `w657961` (`RecSeqExpPolyReprSpec`, [`P.M75280 59–68`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L65-L74)) and `w713967 A C` (`ExpPolyResidueZeroCollapseSpec A C`, [`P.M75280 92–100`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L98-L106)), it maps the characteristic polynomial to $f\in\mathbb Q[X]$ (monic of degree $N+1$), sets $K=f.\mathrm{SplittingField}$ (a characteristic-zero number field), and checks that the mapped polynomial has $N+1$ roots with multiplicity in $K$ (lines 23–35). Line 36 invokes `w657961` to obtain $\alpha,D,P$, discarding the house bound on $D$ and keeping $D\ne 0$. Because $K$ is a splitting field over $\mathbb Q$, the extension is Galois even when $f$ has repeated roots; lines 37–46 identify $[K:\mathbb Q]=|\operatorname{Gal}(f)|$, embed $\operatorname{Gal}(f)$ injectively into permutations of the distinct-root set $f.\mathrm{rootSet}\,K$, and use $|f.\mathrm{rootSet}\,K|\le N+1$ to obtain $[K:\mathbb Q]\le (N+1)!$. Lines 47–58 combine root exhaustion $f.\mathrm{rootSet}\,K\subseteq\operatorname{range}\alpha$ with `SplittingField.adjoin_rootSet f` to show $\alpha$ generates $K$ over $\mathbb Q$.

**From quotients back to indices (`P.M50225 59–71`).** Set $L'=\mathrm{skolemResiduePeriod}(N+1)$ (definitionally equal to $\mathrm{skolemPeriod}(N+1)$) and $B_0'=\mathrm{levelBound}(A,C,N+1,M)$. Take $k,k'$ with strict bounds $L'(B_0'+1)<k$ and $L'(B_0'+1)<k'$ and $k\bmod L'=k'\bmod L'$. The auxiliary claim `key` (lines 61–70) assumes $L'(B_0'+1)<a$, $a\bmod L'=b\bmod L'$, and $u_a=0$, placing no lower bound on $b$. Weakening to $L'(B_0'+1)\le a$ yields $B_0'+1\le\lfloor a/L'\rfloor$, hence the strict inequality $B_0'<\lfloor a/L'\rfloor$. Rewriting $a=L'\lfloor a/L'\rfloor+(a\bmod L')$ feeds `w713967 A C` with remainder $a\bmod L'<L'$, quotient $\lfloor a/L'\rfloor$, and target quotient $\lfloor b/L'\rfloor$, producing $D\cdot u_b=0$ in $K$ at $b=L'\lfloor b/L'\rfloor+(b\bmod L')$. Cancelling $D\ne 0$ and casting back along $\mathbb Z\hookrightarrow K$ gives $u_b=0$. Applying `key` to $(k,k')$ and $(k',k)$ yields $u_k=0\leftrightarrow u_{k'}=0$ (line 71).

## From periodicity to a decision

Let $B$ be the internal threshold. `ZerosPeriodicFrom` compares two indices only when **both are strictly greater** than $B$.
If $k>B+L$ is a zero, then

$$
k'=B+1+((k-B-1)\bmod L)
$$

is another zero with $B<k'\le B+L$. This is [`P.M14204 8–20`](../Edition/P/Roth/E/EarlyZeroOfPeriodicSequence.lean#L13-L25).
The two internal bounds differ by exactly $L$ ([`P.M40951 41–49`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L46-L54)). [`P.M85133 27–38`](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L33-L48) assembles periodicity and then the bounded search using this lemma.

* **Decision.** [`P.M29899 24–25`](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean#L29-L30) takes the maximum absolute value in the two input lists, defaulting to zero. [`P.M29899 60–79`](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean#L65-L84) and [`P.M29899 106–120`](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean#L111-L125) test indices from zero through the witness bound inclusively.
* **Whole zero set.** [`P.M96593 15–26`](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L21-L32) uses a different size majorant, the maximum natural encoding of an entry. [`P.M96593 52–58`](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L58-L64) lists zeros through $B$ and, for each zero $s$ in $[B+1,B+L]$, outputs the progression $(s,L)$. The test is $s\le k$ and $k\bmod L=s\bmod L$ ([**S** 35–37](../Edition/Statements/SkolemProblem.lean#L35-L37)). [`P.M96593 113–139`](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L119-L145) proves both directions.

[`P.M59839 19–38`](../Edition/P/Roth/C/ComputableSkolemZeroSets.lean#L25-L44) supplies computable bounds for these procedures using the arithmetic results in [`P.M21545 52–62`](../Edition/P/Roth/S/SubspaceArithmeticCorollaries.lean#L65-L76).
The public formula `skolemExplicit` ([**S** 94–102](../Edition/Statements/SkolemProblem.lean#L94-L102)) is a separate upper bound.
Its proof uses $C(n,d)=2d^3$ ([`P.M83133 9`](../Edition/P/Roth/C/CubicDegreeConstant.lean#L14)), and an explicit $A$ from [`P.M15024 22–36`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L27-L41) and [`P.M15024 354–365`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L359-L370).
[`P.M74068 100–118`](../Edition/P/Roth/E/ExplicitSkolemFactorialBound.lean#L105-L123) bounds the internal search limit by the formula. [`P.M44661 5–12`](../Edition/P/Roth/E/ExplicitSkolemPeriodicity.lean#L11-L18) uses the larger limit for periodicity as well.
[`P.M72402 45–64`](../Edition/P/Roth/P/PrimitiveRecursiveExplicitSkolemBound.lean#L50-L69) proves primitive recursiveness and hence computability. Even at order two the displayed period is $64!$. No practical runtime guarantee follows.

## The two sign thresholds

For the second coefficient convention require the characteristic polynomial to be separable with nonzero constant term and the coefficients and initial terms bounded in absolute value by $H$.
Starting at $k!+H+490$, iterate $x\mapsto2^x$ seven times to get $T$ ([**S** 124–130](../Edition/Statements/SkolemProblem.lean#L124-L130) and [166–168](../Edition/Statements/SkolemProblem.lean#L166-L168)).

* If the sequence is eventually nonnegative, then $u_m\ge0$ for every $m\ge T$.
* If $u_m\ge0$ for every $m\le T$, then $u_m\ge0$ for every $m$.

The second implication needs a way to detect late failures even without an eventual sign hypothesis.
In [`P.M76481 130–199`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L135-L204), assume a negative term $u_{m_0}<0$, deduce from the finite test that $m_0$ lies strictly beyond the cutoff, pass to its residue class and use sign agreement with the dominant sum.
A negativity-window bound on the dominant sum (passed as a reduction parameter and proved via upstream modules in `P.M01656`) then produces another negative term in the same class inside the tested prefix, a contradiction.
[`P.M76481 201–209`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L206-L214) pairs the two conditional criteria for general $(A,C)$. [`P.M76209 159–182`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L165-L188) instantiates them and enlarges both cutoffs to the same explicit $T$.

### Late-failure detection and the sevenfold tower (`P.M76481`, `P.M76209`)

**Residue power sums and dominant layer (`P.M76481 10–64`).** Under `IsSimpleRecurrence2 k H a u` (`w019829`, [`P.M37901 17–19`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L23-L25): forward recurrence of order $k$, separable characteristic polynomial in $\mathbb Q[X]$ with nonzero constant term, $|a_i|\le H$ for $i\in\operatorname{Fin} k$, and $|u_i|\le H$ for $i<k$), [`exists_residue_power_sum_data`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L15-L56) (`w480126`, `P.M76481 10–51`) combines the simple-recurrence closed form `w872613`, the torsion bound `w227852`, residue splitting `w995612` ([`P.M26121 10–29`](../Edition/P/Roth/S/SimpleRecurrencePositivitySpecs.lean#L17-L36)), and the discriminant bound `w937905 C`. It yields a number field $K$ with $d=[K:\mathbb Q]\le k!$, an embedding $\sigma:K\hookrightarrow\mathbb C$ with a ring endomorphism $\tau:K\to K$ satisfying $\sigma(\tau x)=\overline{\sigma(x)}$, and a torsion exponent $L$ with $0<L\le (2d)^{d+1}$ (`w026530`, [`P.M37901 68`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L74)) — directly, without the factorial used in `skolemPeriod`. Since the $k$ roots generate $K$ and have `formHeight2` at most $kH$, lines 25–28 give $\log|\operatorname{disc} K|\le C(k,d)(1+kH)$. For each $r<L$, it supplies $n\le k$, nondegenerate $\alpha:\operatorname{Fin} n\to K$, and coefficients $e:\operatorname{Fin} n\to K$ with $e_s\ne 0$ for every $s$. This permits the empty sum when $n=0$. The formula is $u_{Lm+r}=W(m):=\sum_{s<n}\sigma(e_s)\sigma(\alpha_s)^m$ in $\mathbb C$ (`w389621`, [`P.M37901 21`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L27)). The `scalarHeight` of each $\alpha_s$ and each $e_s$ is bounded by

$$
h = k\bigl(8k^3(H+1) + (2d)^{d+1}H + 1\bigr)
$$

(`w352530` and `w684830`, [`P.M37901 82–84`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L88-L90); for $\alpha_s$, the outer factor $k$ uses $1\le k$ from $s\in\operatorname{Fin} n$ and $n\le k$, lines 33–41). Next, [`injective_embedding_of_nondegenerate`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L58-L63) (`w341490`, lines 53–58) instantiates nondegeneracy at exponent $1$ to prove $s\mapsto\sigma(\alpha_s)$ is injective, and [`exists_max_embedding_norm`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L65-L69) (`w440001`, lines 60–64) picks the attained maximum modulus $R=\max_s\|\sigma(\alpha_s)\|$ whenever $n>0$.

**Eventual and finite cutoffs (`P.M76481 66–216`).** For the sign problem, $A(n,e,d,t)$ denotes the four-argument bound at an infinite place. The recursive bound below uses $e=0$. The earlier zero estimate used a separate function $A(n,e,d)$. Write $\psi(d')=(2d')^{d'+1}$, $h_{k,H}(d')$ for the height bound above, $T_0(n',d')=\mathrm{recursiveLayerBound}\bigl(A,n',d',h_{k,H}(d'),C(k,d')(1+kH)\bigr)$ (`w493020`, [`P.M37901 70–72`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L76-L78)), and $\Delta(n',d')=\mathrm{dominantRootBound}\bigl(n',d',h_{k,H}(d')\bigr)$ (`w748694`, [`P.M37901 74–80`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L80-L86)). The two internal cutoffs (`w707927` and `w114975`, [`P.M37901 86–93`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L92-L99)) are

$$
N_{\mathrm{ev}}(k,H) = \max_{0\le d'\le k!}\psi(d')\Bigl(\max_{0\le n'\le k} T_0(n',d') + 1\Bigr),
$$

$$
N_{\mathrm{fin}}(k,H) = \max_{0\le d'\le k!}\psi(d')\Bigl(\max_{0\le n'\le k}\bigl(T_0(n',d') + \Delta(n',d')\bigr) + 1\Bigr).
$$

Given $m_0\in\mathbb N$, put $r=m_0\bmod L$, $q=\lfloor m_0/L\rfloor$, $T_0=T_0(n,d)$, and $\Delta=\Delta(n,d)$. If $n=0$, the empty sum gives $u_{m_0}=0$ directly (lines 81–86 and 146–152). When $n>0$, `RealPowerSumRadiusRestriction` (`w944254`, [`P.M67458 14–16`](../Edition/P/Roth/T/TorusApproximationAndHeightConditions.lean#L20-L22), applied using both injectivity of $\sigma\circ\alpha$ and $\operatorname{Im} W(m)=0$ for all $m$, since $W(m)=u_{Lm+r}\in\mathbb Z$, lines 77–78 and 142–143) ensures that the dominant-modulus sum $V(m)=\sum_{\|\sigma(\alpha_s)\|=R}\sigma(e_s)\sigma(\alpha_s)^m$ (`w429092`, [`P.M37901 23–24`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L29-L30)) has zero imaginary part for every $m$. Then `DominantSignAgreementSpec A` (`w818995`, [`P.M26121 41–53`](../Edition/P/Roth/S/SimpleRecurrencePositivitySpecs.lean#L48-L60)) gives, for every $m\ge T_0$, that $\operatorname{Re} W(m)$ and $\operatorname{Re} V(m)$ share the same **strict** sign: either both are $>0$ or both are $<0$.

* *Eventual cutoff.* [`positivity_threshold_of_power_sums`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L71-L133) (`w912395`, `P.M76481 66–128`) assumes $u_m\ge 0$ for all $m\ge M_{\mathrm{ev}}$ and takes $m_0\ge N_{\mathrm{ev}}(k,H)$ (non-strict). From $d\le k!$, $n\le k$, and $L\le\psi(d)$, lines 97–107 give $L(T_0+1)\le N_{\mathrm{ev}}(k,H)\le m_0$, hence $T_0+1\le q$ and $T_0\le q$. Assuming $u_{m_0}<0$, strict sign agreement at $q$ yields $\operatorname{Re} V(q)<0$ (lines 112–115). With $R>0$ (from $\alpha_s\ne 0$, lines 88–91), $\operatorname{Im} V(m)=0$ for all $m$, and $\operatorname{Re} V(q)<0$, `DominantSumInfinitelyNegSpec` (`w895441`, [`P.M26121 35–37`](../Edition/P/Roth/S/SimpleRecurrencePositivitySpecs.lean#L42-L44)) gives $m'\ge\max(q,M_{\mathrm{ev}})$ with $\operatorname{Re} V(m')<0$ (line 116). Because $m'\ge q\ge T_0$, sign agreement forces $u_{Lm'+r}<0$, contradicting $u_{Lm'+r}\ge 0$ since $L\ge 1$ gives $M_{\mathrm{ev}}\le m'\le Lm'+r$ (lines 117–128).
* *Finite prefix test.* [`positivity_finite_of_power_sums`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L135-L204) (`w927677`, `P.M76481 130–199`) assumes $u_m\ge 0$ for all $m\le N_{\mathrm{fin}}(k,H)$ and supposes $u_{m_0}<0$ for some $m_0\in\mathbb N$ (lines 134–136). Lines 162–177 verify $L(T_0+\Delta+1)\le N_{\mathrm{fin}}(k,H)$ and deduce the **strict** inequality $N_{\mathrm{fin}}(k,H)<m_0$ from the prefix hypothesis; thus $L(T_0+1)\le m_0$, giving $T_0+1\le q$, so $T_0\le q$, and sign agreement gives $\operatorname{Re} V(q)<0$ (lines 178–183). `DominantSumNegativityWindowSpec` (`w624443`, [`P.M26121 107–114`](../Edition/P/Roth/S/SimpleRecurrencePositivitySpecs.lean#L116-L123)), started at $T_0$ and supplied with the conjugation-compatible $\tau$, $\forall s,\alpha_s\ne 0$ directly, the `scalarHeight` bounds $\le h$ on $\alpha$ and $e$, $\operatorname{Im} V(m)=0$ for all $m$, and the negativity witness $\operatorname{Re} V(q)<0$ at $q=\lfloor m_0/L\rfloor$, returns $m'$ with $T_0\le m'<T_0+\Delta$ (strict on the right) and $\operatorname{Re} V(m')<0$ (lines 184–185). Sign agreement at $m'\ge T_0$ forces $u_{Lm'+r}<0$, while $m'+1\le T_0+\Delta\le T_0+\Delta+1$ and $r<L$ give

  $$
  Lm'+r < L(m'+1) \le L(T_0+\Delta+1) \le N_{\mathrm{fin}}(k,H),
  $$

  contradicting $u_{Lm'+r}\ge 0$ (lines 191–199).
* *Pairing and discharging hypotheses.* [`positivity_criteria_of_aux_bounds`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L206-L214) (`w934842`, `P.M76481 201–209`) combines `w912395` and `w927677` into `RecurrenceThresholdReduction A C` (`w571622`, [`P.M00016 18–20`](../Edition/P/Roth/C/ComputableRecurrencePositivityStatements.lean#L24-L26)). [`negative_radius_sum_in_interval`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L216-L221) (`w448846`, `P.M76481 211–216`) builds `w624443` from modular inputs, traced below. None of these remain unproved: [`positivity_auxiliary_input`](../Edition/P/Roth/P/PositivityReductionAssembly.lean#L40-L44) (`w944884`, `P.M01656 34–38`) and [`positivity_bounds_of_inputs`](../Edition/P/Roth/P/PositivityReductionAssembly.lean#L46-L49) (`w843925`, `P.M01656 40–43`) supply proved theorems for every auxiliary hypothesis, leaving only `InfinitePlaceExponentialSumBounds A` and `GeneratorDiscriminantBounds C`.

**Where the dominant-sum inputs come from.** The three inputs above are proved, not assumed. Each supplier is traced here. Inputs below them stay cited by statement.

* *Sign agreement.* [`power_sum_sign_comparison`](../Edition/P/Roth/D/DominantPowerSumSignComparison.lean#L189-L281) (`P.M55268`) proves `DominantSignAgreementSpec A` from norm separation, radius restriction, basic height bounds, form height comparison, and `InfinitePlaceExponentialSumBounds A`. Nondegeneracy at exponent $1$ makes $s\mapsto\sigma(\alpha_s)$ injective. Radius restriction gives $\operatorname{Im} V(m)=0$.

  The power sum splits as $W(m)=V(m)$ plus the off-radius terms ([lines 16–20](../Edition/P/Roth/D/DominantPowerSumSignComparison.lean#L16-L20)). A real number keeps its strict sign under a perturbation smaller than its own absolute value ([lines 22–41](../Edition/P/Roth/D/DominantPowerSumSignComparison.lean#L22-L41)). So the proof bounds the off-radius sum above and $\|V(m)\|$ below, then compares them.

  Off the radius, norm separation gives $\|\sigma(\alpha_s)\|\le(1-1/G)R$ with $G=\mathrm{expHeightBound}\ d\ h\ge 2$. Each coefficient has norm at most $e^{dh}$. Summing gives at most $n e^{dh}((1-1/G)R)^m$ ([lines 50–87](../Edition/P/Roth/D/DominantPowerSumSignComparison.lean#L50-L87)).

  On the radius, two cases give $\|V(m)\|\ge R^m e^{-(dh+m\cdot nh/(t+1))}$ with $t=2Gnh$ ([lines 89–187](../Edition/P/Roth/D/DominantPowerSumSignComparison.lean#L89-L187)). With at least two dominant terms, the exponential sum bound $A$ applies to the constant polynomials $e_s$. The resulting exponential polynomial has height at most $2nh$, with at most $nh$ each from the dominant roots and the coefficients, and $\log|\mathrm{disc}\ K|\le D$.

  With one dominant term, a height lower bound for its coefficient gives the same estimate.

  The recursive layer bound on $m$ supplies both $S(1+2nh+D)\le m$ and $2G(n+2dh)+1\le m$, where $S$ is the largest value of $A$ at counts $0$ through $n$. Then $(1-1/G)^m\le e^{-m/G}$, and the exponent arithmetic closes the comparison. The off-radius sum is smaller than $\|V(m)\|$, so $W(m)$ and $V(m)$ share a strict sign.

* *Negativity arbitrarily late.* [`dominant_sum_infinitely_neg_of_torus_returns`](../Edition/P/Roth/D/DominantModulusLayerNonvanishing.lean#L36-L65) (`P.M53196`) proves `DominantSumInfinitelyNegSpec` from arbitrarily late torus returns. That return is [`simultaneous_unit_circle_recurrence`](../Edition/P/Roth/S/SimultaneousUnitCircleRecurrence.lean#L13-L40) (`P.M60438`).

  For a return after $M$, first take the sequence $q\mapsto ((x_l^{M+1})^q)_l$. It lies in a compact product of closed balls. Given any positive tolerance, two consecutive terms far enough along a convergent subsequence are that close. If their indices differ by $d$, dividing coordinatewise by the earlier term preserves distances because $|x_l|=1$. Thus every $x_l^{(M+1)d}$ is within the tolerance of $1$, and $(M+1)d>M$.

  Normalize each dominant root by $R$ and replace the rest by $1$ ([lines 14–20](../Edition/P/Roth/D/DominantModulusLayerNonvanishing.lean#L14-L20)). Put $C=\sum_s\|e_s z_s^{m_1}\|$ over the dominant layer and $\eta=-\operatorname{Re} V(m_1)/(C+1)$.

  A late shift $p$ moves each normalized root by less than $\eta$. The shift identity writes $V(m_1+p)=R^p(V(m_1)+W)$ with $\|W\|\le C\eta$ ([lines 22–34](../Edition/P/Roth/D/DominantModulusLayerNonvanishing.lean#L22-L34)). Hence $\operatorname{Re}(V(m_1)+W)\le \operatorname{Re} V(m_1)/(C+1)<0$, and $R^p>0$ keeps the sign. The reality hypothesis on $V$ is not used in this step.

* *The negativity window.* [`negative_radius_sum_in_interval`](../Edition/P/Roth/S/SimpleRecurrencePositivityCriteria.lean#L216-L221) builds `DominantSumNegativityWindowSpec` from a window reduction. The reduction takes a torsion bound, a multiplicative relation basis, a torus parametrization, quantitative torus approximation, a Laurent negativity gap, and basic height bounds ([reduction statement](../Edition/P/Roth/S/SimpleRecurrencePositivitySpecs.lean#L125-L128)).

  Two of those inputs are reductions themselves. The relation basis comes from small height implying torsion, the height formula, and basic height bounds. The Laurent gap comes from perturbed minimum conditions, a critical value eigenmatrix, an unbounded root estimate, characteristic polynomial height bounds, a root lower bound, and basic height bounds.

  [`positivity_auxiliary_input`](../Edition/P/Roth/P/PositivityReductionAssembly.lean#L40-L44) fills every slot with a proved theorem, in order. The window reduction is `torus_monomial_index_reduction`. The torsion bound and relation inputs follow. Then come the torus parametrization, quantitative approximation, and Laurent gap assembly, with its perturbed minimum conditions, eigenmatrix, leading coefficient, characteristic polynomial, and root inputs. No slot is left as a hypothesis.


**Lifting both cutoffs to the sevenfold tower (`P.M76209`).** Write $\mathrm{expTower}(0,x)=x$ and $\mathrm{expTower}(j+1,x)=2^{\mathrm{expTower}(j,x)}$ (`w719260`, [`P.M26075 8–10`](../Edition/P/AdditionalResults/E/ExplicitAbcTowerBounds.lean#L13-L15)), and abbreviate `ImportedBelow j y c a` (`w098372`, [`P.M26213 26`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L31)) for $a\le 2^{2^{\mathrm{expTower}(j,\,y+c)}}$ — a tower of height $j+2$. Fix $y\ge 20$. `P.M76209` bounds each constituent of $N_{\mathrm{fin}}$ at degree $e=0$ and $C(k,d)=2d^3$:

* [`torsion_bound_below`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L42-L45) (`w723661`) (`P.M76209 36–39`) places $\psi(d)$ at $(0,y,2)$ for $d+1\le y$; [`height_param_below`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L47-L52) (`w546360`) (lines 41–46) places $h_{k,H}(d)$ at $(0,y,20)$ for $k,H\le y$ and $d+1\le y$; and $C(k,d)(1+kH)$ sits at $(0,y,20)$ (lines 132–133, inside `finite_of_below`).
* [`exponent_bound_below`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L70-L92) (`w372775`) (`P.M76209 64–86`, via [`det_bound_below`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L54-L68) (`w099606`) at lines 48–62) takes $n\le y$, $d+1\le y$, and an input $a$ at $(0,y,20)$, and places `dominantRootBound n d a` at $(4,y,150)$ — in particular $\Delta(n,d)$ when $a=h_{k,H}(d)$.
* [`step_bound_zero_below`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L99-L116) (`w692910`) (`P.M76209 93–110`) takes functions `S`, `R` of three natural numbers and `K` of one together with section hypotheses `hS`, `hR`, `hK` ([`P.M76209 88–90`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L94-L96)): `S n' d' t'` at $(4,y',380)$ for all $20\le y'$, $n',d'\le y'$, and $t'$ at $(0,y',0)$; `R n' 0 d'` at $(4,y,420)$ for $n',d'\le y$; and `K d'` at $(1,y,20)$ for $d'\le y$. For $n,d\le y$ and $t$ at $(1,y,40)$, it bounds $q=4d(t+1)$ at $(1,y,50)$, lowers it to $(0,2^{y+50},0)$ via [`below_lower_height`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L26-L27) (`w907974`) (lines 20–21), applies `hS` at base $2^{y+50}$ (using $y\le 2^{y+50}$, line 100), and lifts back to $(5,y,50+380)$ via [`below_raise_height`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L29-L31) (`w234813`) (lines 23–25) — raising the height from $4$ to $5$ — to place `exponentialSumThreshold S R K n 0 d t` at $(5,y,450)$. [`step_sum_below`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L118-L129) (`w235804`) (lines 112–123) then takes $n,d\le y$ and $a,D$ at $(0,y,20)$, placing `recursiveLayerBound (exponentialSumThreshold S R K) n d a D` at $(5,y,460)$ — in particular $T_0(n,d)$.
* [`finite_of_below`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L131-L142) (`w461962`, `P.M76209 125–136`) takes $k!+1\le y$ and $H\le y$, aggregates over $n\le k$ and $d\le k!$ with [`below_sup_range_succ`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L33-L34) (`w439549`) (lines 27–28), and places $N_{\mathrm{fin}}(k,H)=\mathrm{totalZeroBound}\bigl(\mathrm{exponentialSumThreshold}\,S\,R\,K,\,\mathrm{cubicDegreeBound},\,k,\,H\bigr)$ at $(5,y,470)$.

Outside the fixed-$y$ `section` (which ends at archive line 152), [`finite_of_le_explicit_positivity`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L165-L173) (`w462195`, `P.M76209 159–167`) retains `hS` and a **uniform-in-$y'\ge 20$** version of `hR` (`R n' 0 d'` at $(4,y',420)$ for all $20\le y'$ and $n',d'\le y'$) as hypotheses, and specializes `K` to `heightGapDenominator` (`w331184`). Setting $y=k!+H+20$, supplying [`dim_bound_below`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L151-L156) (`w995755`) (lines 145–150, placing `heightGapDenominator d` at $(1,y,20)$ for $d\le y$), and rewriting via [`iterate_two_pow_eq_tower2`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L160-L163) (`w607094`) (lines 154–157), it gives (for $N_{\mathrm{fin}}(k,H)=\mathrm{totalZeroBound}\bigl(\mathrm{exponentialSumThreshold}\,S\,R\,\mathrm{heightGapDenominator},\,\mathrm{cubicDegreeBound},\,k,\,H\bigr)$)

$$
N_{\mathrm{fin}}(k,H) \le 2^{2^{\mathrm{expTower}(5,\,(k!+H+20)+470)}} = \mathrm{expTower}(7,\,k!+H+490) = T,
$$

where $T$ is `sevenfoldSignBound` (`w494064`, [`P.M76209 9`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L15)). [`threshold_of_le_finite_of`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L145-L148) (`w556316`, `P.M76209 139–142`) proves $N_{\mathrm{ev}}(k,H)\le N_{\mathrm{fin}}(k,H)$ for arbitrary `A`, `C`, `k`, `H` by dropping the nonnegative addend $\Delta$. Finally, [`sevenfold_bound_for_both_sign_tests`](../Edition/P/Roth/S/SevenfoldPositivityTower.lean#L177-L188) (`w994191`, `P.M76209 171–182`) instantiates `positivity_bounds_of_inputs` with `step_bound_of_place_bound` applied to the default bounds `default_kappa39_valid`, `default_rec_bound_valid` ([`P.M15024 15–25`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L20-L30)), and five proved auxiliary lemmas, together with `cube_bound_valid` ([`P.M21545 62`](../Edition/P/Roth/S/SubspaceArithmeticCorollaries.lean#L76)), and supplies `w462195` with `default_kappa39_below` (`w407082`, [`P.M15024 294–320`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L299-L325)) and `default_rec_bound_below` (`w783473`, [`P.M15024 333–352`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L338-L357), at $e=0$). Monotonicity lifts both results to $T$: $T\le m$ implies $N_{\mathrm{ev}}(k,H)\le m$, and nonnegativity for all $m\le T$ restricts to $m\le N_{\mathrm{fin}}(k,H)$.

The list decision in [`P.M89629 22–30`](../Edition/P/Roth/C/ComputableSimpleRecurrencePositivity.lean#L27-L35) uses computable bounds via [`P.M01656 45–52`](../Edition/P/Roth/P/PositivityReductionAssembly.lean#L51-L58).
The [companion positivity entry point](../EntryPoints/project-03/SkolemPositivity.lean#L126-L142) gives another route for simple lists and also addresses eventual positivity.

[`Statements.SkolemProblemProved 33–50`](../Edition/Statements/SkolemProblemProved.lean#L39-L56) identifies the conjunction by reflexivity and supplies each theorem.

## Three reductions unpacked: order induction, representation, decision

Three earlier sections state a reduction in one paragraph; this section opens those
paragraphs at the level of the Lean proofs. Keep the distinction between a theorem proved
in the named module and a specification passed in as a hypothesis: `P.M55575` and
`P.M24575` are implications whose hypotheses are discharged in `P.M49425`, `P.M50225`,
and the assembly `P.M85133`, whereas `P.M10217`, `P.M14204`, `P.M29899`, and `P.M96593`
prove their specifications from the hypotheses written into them, and no stronger black box.

### 1. Dropping a vanishing last coefficient, and induction on order

The target is [`SkolemPeriodicZeroBoundReduction`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L126-L128): the shift spec
[`RecSeqTrailingZeroShiftSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L122-L124) plus the last-nonzero periodicity spec imply
[`UniformZeroPeriodicity`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L16-L18) with period `skolemResiduePeriod` and cutoff
`zeroPeriodicityCutoff`. Periodicity is [`ZerosPeriodicStrictlyAfter`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L28-L29):
$k,k'>B$, $k\equiv k'\pmod L$ give $f(k)=0\iff f(k')=0$. The cutoff is
$\sum_{N'\le N}L_{N'}(\mathrm{levelBound}(A,C,N',M)+1)+N$
([`zeroPeriodicityCutoff`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L50-L54)), so both induction steps are bookkeeping on that sum.

**One-step shift (`P.M49425`).** The step shifts the window left and appends the recurrence
sum at the last coordinate ([`reverseStateRecurrenceStep`](../Edition/P/Roth/I/IntegerRecurrenceZeroComputability.lean#L14-L18)).
[`rec_step_succ_of_last_coeff_zero`](../Edition/P/Roth/R/RecurrenceLastCoefficientZero.lean#L14-L25) says that when $c_N=0$, successor coordinate
$j$ in order $N+1$ equals coordinate $j$ in order $N$ for truncated coefficients and shifted
state. If $j+1<N$ both sides take the shift branch (`dite` left, `congr`). At the boundary
both take the sum branch; `Fin.sum_univ_castSucc` splits off the last summand, $c_N=0$ kills
it, and `Fin.rev_castSucc` reindexes the rest: literally, the last coefficient multiplies
the term that has just left the window.

[`iterate_rec_step_succ_of_last_zero`](../Edition/P/Roth/R/RecurrenceLastCoefficientZero.lean#L27-L38) lifts this to $k$ steps by induction on $k$
*generalizing* $j$ — essential, since after one step the relevant coordinate is again
arbitrary. The successor case rewrites by `Function.iterate_succ_apply'`, aligns the two
state vectors by `funext` on the induction hypothesis, and applies the one-step lemma.
[`rec_seq_succ_of_last_coeff_zero`](../Edition/P/Roth/R/RecurrenceLastCoefficientZero.lean#L40-L54) reads off position $0$: for $N=0$, $c_0=0$ makes the
order-one step sum $0$ and the order-zero term is $0$ by definition; for $N=n+1$ it
specializes the iterate lemma at $j=\langle0,\_\rangle$ and the step branches agree. The
identity $u_{k+1}=v_k$ holds for every $k$. The positive indices at which $u$
vanishes are exactly the zero indices of $v$ shifted forward by one.

**Induction (`P.M55575`).** [`recurrence_zero_bound_by_induction`](../Edition/P/Roth/R/RecurrenceZeroBoundInduction.lean#L22-L46) intros $A,C$, shift spec
`hS`, last-nonzero spec `hN`, then $N,M$, and inducts on $N$ before introducing $c,u_0$. At
$N=0$ the period is a factorial, hence positive, and the sequence is identically zero.
In the successor vanishing case ([`P.M55575` branch](../Edition/P/Roth/R/RecurrenceZeroBoundInduction.lean#L29-L41)) the hypothesis is applied to
$i\mapsto c(i.\mathrm{castSucc})$ and $i\mapsto u_0(i.\mathrm{succ})$, bounds restricting
pointwise. Two payments precede `hS`: cutoff monotonicity
$\mathrm{cutoff}(N,M)+1\le\mathrm{cutoff}(N+1,M)$ by `Finset.sum_range_succ` and `omega`, so
$k,k'$ above the larger cutoff write as $j+1,j'+1$ with $j,j'$ above the smaller; and
period divisibility $L_N\mid L_{N+1}$, from
[`torsion_bound_mono`](../Edition/P/Roth/R/RecurrenceZeroBoundInduction.lean#L14-L20) (base and exponent both monotone, $b=0$ split off) via
$N!\le(N+1)!$ and `Nat.factorial_dvd_factorial`. Congruence mod $L_{N+1}$ gives congruence
mod $L_N$ (`Nat.ModEq.of_dvd`), cancelling $+1$ by `Nat.ModEq.add_right_cancel'`. Rewriting
with `hS` reduces to $v_j=0\iff v_{j'}=0$. The $+1$ is exactly the price of the lost index
$0$, which the larger cutoff never queries.

In the nonvanishing branch ([`P.M55575` branch](../Edition/P/Roth/R/RecurrenceZeroBoundInduction.lean#L42-L46)) `hN` gives periodicity above
$L_{N+1}(\mathrm{levelBound}(A,C,N+1,M)+1)$, and that is $\le\mathrm{cutoff}(N+1,M)$ because
the cutoff sum contains this final summand, other summands are nonnegative, and there is
$+(N+1)$ slack. Thus `P.M55575` proves only the implication `hS → hN → UniformZeroPeriodicity`:
`hS` is discharged by `P.M49425`, `hN` is the `P.M50225` reduction traced above.

### 2. From roots to an exponential polynomial, then grouping by residue class

**Representation (`P.M24575`).**
[`RecSeqExpPolyReprSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L65-L74)
starts with an order-$N+1$ recurrence with $c_N\ne0$ and all coefficients
and initial values bounded by $M$ in absolute value. The mapped characteristic
polynomial must have $N+1$ roots in the number field $K$, counted with multiplicity.
The conclusion gives $n\le N+1$ distinct nonzero bases $\alpha_i$ covering all
roots, each integral of house $\le M+1$, and
$D\,u_k=\sum_iP_i(k)\alpha_i^k$ for every $k$. Here $D\ne0$ and
$\mathrm{natDegree}(P_i)<N+1$. Both $D$ and the coefficients of the $P_i$
are integral of house $\le\mathrm{polyCoeffBound}(N+1,M)$. The reduction
([`RecSeqExpPolyReprReduction`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L76-L77)) assumes four specs, named in order in
[`rec_seq_exp_poly_repr_of_root_facts`](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L14-L44):
`hDeg` ([`PolyExpRecurrenceSolutionSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L39-L42)): $(X-Ca)^m\mid$ charpoly and $a\ne0$ imply
$k\mapsto k^ja^k$ solves the recurrence for $j<m$; `hB`
([`RecSeqCharAndUniquenessSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L44-L48)): the sequence and uniqueness from the first $N$ terms;
`hRoot` ([`CharRootIntegralHouseBoundSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L50-L52)): roots integral of house $\le M+1$;
`hI` ([`ExpPolyInterpolationSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L54-L61)): from injective nonzero roots with multiplicities
summing to $N$ and bounded $b$, some $D\ne0$, $P_i$ of degree $<m_i$, all of bounded house,
interpolate $D\,b_k$ on the first $N$ indices only.

The proof sets $g$ the mapped polynomial ($g\ne0$ since its root count is $N+1$), enumerates
distinct roots $\alpha$ from `g.roots.toFinset` via `equivFin.symm`, and gets injectivity and
root-hood from `Subtype.val_injective` and `mem_roots`. Nonvanishing
([`hAlphaNe`](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L28-L34)): at $x=0$ only the term with $\mathrm{rev}(i)=0$, i.e.
$i=\mathrm{Fin.last}\,N$, survives in $X^{N+1}-\sum_ic_iX^{\mathrm{rev}(i)}$, so
$\alpha_s=0$ forces $c(\mathrm{Fin.last}\,N)=0$, against `hlast`. Multiplicities
$m_s=\mathrm{count}(\alpha_s)$ sum to $N+1$ by `Multiset.toFinset_sum_count_eq` and reindexing,
each $\le N+1$ as one summand ([`P.M24575` multiplicities](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L36-L42)); `hRoot` bounds every $\alpha_s$.
Applying `hI`, exhaustion is membership in the root finset, and
$\mathrm{natDegree}(P_i)<N+1$ follows from $\deg P_i<m_i\le N+1$ via
`natDegree_lt_iff_degree_lt`, with $P_i=0$ by `simp`
([`P.M24575` assembly](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L43-L51)).

Extension from the first $N+1$ terms uses uniqueness. $D\cdot u$ solves the recurrence:
rewrite by `hB.1`'s recurrence, push the cast, distribute $D$ (`Finset.mul_sum`), close by
`sum_congr`/`ring` ([`P.M24575`](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L52-L58)). The exponential polynomial does too: expand
$P_s(k)$ over $j<m_s$ by `eval_eq_sum_range'`, swap sums (`Finset.sum_comm` twice), and apply
`hDeg` at each $(s,j)$, where $(X-C\alpha_s)^{m_s}\mid g$ is `count_roots` plus
`pow_rootMultiplicity_dvd`; the monomial recurrence reassembles by `ring`
([`P.M24575`](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L59-L79)). Agreement on the window is interpolation `hPe` with `hB.1`; uniqueness
`hB.2` and `congrFun` give all $k$ ([`P.M24575`](../Edition/P/Roth/R/RecurrenceZeroFromRootFacts.lean#L80-L85)). So this module proves the reduction
exactly: its four hypotheses are supplied downstream with
`polyExpSeq_satisfies_recurrence`, `rec_seq_initial_recurrence_unique`,
`recurrence_root_integral_bounded`, and `interpolation_bound_of_uniqueness` applied to
`exp_poly_initial_vanishing` (the sum-uniqueness input)
([`P.M85133`](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L33-L39);
[`recurrence_bound_of_hypotheses` signature](../Edition/P/Roth/R/RecurrenceZeroBoundAssembly.lean#L14-L20)).

**Grouping (`P.M10217`).** This proves
[`ExpPolyNondegenSubseqSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L87-L96)
over a number field $K$. Start with $n\le N$ distinct nonzero bases $\alpha_i$
integral of house $\le M+1$. Assume $\mathrm{natDegree}(P_i)<N$ and that all
coefficients of the $P_i$ are integral of house $\le R$. Take $L>0$ such that
$\zeta^L=1$ for every root of unity in $K$ (`hLBound`). For $r<L$, put
$\ell(X)=LX+r$ and $G_b=\sum_{\alpha_i^L=b}C(\alpha_i^r)(P_i\circ\ell)$, discard $G_b=0$, and
output $\beta$ enumerating the surviving $b=\alpha_i^L$, $Q_s=G_{\beta_s}$ with $n'\le n$,
nondegenerate $\beta$, $Q_s\ne0$, $\mathrm{natDegree}(Q_s)<N$, houses $\le(M+1)^L$ for $\beta$ and
$\le\mathrm{zeroSetConst}(N,M,L,R)$ for $Q$ coefficients, and
$\sum_iP_i(Lm+r)\alpha_i^{Lm+r}=\sum_sQ_s(m)\beta_s^m$ for all $m$
([`exp_poly_progression_bound`](../Edition/P/Roth/E/ExponentialPolynomialProgressionBounds.lean#L53-L66)).

Card is `card_filter_le`/`card_image_le`; $\beta_s\ne0$ by `pow_ne_zero`. Nondegeneracy: if
$s\ne t$ and $(\beta_s/\beta_t)^m=1$, $m>0$, lift to $\alpha_i,\alpha_j$; `div_pow`/`pow_mul`
give $(\alpha_i/\alpha_j)^{Lm}=1$, `hLBound` gives $(\alpha_i/\alpha_j)^L=1$, hence
$\alpha_i^L=\alpha_j^L$, contradicting $s\ne t$
([`P.M10217` quotient](../Edition/P/Roth/E/ExponentialPolynomialProgressionBounds.lean#L67-L73)) — precisely
[`hasNondegenerateBases`](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L95-L96): no quotient of distinct grouped bases is torsion, since
torsion would collapse already at exponent $L$. Degree: each summand has natDegree
$\le\mathrm{natDegree}(P_i)\cdot\mathrm{natDegree}(\ell)\le N-1$ ($\ell$ affine), and a sum is
bounded by its summands ([`P.M10217` degree](../Edition/P/Roth/E/ExponentialPolynomialProgressionBounds.lean#L74-L85)).

Houses use the file's five helpers (monotone, multiply, power, sum costing cardinality, and the nat-cast base case)
([`P.M10217` helpers](../Edition/P/Roth/E/ExponentialPolynomialProgressionBounds.lean#L17-L38)). A coefficient of $P_i\circ\ell$ is
$\sum_{j<N}(P_i).coeff_j(\ell^j).coeff_t$; $(\ell^j).coeff_t$ is a natural
$a\le(L+r)^j\le(2L)^N$ by [`linear_pow_coeff_nat_bound`](../Edition/P/Roth/E/ExponentialPolynomialProgressionBounds.lean#L40-L50) (compute in
$\mathbb N[X]$, evaluate at $1$, bound one coefficient by the sum). The factor $\alpha_i^r$
costs $(M+1)^L$ since $r<L$. Summing over $j<N$ and over the fiber $\alpha_i^L=b$ (at most $n\le N$
elements) gives $N\cdot((M+1)^L\cdot(N\cdot R\cdot(2L)^N))=\mathrm{zeroSetConst}(N,M,L,R)
=N^2(M+1)^L(2L)^NR$ ([`zeroSetConst`](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L35-L38);
[`P.M10217` coefficients](../Edition/P/Roth/E/ExponentialPolynomialProgressionBounds.lean#L88-L114)). The identity rewrites the grouped sum over the
enumeration, removes the $G_b=0$ filter by `Finset.sum_filter_of_ne`, ungroups by
`Finset.sum_fiberwise_of_maps_to`, and closes termwise by `eval_comp`, `pow_add`, `pow_mul`,
`ring` ([`P.M10217` identity](../Edition/P/Roth/E/ExponentialPolynomialProgressionBounds.lean#L115-L127)). No $A,C$ black box occurs; `hLBound` is
the caller's torsion input from `P.M28172`.

### 3. From periodicity to a first zero, a decision, and the whole zero set

**First zero (`P.M14204`).** [`zero_within_bound_of_periodic`](../Edition/P/Roth/E/EarlyZeroOfPeriodicSequence.lean#L13-L20): if $0<L$ and $f$ is
zero-periodic strictly after $B$, a zero at $k$ has a representative $\le B+L$ — itself if
$k\le B+L$, else $k'=B+1+(k-(B+1))\bmod L\in(B,B+L]$, congruent to $k$ by `Nat.add_mod_mod`
and $B+1+(k-(B+1))=k$. The interval $(B,B+L]$ has one point per residue class.
[`early_zero_of_periodic_zeros`](../Edition/P/Roth/E/EarlyZeroOfPeriodicSequence.lean#L22-L25) specializes to
[`SkolemBoundOfPeriodicZerosSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L130-L131): `UniformZeroPeriodicity` gives $0<P\,N$ and
periodicity, concluding [`FirstZeroWithinBound`](../Edition/P/Roth/I/IntegerRecurrenceZeroComputability.lean#L20-L22) for $B\,N\,M+P\,N$.

**Decision (`P.M29899`).** [`SkolemDecidableOfBoundSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L142-L143) assumes a computable evaluator for
[`paddedSkolemSequence`](../Edition/P/Roth/I/IntegerRecurrenceZeroComputability.lean#L26-L29) (`RecSeqListComputableSpec`), computable $B$, and
`FirstZeroWithinBound B`, and must compute "$\exists k$, term $=0$". Its height is the exact
maximum $\mathrm{natAbs}$ over both lists
([`P.M29899` height](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean#L17-L36)): primitive recursive via
$z.\mathrm{natAbs}=(\mathrm{encode}\,z+1)/2$ (sign cases), then `list_foldr` over append/map/max.
Entrywise completeness is induction (`le_max_left`/tail monotonicity), with `getD` defaulting
to $0$ out of range ([`P.M29899` completeness](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean#L38-L63)) — this is what licenses applying
`FirstZeroWithinBound` at $M=\mathrm{height}$ to the padded functions.

Search is `hasZeroThrough p (n+1)=hasZeroThrough p n || decide(term(n+1)=0)`, characterized by
[`has_zero_through_iff`](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean#L65-L84) (induction, $k\le n+1$ split as $k<n+1$ or $=n+1$), and
computable by `Computable.nat_rec` from the evaluator via `Primrec.eq.decide`
([`P.M29899` search](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean#L86-L109)). The main theorem exhibits
$p\mapsto\mathrm{hasZeroThrough}\ p\ (B\,\mathrm{len}\,\mathrm{height}\ p)$ and proves equivalence
by `propext`: the forward direction applies the assumed
first-zero bound at the dominating height; the backward direction drops the bound on the found zero ([`skolem_decidable_of_computable_bound`](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean#L111-L125)).
Evaluator and bound are hypotheses here; the module proves bounded search decides, given them.

**Zero set (`P.M96593`).** [`SkolemZeroSetOfPeriodicSpec`](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L145-L147) assumes computable evaluator, $P$, $B$ and
`UniformZeroPeriodicity P B`, and must give computable $Z$ satisfying
[`ComputableSkolemZeroDescription`](../Edition/P/Roth/I/IntegerRecurrenceZeroComputability.lean#L31-L33): $k$ zero iff $k$ is listed finitely or lies in a
listed progression $(s,L)$, $s\le k$, $k\equiv s\pmod L$. Its height is coarser,
$\max\mathrm{encode}$ over the concatenated lists: $\mathrm{natAbs}\le\mathrm{encode}$ by sign
cases, primitive recursive by `list_foldr`
([`P.M96593` height](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L14-L37)). Coarseness is harmless because $B,P$ are only applied at a
dominating $M$.

The lists ([`finiteAndPeriodicZeroLists`](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L58-L64)) are zeros $\le B$ and pairs
$(B+1+t,P)$ for $t<P$ with zero at $B+1+t$. Computability uses a general
`range`/`filter`/`map` combinator proved by identifying it with a conditional-append
`Nat.rec` ([`P.M96593` combinator](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L39-L56)), assembled in
[`P.M96593` computability](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L66-L90). Correctness
([`recurrence_zero_iff_mem_description`](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L92-L141)) derives bounds at $M=\mathrm{encoding}$,
gets $0<L$ and periodicity above $b$, generalizes $b,L$, then runs the representative
argument both ways for arbitrary $k$: $k\le b$ is finite-list membership; $k>b$ transfers to
$s=b+1+(k-(b+1))\bmod L\le k$, $s\equiv k$, which is listed, and conversely a listed start
$s>b$ with $s\le k$, $k\equiv s$ transfers back. Packaging is
[`computable_zeros_of_periodicity`](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean#L143-L145). No first-zero lemma is needed, since
correctness is direct for every $k$.

**Assembly.** [`P.M85133`](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L33-L39) is composition: thirteen named inputs (initial vanishing,
solution, uniqueness, root bound, interpolation, `P.M24575`, integer-root bound, form-height
bound, `P.M10217`, residue collapse, root criterion, `P.M49425`, `P.M55575`) feed
`recurrence_bound_of_hypotheses`; the variants then append:
`early_zero_of_periodic_zeros` ([`P.M85133` bound](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L41-L48));
`early_zero_of_periodic_zeros` and `computable_skolem_period_and_bounds` ([`P.M85133` existence](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L50-L57));
`early_zero_of_periodic_zeros`, `computable_skolem_period_and_bounds`, `computable_recSeqList`, and `skolem_decidable_of_computable_bound` ([`P.M85133` decision](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L59-L67));
or `computable_skolem_period_and_bounds`, `computable_recSeqList`, and `computable_zeros_of_periodicity` ([`P.M85133` zero set](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L69-L76)).
Computability of the evaluator, of $P,B$ from computable $A,C$, and $A,C$ themselves come from those named modules;
`P.M85133` proves the pieces fit across those four variants, and separately packages `ExistsSkolemBound` from `exists_uniform_first_zero_bound` ([`P.M85133` auxiliary input](../Edition/P/Roth/S/SkolemReductionAssembly.lean#L78-L80)).

To read the two cancellation cases use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-03 P.M28172
python3 scripts/inventory.py --read . project-03 P.M28172 | cat -n | sed -n '25,86p'
```
