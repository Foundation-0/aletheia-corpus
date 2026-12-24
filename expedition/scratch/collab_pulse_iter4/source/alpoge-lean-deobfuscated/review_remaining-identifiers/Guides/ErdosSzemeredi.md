# Erdős–Szemerédi over number fields

The first bound uses three sets. The second uses one set repeatedly.
The connection is easiest to see by asking what happens if both the sums
and products grow too slowly. Their slow steps can happen at **different**
times. The first bound has exactly the freedom to handle this.

## The two claims

Let $T_0(x)=x$ and $T_{j+1}(x)=2^{T_j(x)}$. Let $d,n$ be natural numbers,
$F$ any number field with $[F:\mathbb Q]\le d$, and $\varepsilon=1/(n+1)$.
See `Statements.ErdosSzemeredi 29–31` and `Statements.ErdosSzemeredi 43–54`.

**Three sets.** Take nonempty finite $A,B,C\subset F$ with $0\notin A$
and $0\notin C$. Zero is allowed in $B$. For any natural number $N$
bounding all three sizes from above and satisfying
$N\ge N_0(d,n)=T_9(10^9(n+1)^2+d)$, at least one strict inequality holds.

$$
|A+B|>|A||B|N^{-\varepsilon}
\qquad\text{or}\qquad
|A C|>|A||C|N^{-\varepsilon}.
$$

The threshold is on $N$. The sets need not have equal sizes or individually
exceed that threshold. A larger $N$ weakens both lower bounds.

**Many terms.** For any natural $h\ge2$ and any nonempty finite $A\subset F$,
including sets containing zero, let $S_j$ and $P_j$ be all sums and products
of $j$ entries of $A$. Then

$$
|A|^{h-\varepsilon}
\le T_9(10^9h^4(n+1)^2+d+1)\max(|S_h|,|P_h|).
$$

Here the tower is a multiplicative constant. There is no size threshold.
The tuple images in `Statements.ErdosSzemeredi 17–21` permit repetitions and
count each output once. For $A=\{0,1,2\}$, $S_2=\{0,1,2,3,4\}$ and
$P_2=\{0,1,2,4\}$. The value $4$ uses the same input twice in each operation.

The [entry point](../EntryPoints/project-03/ErdosSzemeredi.lean#L43-L50)
pairs two imported proofs. Compare `Statements.ErdosSzemeredi 60–61` with
`Statements.ErdosSzemerediProved 4–21`. Both come from one theorem in
`P.M05309 18–26`, assembled in `P.M64160 99–119`.

## From three sets to many terms

First assume $0\notin A$, put $a=|A|$, and suppose $a\ge M$ where
$M=N_0(d,n')$ and $n'=h^2(n+1)-1$. In this regime the proof gets the
many-term bound with constant **one**.

Suppose instead that both sizes at step $h$ are below $a^{h-\varepsilon}$.
For either sequence of sizes $f(j)$, we have $f(1)=a$. If every step
multiplied the size by more than $a^{1-\varepsilon/h}$, induction would give

$$
f(h)\ge a^{h-(h-1)\varepsilon/h}\ge a^{h-\varepsilon}.
$$

Thus there are $1\le j,k<h$ with

$$
|S_{j+1}|\le a^{1-\varepsilon/h}|S_j|,
\qquad |P_{k+1}|\le a^{1-\varepsilon/h}|P_k|.
$$

This is the induction and contrapositive in `P.M41827 68–93`.
Apply the first theorem with $B=S_j$, $C=P_k$, $N=a^h$ and parameter $n'$.
Tuple counts bound all three sizes by $N$, and a product of nonzero elements
is nonzero. The loss is exactly

$$
N^{-1/(n'+1)}=(a^h)^{-\varepsilon/h^2}=a^{-\varepsilon/h}.
$$

Since $A+S_j\subseteq S_{j+1}$ and $A P_k\subseteq P_{k+1}$, both strict
alternatives are impossible (`P.M41827 95–136`).

For general $A$, remove zero. If fewer than $M$ elements remain, $|A|\le M$
and the maximum of the two image sizes is at least one. Otherwise the remaining
set has at least half the original size and its two images lie inside the
corresponding original images. A single constant $(2M)^h$ covers both cases
(`P.M41827 138–209`). The fourth power of $h$ comes from squaring
$n'+1=h^2(n+1)$. `P.M38159 122–141` absorbs the outer power and factor
of two by adding one inside the ninth tower.

## Why small sum and product sets conflict

The harder implication runs through number-field heights. In `P.M64160 99–115`,
negating the disjunction gives two simultaneous upper bounds. The bridge
`P.M64160 54–61` turns them into the existence claim
[`LocalConcentration`](../Edition/P/Consequences/E/EntropySumProductStateDefinitions.lean#L116-L125)
(`v581810`).
The proof in `P.M37201 142–158` builds a finite set of primes containing the
supports of $A$ and $C$ and applies the preceding selection estimates.
[From small growth to concentration](#from-small-growth-to-concentration)
traces that proof.

Here is what that existence claim means (`P.M77800 110–119`). There are
nonempty finite sets $\Gamma\subset F^\times$ with nonnegative weights summing
to one, a finite prime set $S$, and positive integers $\Delta_q$ for $q\in S$.

* Ratios of two members of the same $\Gamma$ are units outside $S$. At every
  infinite place the absolute values within a set differ by a factor below two.
* Sets of size at least $R_0$ carry at least a quarter of the weight.
* At each $q\in S$, the weighted mean absolute deviation of the orders from
  integer centers depending on $q,\Gamma$ is at most $u\Delta_q$. In the large
  sets the weighted fraction of ordered pairs $(c_0,c)$ with $c=c_0$ or
  $3\,\mathrm{ord}_q(c/c_0-1)\ge\Delta_q$ is at least $1/u$. The fraction
  uses $|\Gamma|^2$ within each set and the original weights across sets.

`P.M64160 63–87` lists the arithmetic inputs used to rule this out. They
bound the number of elements of small height, the proportion of tuples with
a small polynomial relation, and how often units can be close to one at
the primes of $S$. “Small” in `P.M51105 19–26` means a nonzero integral
polynomial of total degree at most $E$ and sum of absolute coefficients at
most $2^E$. The unit estimate requires the absence of such a relation on
the specified tuple, including the auxiliary element.

### From small growth to concentration

The [assembly](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L147-L163)
(`P.M37201 142–158`) uses $\eta=1/(n+1)$, $s=70(n+1)$, $t=2^{16000s^2}$
and $\kappa=2^{-50s}$. It has four steps.

**The primes.** The ring of integers is not a field, so it has a nonzero
prime ideal $p$. Let $P$ consist of $p$ together with every prime at which some
element of $A\cup C$ has nonzero order. A nonzero order of $x$ at $q$ puts $q$ in the
support of $x$ or of $x^{-1}$, so each element contributes finitely many
primes (`P.M37201 23–35`). Thus $P$ is finite and nonempty, and every element
of $A\cup C$ has order zero outside $P$. The set $B$ plays no role here.

**A stuck state.** The [selection step](../Edition/P/Consequences/S/SumProductProofArchitecture.lean#L127-L135)
(`P.M46938 121–129`) receives both small-growth bounds and two lower bounds on
$\log N$ from `P.M37201 135–141`. It also receives the entropy bound of
`P.M37201 134`. Given the size and field hypotheses, that estimate uses the
sum bound $|A+B|$ without the product bound $|AC|$. The base partition is
the [dyadic one](../Edition/P/Consequences/E/EntropySumProductStateDefinitions.lean#L62)
(`P.M77800 56`). Here $c\sim c'$ when $\lfloor\log_2|c|_w\rfloor=\lfloor\log_2|c'|_w\rfloor$
at every infinite place $w$. The output is a state $\sigma$ whose
multiplicative partition refines the dyadic one and which is
[stuck](../Edition/P/Consequences/E/EntropySumProductStateDefinitions.lean#L110-L112)
with parameters $\eta/70$, $\kappa$ and $R_0$. In particular no split of
$\sigma$ is good.

**Two estimates per prime.** The [concentration step](../Edition/P/Consequences/S/SumProductProofArchitecture.lean#L169-L174)
(`P.M46938 163–168`) asks for two facts at each prime of $P$ where a partition
of $\sigma$ fails to keep the orders constant. This can happen on a class of
$\lambda$ in $A'$ or a class of $\mu$ in $C$. For each such prime,
`P.M37201 152–156` first feeds the copy-separation input at $(\eta/70,1/t,t)$
through the valuation-scale input. This gives a depth $\Delta\ge1$ and integer
centers constant on the $\mu$-classes in $C$. The mean absolute deviation
of the orders from these centers is at most
$t\Delta$, and two coupled copies have orders at least $\Delta$ apart with
probability at least $1/t$. The closeness bound, using the copy-entropy
bound at $(\eta/70,\kappa)$, then gives near-pair mass at least
$\kappa_3=2^{-2^{200t^3}}$. The step returns the existence claim with
parameters $(\kappa_3,t,R_0)$.

**Matching the parameters.** A monotonicity lemma (`P.M37201 37–42`) lowers
the pair fraction to $1/u$ and raises the deviation factor to $u$. It uses
$2^{2^{200t^3}}\le u$ and $t\le u$ from `P.M37201 63–71`. This gives the claim
with parameters $(1/u,u,R_0)$ required by the bridge. The [line-by-line
derivation](#1-from-two-failed-bounds-to-a-stuck-state-and-localconcentration)
below gives the inequalities used at each step.

### How the proof bounds the heights of ratios

The height used here is `logHeight₁` divided by $[F:\mathbb Q]$
(`P.M77800 45–49`). Set
$\rho=\sum_{q\in S}\Delta_q\log\mathrm Nq/[F:\mathbb Q]$.
For each large set, average the height of $c/c_0$ over its ordered pairs.
Sum these averages with the original weights of the large sets. The
[first bound](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L18-L25)
on this sum is $H_1=\log 2+2K_1\rho$, where
[the application](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L343-L345)
takes $K_1=u$ and $\kappa=1/u$. The difficulty is that $\rho$ still
depends on the primes and the depths $\Delta_q$.

In the [exclusion argument](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L142-L156)
(`P.M23267 137–272`),
the letters $A,B,C$ now denote real numbers. In the unit estimate, $A$
is the coefficient of $T$, $C$ is `coeffSum2` and $\delta=\kappa^2/(384K_1)$
denotes the local `ε`.
Here $r$ bounds the field degree, $k$ bounds the number of units $u_j$
and $D$ controls the proportion of exceptional tuples. The proof
[sets](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L168-L176)
$T=8H_1/\kappa$ and $B=r\rho+(A+\delta k)T+C$.
[Comparing weighted closeness](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L224-L244)
with the [unit estimate and its two errors](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L184-L215) gives

$$
\frac{k\kappa\rho}{3}\le B+
\frac{k\rho}{3}\frac{D+k}{R_0}+\frac{2k\rho}{3T}H_1.
$$

The [last term](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L245-L255)
equals $k\kappa\rho/12$ by the choice of $T$. The preceding term is
at most as large since $(D+k)/R_0\le\kappa/4$.
This leaves $k\kappa\rho/6\le B$.

Now [expand $B$](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L256-L277).
The choice of $k$ gives
$r+16AK_1/\kappa\le k\kappa/8-1$, and $\delta kT$ adds $k\kappa/24$
to the coefficient of $\rho$. The total is at most $k\kappa/6-1$.
Subtracting leaves $\rho\le 8(A+\delta k)\log 2/\kappa+C=\rho_1$.
Thus the weighted sum is at most $H_0=\log 2+2K_1\rho_1$.

<!-- passage-translation:start -->
### Why the lower bound exceeds $H_0$ by $1/8$

Let $h$ be the [logarithmic height divided by the field degree](../Edition/P/Consequences/E/EntropySumProductStateDefinitions.lean#L55)
(`v818239`, `P.M77800 49`). The [counting lemma](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L103-L140)
(`half_height_le_mean_ratio_height`, `w850898`, `P.M23267 98–135`)
takes $H\ge0$ and a nonempty finite set $\Gamma$ of nonzero elements of $K$.
Suppose every finite set of elements of height at most $H$ has size at most $M$,
and write $N=|\Gamma|\ge2M$.

Fix $c_0\in\Gamma$. Division by $c_0$ is injective, so applying the count
to the image of the filtered set leaves at most $M$ choices of $c$ with
$h(c/c_0)\le H$ (107–115). Each of the remaining terms contributes at
least $H$. The omitted terms are nonnegative, so (116–130)

$$
\sum_{c\in\Gamma}h(c/c_0)\ge(N-M)H\ge NH/2.
$$

Sum over $c_0$ and divide by $N^2>0$ to get a mean of at least $H/2$
(131–135). In the [application](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L273-L291)
(`w506289`, `P.M23267 268–286`), take $H=8H_0+1$. The
[two inputs](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L151-L155)
play different roles. At line 280, `hM` uses the degree bound on $K$ and
the height bound on the image. Separately, `w305649` gives $2M\le R_0$,
and the filter defining the large classes gives $R_0\le N$.

The [configuration](../Edition/P/Consequences/E/EntropySumProductStateDefinitions.lean#L119-L121)
(`P.M77800 113–115`, unpacked at `P.M23267 159`) assigns nonnegative
weights, with total weight at least $1/4$ on the large classes.
Multiply each mean by its original weight and sum **without renormalizing**
(273–283). This gives a lower bound of

$$
\frac{8H_0+1}{2}\cdot\frac14=H_0+\frac18.
$$

The same weighted sum is at most $H_0$ (268–272), so `linarith` closes the
contradiction (284–286).
<!-- passage-translation:end -->

The parameters connecting the two arguments are $u=T_3(3\cdot10^8(n+1)^2+d)$,
$g=2000u^5$, $E=T_5(10^8(g+1)^3)$ and $R_0=2^{(E+2)^g}$.
`P.M23267 288–296` and `P.M23267 338–366` specialize the exclusion argument.
`P.M64160 92–97` records the tower comparisons that make $N_0$ sufficient.

## Three proof chains, line by line

Distinguish what each chain proves from what it imports: the five inputs to
`EntropyToObstructionReduction` are hypotheses intro'd at
[`ThreeSetEstimateAssembly`](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L52-L54)
and specialized here with explicit arguments, while
`exists_stable_state_of_small_growth` is an imported proved theorem applied at
[line 155](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L155-L156);
the five unconditional input lemmas are assembled in
[`three_set_and_many_term_bounds`](../Edition/P/Consequences/E/ExplicitSumProductCorollaries.lean#L27-L31).

### 1. From two failed bounds to a stuck state and `LocalConcentration`

The theorem is `three_set_estimate_of_inputs`
([statement and inputs](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L52-L54)):
it proves `EntropyToObstructionReduction`, i.e. the implication from the
five inputs
[`ExplicitCopyEntropyBound`, `ExplicitCopySeparationOrVanishing`,
`QuotientEntropyGivenProductBound`, `ValuationScaleOfCopySeparation`,
`ExplicitValuationClosenessBound`](../Edition/P/Consequences/E/ExplicitSumProductReductionChain.lean#L60-L67)
to `ObstructionOfSmallSumProduct`. That target says: if
$T_3(3\cdot10^8(n+1)^2)\le u$, $1\le R_0$, $[K:\mathbb Q]\le u$, $A,B,C$ are nonempty and their sizes are at
most $N$, the threshold
$2^{(u+2)^3}(10R_0)^{10(n+1)}\le N$ holds, and **both**
$|A+B|\le|A||B|N^{-1/(n+1)}$ and $|AC|\le|A||C|N^{-1/(n+1)}$
(with $0\notin A$, $0\notin C$), then `LocalConcentration` $K\ (1/u)\ u\ R_0$
holds. Only $A$ and $C$ must exclude zero.
The set $B$ may contain zero. The size hypothesis gives a common upper bound $N$, with no further
lower bound on the individual sets.

**Parameters, then domination by $u$.** Set $s=70(n+1)$,
$t=2^{16000s^2}$, $m=(n+1)^2$, $X=3\cdot10^8(n+1)^2$
([definitions](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L55-L62)).
From $T_3(X)\le u$ get $2^{2^X}\le u$ and $2^X\le u$ via
`Nat.lt_two_pow_self`, then $2\cdot10^{12}m\le u$ (as
$2\cdot10^{12}\le2^{41}$), $2^{50s}(120(n+1))\le u$, and $t\le u$
(since $16000s^2=78\,400\,000m\le X$)
([domination](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L63-L69)).
Hardest is $2^{2^{200t^3}}\le u$: first $200t^3\le2^X$ (exponent
$8+48000s^2\le X$, using $200\le2^8$ and $s^2=4900m$), then powers of
two twice and $T_3(X)\le u$; also $s\le t$, $2^{50s}\le t$
([double exponential](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L70-L78)).

**Real side conditions.** With $\eta=1/(n+1)$: $\eta/70\le1$,
$1\le(\eta/70)s$ (equality), $1\le\eta s$ (indeed $=70$),
$1\le(\eta/70)t$ (as $(\eta/70)t=t/s$), $1\le2^{-50s}t$
([checks](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L79-L102)).
These feed the closeness input at $t$. The copy entropy input at $(s,\eta/70)$ gives
`CopyEntropyBound` $(\eta/70)\ (2^{-50s})$, while
[`ExplicitCopySeparationOrVanishing`](../Edition/P/Consequences/E/ExplicitSumProductReductionChain.lean#L38-L39)
at $(s,\eta/70)$ gives `CopySeparationOrVanishing` $(\eta/70)\ (1/t)\ t$.

**Logarithmic bounds from $N$.** Each factor of
$2^{(u+2)^3}(10R_0)^{10(n+1)}\le N$ is at most $N$, so
$(u+2)^3\log2\le\log N$ and $10(n+1)\log(10R_0)\le\log N$
([logs](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L104-L112)).
With $\log2>1/2$ this gives $(u+2)^3/2\le\log N$ and $u/2\le\log N$
([halving](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L113-L120));
dividing $10(n+1)\log(10R_0)\le\log N$ by $10(n+1)$ gives
$\log(10R_0)\le\eta\log N/10$
([`hR`](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L140-L141)).

**The entropy threshold.** The quotient-entropy input requires
$10^8s^2([K:\mathbb Q]+1)\log(2[K:\mathbb Q]+2)\le\log N$
([its statement](../Edition/P/Consequences/E/ExplicitSumProductReductionChain.lean#L41-L46)).
With $[K:\mathbb Q]\le u$ and $\log x\le x-1$, the log factor is at most
$2u+1$. Now split the product as
$10^8s^2=4.9\cdot10^{11}(n+1)^2$ times $(u+1)(2u+1)$; bound
$(u+1)(2u+1)\le2(u+2)^2$ by `nlinarith`, and
$4.9\cdot10^{11}(n+1)^2\le(u+2)/4$ from $2\cdot10^{12}m\le u$.
The product is at most $(u+2)^3/2\le\log N$
([threshold computation](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L121-L138)).
Similarly $60/(2^{-50s}\eta)=2^{50s}(120(n+1))/2\le u/2\le\log N$
([remaining threshold](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L142-L146)).
The **sumset** bound `hAB` and the size threshold give
`hstart`. Under the uniform law on $A\times B\times C$, the entropy of the $C$-coordinate modulo the
archimedean dyadic setoid, conditional on the product of the $A$- and $C$-coordinates, is at most $\eta\log N/70$
([application](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L139-L141)).

**Finite prime set.** Each $\{q:\mathrm{ord}_q(x)\ne0\}$ is finite:
either sign puts $q$ in the finite support of $x$ or $x^{-1}$, via
`one_lt_of_log_pos`
([finite support](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L21-L40)).
Inserting one prime ideal $p$ (the ring of integers is not a field)
into the union of these supports over $A\cup C$ gives nonempty finite
$P$ with $\mathrm{ord}_q(x)=0$ for every $x\in A\cup C$ and $q\notin P$
([construction](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L147-L154)).
No valuation condition is imposed on $B$.

**Stuck, concentration, weakening.** Using both `hAB` and `hAC` together with `hstart`, the
imported `exists_stable_state_of_small_growth` gives $\sigma$ stuck at
$(\eta/70,2^{-50s},R_0)$ with $\sigma.\mathrm{mu}$ below the archimedean
dyadic setoid
([obtaining $\sigma$](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L155-L156)).
Per bad prime, valuation scale gives spread $(\Delta,m')$ and closeness
gives near-pair mass $\ge2^{-2^{200t^3}}$
([per-prime](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L157-L161)).
`local_concentration_of_stuck` yields `LocalConcentration`
$K\ 2^{-2^{200t^3}}\ t\ R_0$; the proved
[`valuation_condition_mono`](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L42-L47)
(same data, transitivity in the last two components) weakens it to
$(1/u,u)$ using $t\le u$ and $2^{2^{200t^3}}\le u$
([weakening](../Edition/P/Consequences/T/ThreeSetEstimateAssembly.lean#L162-L163)).
This module proves the implication. The inputs are specialised there.

All five inputs have explicit suppliers assembled in
[`three_set_and_many_term_bounds`](../Edition/P/Consequences/E/ExplicitSumProductCorollaries.lean#L27-L31).
Most of their proofs are threshold calculations on top of entropy
estimates cited by statement.

**Copy entropy threshold.** The supplier first proves the bound at
$\kappa=\varepsilon^2e^{-22/\varepsilon}/100$
([proof](../Edition/P/Consequences/E/ExplicitEntropyThresholdReduction.lean#L53-L85)).
If the two conditional entropies sum to less than $e^{-21/\varepsilon}$,
small-entropy summand recovery applies directly. Otherwise the collision
bound applies at $\kappa\le1/4$. Its error
$\kappa(1-\log\kappa)+\kappa\log2$ is at most
$\varepsilon e^{-21/\varepsilon}/2$, since $1-\log\kappa+\log2\le31/\varepsilon$
([error bound](../Edition/P/Consequences/E/ExplicitEntropyThresholdReduction.lean#L16-L51)).
Also $\sqrt\kappa\le\varepsilon/2$. Both error terms are then absorbed by
$\varepsilon/2$ times the entropy sum. The dyadic threshold follows by
monotonicity in $\kappa$
([weakening](../Edition/P/Consequences/E/ExplicitEntropyThresholdReduction.lean#L87-L91)):
for $1\le\varepsilon s$, splitting $50s=18s+32s$ gives
$2^{-50s}\le\kappa$, using $100s^2\le2^{18s}$ and
$2^{-32s}\le e^{-22/\varepsilon}$
([comparison](../Edition/P/Consequences/E/ExplicitEntropyThresholdReduction.lean#L93-L127),
[supplier](../Edition/P/Consequences/E/ExplicitEntropyThresholdReduction.lean#L129-L137)).

**Bounded fibers.** Put $M=2^{5000s^2}$ and $E=2^{1000s^2}$, so
$2^{16000s^2}=M^3E$. The log-loss bound at $1/M$ feeds the separation
estimate, which returns copy separation or vanishing with probability
parameter $(\varepsilon/(24M))^2/2$ and expectation constant
$52/((1/M)(\varepsilon/(24M))^2/2)$
([assembly](../Edition/P/Consequences/C/CoupledIntegerSeparationBounds.lean#L195-L253)).
Since $1/s\le\varepsilon$, the probability parameter is at least
$1/(1152s^2M^2)$. And $1152s^2M^2\le M^3E$, because $2^{16}s^2\le E$.
So the parameter is at least $2^{-16000s^2}$. The expectation constant
is at most $59904s^2M^3\le M^3E=2^{16000s^2}$. Monotonicity in both
parameters gives the stated input at $(1/t,t)$ with $t=2^{16000s^2}$.

**Residue closeness.** The supplier fixes a bad prime and its depth data.
A triple-copy disagreement bound and a refined residue predictor give a
predictor $x_0$ with positive prediction fraction
([supplier](../Edition/P/Consequences/R/ResidueRecoveryAndProbabilityBounds.lean#L320-L350)).
The predictor $x_0$ bounds the residue entropy of the second coordinate
given its local ball. Refined product entropy then bounds the entropy
of the refined product residue. If $C$ is `constC7` and $H$ is `entropyBudget3`,
the probability estimate gives near-pair mass at least
$((\kappa/8)\exp(-8(2C+2H)/\kappa))^2$. A separate comparison bounds
this square from below by $2^{-2^{200t^3}}$, using $1/t\le\kappa$
and absorbing polynomial factors into $2^{200t^3}$
([comparison](../Edition/P/Consequences/R/ResidueRecoveryAndProbabilityBounds.lean#L200-L318)).
**Quotient entropy.** The supplier is
[`archimedean_fiber_estimate`](../Edition/P/Consequences/A/ArchimedeanFiberAndThresholdBounds.lean#L308-L386).
Under the uniform law on $A\times B\times C$ it bounds the entropy of the
archimedean dyadic class of $c$ given $ac$ by $\eta\log N/70$.
It sets $\theta=e^{-60\log36/\eta}/2$, so $0<\theta<1/4$ and
$\log(1/(2\theta))=60\log36/\eta$
([choice of $\theta$](../Edition/P/Consequences/A/ArchimedeanFiberAndThresholdBounds.lean#L316-L330)).
Call a triple good when at every infinite place $w$ the dyadic scale
$\lfloor\log_2w(c)\rfloor$ lies among the scale differences of $A$ and $B$
at threshold $\theta$. Since $36^{15\log N/\log(1/(2\theta))}=N^{\eta/4}$,
a cited estimate bounds the probability of a bad triple by
$([K:\mathbb Q]+1)N^{-\eta/4}$
([bad triples](../Edition/P/Consequences/A/ArchimedeanFiberAndThresholdBounds.lean#L341-L348),
[probability](../Edition/P/Consequences/A/ArchimedeanFiberAndThresholdBounds.lean#L376-L381)).
Given $(ac,b)$, the good triples meet at most $(k+1)^r$ classes, where
$k=\lfloor50\log^2N/\theta^2\rfloor$ and $r\le[K:\mathbb Q]$ is the number
of infinite places, and at most $N$ classes occur in all. A good-fibre
entropy bound then gives at most $\log2+r\log(k+1)+\Pr(\text{bad})\log N$
([fibres](../Edition/P/Consequences/A/ArchimedeanFiberAndThresholdBounds.lean#L349-L366)).
Conditioning on $b$ as well changes nothing, since $b$ is independent of
$(a,c)$ under the uniform law. The threshold calculation and the bound
$10^8s^2([K:\mathbb Q]+1)\log(2[K:\mathbb Q]+2)\le\log N$ make the total
at most $\eta\log N/70$
([threshold](../Edition/P/Consequences/A/ArchimedeanFiberAndThresholdBounds.lean#L331-L337),
[conclusion](../Edition/P/Consequences/A/ArchimedeanFiberAndThresholdBounds.lean#L367-L386)).

**Valuation scale.** The supplier is
[`class_median_entropy_result`](../Edition/P/Consequences/F/FiniteEntropyAndClassMedians.lean#L407-L529).
Fix a stuck state and a bad prime $q$, so the $q$-adic order is not constant
on some $\lambda$-class of $A'$ or on some $\mu$-class of $C$. Take integer
medians of the order over classes: $m_\lambda(a)$ over the class of $a$ in
$A'$ and $m_\mu(c)$ over the class of $c$ in $C$
([medians](../Edition/P/Consequences/F/FiniteEntropyAndClassMedians.lean#L416-L417)).
Put $X(a)=\mathrm{ord}_q(a)-m_\lambda(a)$ and $Y(c)=\mathrm{ord}_q(c)-m_\mu(c)$.
Within each class, $X$ is positive on at most half of the mass and negative
on at most half, and so is $Y$
([half bounds](../Edition/P/Consequences/F/FiniteEntropyAndClassMedians.lean#L418-L432)).
Since $\mathrm{ord}_q(ac)=\mathrm{ord}_q(a)+\mathrm{ord}_q(c)$ and medians
are constant on classes, the triple $(ac,\text{class of }a,\text{class of }c)$
determines $X+Y$
([determination](../Edition/P/Consequences/F/FiniteEntropyAndClassMedians.lean#L435-L451)).
The stuck state supplies the entropy alternatives for the one-sided tail events
$sX>\rho$ and $sY>\rho$ for $s\in\{1,-1\}$ and $\rho>0$
([alternatives](../Edition/P/Consequences/F/FiniteEntropyAndClassMedians.lean#L452-L482)).
These are the hypotheses of the copy separation input, applied to the
uniform law on $A'$ and the product law on $B\times C$
([application](../Edition/P/Consequences/F/FiniteEntropyAndClassMedians.lean#L483-L485)).
If $X$ and $Y$ vanish almost surely, the order equals the median on every
class, so it is constant on every class, which contradicts the choice of $q$
([vanishing case](../Edition/P/Consequences/F/FiniteEntropyAndClassMedians.lean#L486-L509)).
Otherwise the input gives $\Delta\ge1$ with copy separation mass at least
$\kappa_1$ for $Y$ and $\mathbb E|X|+\mathbb E|Y|\le K_1\Delta$. The spread
uses $m=m_\mu$: dropping $\mathbb E|X|\ge0$ bounds the expected distance to
the median, and two copies with the same class of $c$ share its median, so
their difference in $Y$ is their difference in order
([spread](../Edition/P/Consequences/F/FiniteEntropyAndClassMedians.lean#L510-L529)).

### 2. Tower estimates: why the ninth tower absorbs everything

`PrimeDefects` packages four facts: monotonicity in the input,
$x\le T_j(x)$, the nested threshold inequality, and the many-term
tower inequality
([definition](../Edition/P/Consequences/E/ExplicitSumProductReductionChain.lean#L98-L103)).
All are proved in one module. Write $T_j$ for `expTower j`.

**Elementary lemmas.** Input monotonicity is induction on $j$;
height monotonicity follows from $T_{i+j}(x)=T_i(T_j(x))$
([monotonicity](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L14-L34)).
The workhorse is doubling $2T_j(x)\le T_j(x+1)$ ($j\ge1$): equality at
$j=1$, and for $j\ge2$ both sides are powers of two, reducing to
$T_{j-1}(x)+1\le T_{j-1}(x+1)$ (induction hypothesis, plus
$1\le T_{j-1}(x)$)
([doubling](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L36-L46)).
Likewise $(T_jx)^2\le T_j(x+1)$ for $j\ge2$, hence a product of two
numbers $\le T_j(x)$ is $\le T_j(x+1)$: at height $\ge2$, one input
level absorbs a multiplication or squaring
([square and product](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L48-L55)).

**The nested bound.** With $a=3\cdot10^8(n+1)^2+d$, $u=T_3(a)$,
$g=2000u^5$ and $E=T_5(10^8(g+1)^3)$, the goal is
$2^{(u+2)^3}(10\cdot2^{(E+2)^g})^{10(n+1)}\le T_9(a+10)$, after which
input monotonicity and $a+10\le10^9(n+1)^2+d$ finish
([setup and reduction](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L57-L68)).
Everything is first pushed into height $3$. Since $T_3(1)=16\le u$,
doubling gives $u+2\le T_3(a+1)$; squaring twice (each squaring costs
one input level) gives $((u+2)^2)^2\le T_3(a+3)$, and
$(u+2)^3\le((u+2)^2)^2$ since the base is $\ge1$
([cube at height 3](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L69-L80)).
Also $g+1\le T_3(a+3)$: from $u\ge16$, $u^3\ge4096$, so
$2000u^5+1\le u^3u^5=((u^2)^2)^2$, and the right side is reached from
$u\le T_3(a)$ by three squarings
([bound for $g$](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L81-L87)).
Finally $10^8\le g+1$ (as $g\ge2000\cdot16^5>10^8$), so
$10^8(g+1)^3\le(g+1)^4=((g+1)^2)^2\le T_3(a+5)$ by two more squarings
([bound for $10^8(g+1)^3$](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L88-L97)).

Height is then traded for input: $E=T_5(\cdot)\le T_5(T_3(a+5))=T_8(a+5)$
by `tower_add`; doubling gives $E+2\le T_8(a+6)$; height monotonicity
gives $g\le T_7(a+6)$. Now the key computation:
$(E+2)^g\le T_8(a+6)^g=2^{T_7(a+6)\cdot g}\le2^{T_7(a+7)}=T_8(a+7)$,
where the middle step is the product lemma at height $7$ — both
factors are $\le T_7(a+6)$
([lifting $E$ to height 8](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L98-L115)).
Hence $2^{(E+2)^g}\le T_9(a+7)$, then
$10\cdot2^{(E+2)^g}\le T_9(a+8)$ (product lemma at height $9$, using
$10\le a+7\le T_9(a+7)$), then raising to $10(n+1)$ costs one more
level: the exponent $T_8(a+8)\cdot10(n+1)$ is a product of two
numbers $\le T_8(a+8)$, since $10(n+1)\le a$. So
$(10\cdot2^{(E+2)^g})^{10(n+1)}\le T_9(a+9)$. The other factor
$2^{(u+2)^3}\le T_9(a+9)$ comes from $(u+2)^3\le T_3(a+3)$ by height
monotonicity, and the product lemma at height $9$ combines them into
$T_9(a+10)$
([assembly at height 9](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L116-L125)).

**The many-term tower.** For $h\ge2$,
$(2T_9(10^9(h^2(n+1)-1+1)^2+d))^h\le T_9(10^9h^4(n+1)^2+d+1)$.
Cancelling $-1+1$ (valid since $h^2(n+1)>0$) writes the inner input as
$c=10^9h^4(n+1)^2+d$. As $h+1\le c$ (crude: $h\le h^4\le h^4(n+1)^2$,
and the factor $10^9$ absorbs the $+1$), also $h+1\le T_8(c)$.
Unfolding $T_9=2^{T_8}$ and using `pow_succ'`/`pow_mul`, the left side
is $2^{(T_8(c)+1)h}$; it suffices that
$(T_8(c)+1)h\le(T_8(c))^2\le T_8(c+1)$, where the first inequality is
$(T+1)h=Th+h\le T(h+1)\le T^2$ using $h+1\le T$, discharged by
`nlinarith` from that product bound, and the second is the squaring
lemma at height $8$
([proof](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L127-L143)).
The four components are assembled as
`⟨fun j _ _ h => tower_mono_input j h, le_tower, nested_expression_le_tower_nine, pow_two_mul_tower_nine_le⟩`
([`tower_growth_estimates`](../Edition/P/Consequences/E/ExponentialTowerGrowthEstimates.lean#L145-L146)).

In `cases_of_input_bound`, negating the three-set disjunction gives
both upper bounds; with $u=T_3(3\cdot10^8(n+1)^2+d)$, $g=2000u^5$,
monotonicity gives $T_3(3\cdot10^8(n+1)^2)\le u$ and the nested
inequality (with $N_0\le N$) gives the threshold, so obstruction and
exclusion contradict each other
([three-set half](../Edition/P/Consequences/E/ExplicitSumProductReductionChain.lean#L108-L121));
the many-term half telescopes at $n'=h^2(n+1)-1$ and applies the
second tower inequality
([many-term half](../Edition/P/Consequences/E/ExplicitSumProductReductionChain.lean#L122-L125)).

### 3. The slow step: helpers, induction, and deleting zero

**Set-algebra helpers.** Writing $S_j,P_j$ for `sums2`/`productSet`:
$A\subseteq S_1,P_1$ via the constant tuple, and
$A+S_j\subseteq S_{j+1}$, $AP_k\subseteq P_{k+1}$ by prepending with
`Fin.cons` (entries checked by `Fin.cases`: head from $A$, tail from
the old tuple)
([inclusions](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L16-L48)).
Also $|S_j|,|P_j|\le|A|^j$ (image of the tuple finset), nonemptiness is
preserved, both operations are monotone in $A$, and — crucially for
the $C$ slot — $0\notin P_j(A)$ when $0\notin A$, since a product
equal to $0$ would force a zero factor (`prod_ne_zero_iff`)
([counts and zero exclusion](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L44-L71)).

**Induction from step growth.** For $a>0$, if $f(1)\ge a$ and every step
$1\le j<h$ satisfies $f(j+1)>a^{1-\delta}f(j)$, then
$f(j)\ge a^{\,j-\delta(j-1)}$ for $1\le j\le h$
([`pow_le_of_step_growth`](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L73-L85)).
The induction step is pure exponent algebra:
$(j+1)-\delta j=(1-\delta)+(j-\delta(j-1))$ by `ring`, then
`Real.rpow_add` splits $a$ to that power as a product, the induction
hypothesis bounds one factor, and the strict step hypothesis (weakened
to $\le$) bounds the other. The contrapositive is the slow-step lemma:
for $a\ge1$, $\varepsilon\ge0$, $h\ge1$ and $f(1)\ge a$, if $f(h)<a^{h-\varepsilon}$, some $1\le j<h$ has
$f(j+1)\le a^{1-\varepsilon/h}f(j)$. Otherwise the previous lemma with
$\delta=\varepsilon/h$ gives $f(h)\ge a^{h-(\varepsilon/h)(h-1)}$, and
$(\varepsilon/h)(h-1)=\varepsilon-\varepsilon/h\le\varepsilon$, so
$f(h)\ge a^{h-\varepsilon}$ — contradiction
([`exists_slow_growth_step`](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L87-L98)).

**Contradiction at $N=a^h$.** Fix $h\ge2$, $\varepsilon>0$ and a number field of degree at most $d$. Take nonempty $A$ with $0\notin A$ and $a=|A|\ge N_0$. Suppose
both $|S_h|,|P_h|<a^{h-\varepsilon}$ (the negation of
$a^{h-\varepsilon}\le\max(|S_h|,|P_h|)$). Get slow steps $j$ for sums and $k$ for
products, using $A\subseteq S_1,P_1$ for $f(1)\ge a$
([slow steps found](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L100-L120)).
Apply the three-set hypothesis with
$(A,B,C,N)=(A,S_j,P_k,a^h)$: nonemptiness from the helpers,
$0\notin A$ by assumption, $0\notin P_k$ by the zero lemma, sizes by
$|S_j|\le a^j\le a^h$ (and similarly for $P_k$), and the threshold by
$N_0\le a\le a^h$. The exponent converts as
$(a^h)^{-\varepsilon/h/h}=a^{-\varepsilon/h}$ via
`Real.rpow_natCast_mul`, and $a^{1-\varepsilon/h}=a\cdot a^{-\varepsilon/h}$
via `Real.rpow_add`. If the sum alternative held, then
$a|S_j|a^{-\varepsilon/h}<|A+S_j|\le|S_{j+1}|$, contradicting the slow
sum step (the inclusions give the middle cardinality inequality); the
product alternative contradicts the slow product step identically
([conversion and contradiction](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L121-L141)).
Hence $a^{h-\varepsilon}\le\max(|S_h|,|P_h|)$ with constant $1$ — this
is the proved core lemma, conditional on the three-set hypothesis at
exponent $\varepsilon/h/h$.

**Deleting zero.** For general nonempty $A$ and $h\ge2$, set $\varepsilon=1/(n+1)$,
$n'=h^2(n+1)-1$, so $n'+1=h^2(n+1)$ and
$\varepsilon/h/h=1/(n'+1)$ by field simplification; the three-set
hypothesis at $n'$ is therefore exactly the shape the core lemma
needs, with $M=N_0(d,n')\ge1$
([parameter change](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L143-L163)).
The claim proved is
$\frac1{2^hM^h}a^{h-\varepsilon}\le\max(|S_h|,|P_h|)$. If
$|A\setminus\{0\}|<M$, then $|A|\le|A\setminus\{0\}|+1\le M$ (via
`pred_card_le_card_erase`), so $a^{h-\varepsilon}\le M^h$ and the left
side is at most $2^{-h}\le1\le\max(|S_h|,|P_h|)$, using nonemptiness of $S_h$
([small case](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L166-L184)).
If $|A\setminus\{0\}|\ge M$, apply the core lemma to
$A'=A\setminus\{0\}$, with $a'=|A'|\ge M\ge1$ and $0\notin A'$ by
`notMem_erase`. Its images lie in those of $A$ by monotonicity, and
$a\le2a'$ because $a\le a'+1\le2a'$. Hence
$a^{h-\varepsilon}\le(2a')^{h-\varepsilon}
=2^{h-\varepsilon}a'^{\,h-\varepsilon}\le2^h a'^{\,h-\varepsilon}$,
the $2^h$ cancels, and $M^{-h}\le1$ is dropped by `div_le_self`
([large case](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L185-L209)).
Multiplying through by $2^hM^h=(2M)^h$ gives
$a^{h-\varepsilon}\le(2M)^h\max(|S_h|,|P_h|)$ — the stated
`ManyFoldWith2` constant $(2N_0(d,n'))^h$
([rearrangement](../Edition/P/Consequences/M/ManyTermGrowthFromThreeSets.lean#L210-L214)).
This is `SumProductTelescoping`: many-term growth *from* any three-set
bound, the $h^4$ coming from squaring $n'+1=h^2(n+1)$ (§2).

## Reading the source

References give inclusive lines in the Alpöge–Anonymous–Claude archive
`project-03`. Use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-03 P.M41827
python3 scripts/inventory.py --read . project-03 P.M41827 | cat -n | sed -n '95,136p'
```

Compare [Polynomial values](PolynomialValues.md) for another image count and
[Four-term equations](FourTermEquation.md) for a different use of prime
valuations and heights. This source reading does not independently verify the
imported estimates. No Lean rebuild was run.
