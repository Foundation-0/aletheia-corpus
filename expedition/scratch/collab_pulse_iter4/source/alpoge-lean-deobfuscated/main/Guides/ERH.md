# How the extended Riemann hypothesis reaches the critical line

The decisive question in this argument is **why a weighted upper bound for primes should give a function with no zeros**.
The proof continues a derivative, takes a primitive and exponentiates. A separate functional equation then reflects any offending zero across the critical line.

This guide follows the Alpöge–Anonymous–Claude `project-zeros` source.
The [reading edition](../EntryPoints/project-zeros/ExtendedRiemannHypothesisB.lean#L12-L19) names two imported declarations.
The mathematics below is in the original archive. This is a source walkthrough, without a fresh Lean build or independent verification of the estimates.

## Start with the quantifiers

`Statements.ExtendedRiemannHypothesis 8–12` asks whether every number field $K$ in `Type` admits an entire function $Z$ satisfying

$$
Z(s)=(s-1)\zeta_K(s)\quad(\Re s>1),\qquad
\Re s>0\ \text{and}\ Z(s)=0\ \Longrightarrow\ \Re s=\tfrac12.
$$

The equality with `NumberField.dedekindZeta` is required only on the right of $1$.
The zero condition applies to $Z$ at $1$ as well. It says nothing about zeros with $\Re s\le 0$, or whether any zeros exist.

## Which `erhProof` supplies the result?

The archive uses `w012975` twice. Both declarations read as `erhProof` in Lean, so follow the namespace.
[`Consequences.erhProof`](../Edition/P/Zeta/U/UnconditionalRiemannConsequences.lean#L17-L18) supplies two proved inputs.
[`AuxiliaryInterpolation.erhProof`](../Edition/P/Zeta/I/InverseGammaFactorProperties.lean#L71-L74) takes those inputs as hypotheses and constructs the entire function field by field.

| Source in `project-zeros` | Step in the reading edition |
| --- | --- |
| `Statements.ExtendedRiemannHypothesisProvedB 8–10` | [The wrapper](../Edition/Statements/ExtendedRiemannHypothesisProvedB.lean#L13-L15) checks the statement equality by `rfl` (`w118672`). The proof `published_result` (`w765667`) uses `Consequences.erhProof` directly. |
| `P.M62342 13–16` | [`internalERH`](../Edition/P/Zeta/A/ArtinRiemannHypothesisStatements.lean#L19-L22) (`w920300.w740790`) spells out the quantifiers above. |
| `P.M80051 11–12` | [The outer proof](../Edition/P/Zeta/U/UnconditionalRiemannConsequences.lean#L17-L18) applies `internal_erh_of_inputs` (`w551064`) to [the functional equation](../Edition/P/Analytic/Z/ZetaCharacterCompatibility.lean#L41) (`w797686`) and [the zero-free region](../Edition/P/ZeroEstimates/F/FieldHypothesesAssembly.lean#L18-L23) (`w578280`). |
| `P.M05175 72–73` | [`internal_erh_of_inputs`](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L77-L78) passes both arguments to the inner proof in `P.M33739 66–69`. |

To inspect the numbered originals, get `Arithmetic_part12of14.tar.gz` from [MIT’s source page](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
With that archive at the repository root, substitute any module and line range below in this [inventory command](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-zeros P.M33739 | cat -n | sed -n '66,128p'
```

## The two inputs have different jobs

1. **Completion** (`w230043`, [`P.M79029 55–59`](../Edition/P/Zeta/H/HeckeCharacterLFunctions.lean#L61-L65)). There is an entire $\xi$ with $\xi(1-s)=\xi(s)$ everywhere. For $\Re s>1$ it equals
   $s(s-1)D^{s/2}\Gamma_{\mathbb R}(s)^{r_1}\Gamma_{\mathbb C}(s)^{r_2}\zeta_K(s)$,
   where $D$ is the absolute discriminant and $r_1,r_2$ count real and complex places.
2. **Nonvanishing** (`w697485`, [`P.M87040 11–17`](../Edition/P/ZeroEstimates/Z/ZeroFreeRegionsForDedekindZeta.lean#L16-L22)). On $U=\{\Re s>1/2\}$ there is a holomorphic, nowhere zero $W$ agreeing with $(s-1)\zeta_K(s)$ for $\Re s>1$.
   No extension of $W$ outside $U$ is required.

Here is how `P.M33739 66–128` uses them.

* **Remove the archimedean factors.** [`P.M33739 19–60`](../Edition/P/Zeta/I/InverseGammaFactorProperties.lean#L24-L65) · Define $A(s)=D^{-s/2}\Gamma_{\mathbb R}(s)^{-r_1}\Gamma_{\mathbb C}(s)^{-r_2}$ using powers of reciprocal gamma functions.
  `w989352` proves it entire. At least one place exists since $r_1+2r_2=[K:\mathbb Q]>0$, so `w180505` gives $A(0)=0$. By `w271190`, $A(s)\ne0$ throughout $\Re s>0$.
* **Remove a zero at the origin.** [`P.M33739 70–92`](../Edition/P/Zeta/I/InverseGammaFactorProperties.lean#L75-L97) · Set $H=\xi A$ and let $Z$ be `dslope H 0`.
  Since $H(0)=0$, this equals $H(s)/s$ for $s\ne0$ and uses the derivative at $0$. The removable singularity lemma gives an entire function.
  Cancelling factors on $\Re s>1$ recovers the prescribed values.
* **Identify the two continuations.** [`P.M33739 93–106`](../Edition/P/Zeta/I/InverseGammaFactorProperties.lean#L98-L111) · $Z$ and $W$ agree near $2$. The identity theorem on the convex half-plane $U$ gives $Z=W$ there, hence no zeros there.
* **Reflect a putative zero.** [`P.M33739 107–128`](../Edition/P/Zeta/I/InverseGammaFactorProperties.lean#L112-L133) · If $0<\Re s<1/2$ and $Z(s)=0$, nonvanishing of $A(s)$ forces $\xi(s)=0$.
  Then $\xi(1-s)=0$ and $1-s\ne0$, so $Z(1-s)=0$, contradicting $1-s\in U$.
  The symmetry belongs to $\xi$. Only the implication about zeros transfers to $Z$.

### Why the argument covers $s=1$

The defining equality with $(s-1)\zeta_K(s)$ only holds for $\Re s>1$, so substituting $s=1$ there would be invalid.
Instead, $1$ lies inside $U$. The [identity theorem step](../Edition/P/Zeta/I/InverseGammaFactorProperties.lean#L102-L111) gives $Z(1)=W(1)\ne0$.

Two local names in the reading draft are easy to reverse. In the [unpacking of the zero-free hypothesis](../Edition/P/Zeta/I/InverseGammaFactorProperties.lean#L74),
`hWNonzero` supplies **agreement** on $\Re s>1$, while `hWZeta` supplies **nonvanishing** on $U$.
The [order of the conjuncts](../Edition/P/ZeroEstimates/Z/ZeroFreeRegionsForDedekindZeta.lean#L16-L19) explains both uses.

## Where the functional equation enters

Follow `P.M73338 36` and `P.M14008 9` to `w961512` in `P.M44861 54–63`.
The proof chooses fractional ideals $J_i$ representing the ideal classes, a permutation $\pi$ and pairs of entire functions $E_i,\widehat E_i$.

* `P.M45357 27–46` (`w270045`) supplies a finite decomposition of $\zeta_K$ and the reindexing rule for the dual sums.
* `P.M56506 55–76` (`w250920`) supplies the analytic transformation formula. In this application both lattices are $J_i$, the weight is $1$ and the set of sign places is empty. This forces the fourth root of unity in that formula to equal $1$.

Writing $a_i=N(J_i)$, `P.M44861 78–121` obtains

$$
E_i(s)=\frac{\widehat E_i(1-s)}{a_i\sqrt D},\qquad
\widehat E_i(s)=(a_i D a_{\pi(i)})^s E_{\pi(i)}(s).
$$

Thus under $s\mapsto1-s$ the term $D^{s/2}a_i^s E_i(s)$ becomes the corresponding term indexed by $\pi(i)$.
The algebra of positive real bases raised to complex powers is `w009331` in `P.M44861 16–33`.
`P.M44861 122–153` sum these terms, divide by the order of the torsion subgroup of units and verify the formula on $\Re s>1$.

<details>
<summary>Where does the Dirichlet GRH proof branch off?</summary>

Start at [`main_hypotheses_hold`](../Edition/P/ZeroEstimates/F/FieldHypothesesAssembly.lean#L18-L23) (`P.M26845 13–18`). The next theorem, `main_statement_proof`, feeds that record to the Dedekind criterion used above. A second caller, [`galois_shareKernelBound`](../Edition/P/ZeroEstimates/D/DirichletLFunctionZeroFreeAssembly.lean#L17-L25) (`P.M48669 11–19`), extracts unbounded limit data from the same record. It combines the resulting estimate with `frobeniusShare_isShare`. Together with `riemann_hypothesis` this supplies both arguments of [`dirichlet_grh_of_kernel_and_rh`](../Edition/P/ZeroEstimates/D/DirichletGRHFromShareKernelAndRH.lean#L17-L19) (`P.M01869 10–12`). Thus `dirichlet_grh` (`w644458`) is a parallel conclusion.

The [two Dirichlet statements](../Edition/P/ZeroEstimates/D/DirichletZeroFreeRegionAndGRH.lean#L14-L20) (`P.M05715 9–15`) differ in scope. Nonvanishing for $\Re s>1/2$ excludes the pair $\chi=1,s=1$. The critical-line conclusion concerns every character but only zeros in $0<\Re s<1$. Here is how the proof passes between them.

1. [Change level](../Edition/P/ZeroEstimates/Z/ZerosTransferToPrimitiveCharacter.lean#L15-L39) (`P.M85468 8–32`). The strip gives $s\ne1$ and $|\chi_{\rm prim}(p)p^{-s}|\le p^{-\Re s}<1$. No extra Euler factor can account for the zero.
2. [Split on the conductor](../Edition/P/ZeroEstimates/D/DirichletGRHByPrimitiveReduction.lean#L18-L31) (`P.M80070 11–24`). Conductor one makes the primitive character principal, so ordinary RH applies. Otherwise primitivity rules out the principal character, and right-half-plane nonvanishing immediately excludes $\Re s>1/2$.
3. [Reflect a left-hand zero](../Edition/P/ZeroEstimates/P/PrimitiveCharacterCriticalLineZeros.lean#L17-L55) (`P.M02609 9–47`). Write $\chi$ for the primitive character. From $L(\chi,s)=\Lambda(\chi,s)/\gamma_\chi(s)=0$, Lean needs $\gamma_\chi(s)\ne0$ to infer that the numerator vanishes. Parity selects $\Gamma_{\mathbb R}(s)$ or $\Gamma_{\mathbb R}(s+1)$, both at arguments of positive real part. Applying the functional equation to **the inverse character** puts $\Lambda(\chi,s)$ on the multiplying side and gives $\Lambda(\chi^{-1},1-s)=0$. Now `zero_div` suffices in the reverse direction. The inverse is still nonprincipal and $\Re(1-s)>1/2$, contradicting nonvanishing.

</details>

## The input about primes

[Arithmetic parameters and the finite bound](#passage-1-how-large-must-the-arithmetic-witness-be) · [Weighted integrability](#passage-2-why-a-one-sided-bound-gives-weighted-absolute-integrability) · [Source dictionary](#source-dictionary)

The second argument of `P.M80051 11–12` leads to `P.M26845 13–18`.
There `w257672` assembles five fields of `w568843`, and `w578280` applies `w442776` to that record.
To see what the record buys, read `P.M13249 24–37` from the inside out.

Fix a Galois number field $L/\mathbb Q$ and let $\Gamma=\operatorname{Gal}(L/\mathbb Q)$ have order $n$.
For a rational prime $p$ away from the discriminant, let $a_c(p)$ be the fraction of primes over $p$ at which $c\in\Gamma$ is arithmetic Frobenius.
Else put $a_c(p)=0$. Let $\mathcal Q$ consist of primes with $a_1(p)=1$.
These are `w761053` and `w844987` in `P.M29208 50–58`.
`P.M48539 20–34` proves nonnegativity, total weight at most one, and equality for all but finitely many primes.

Define $F(y)=\int_0^y (1-\max(1-u,0)^4)/u\,du$ as in `P.M40988 12–16`.
The estimate `w238839` in `P.M29208 27–32` takes the following form for each $0<\delta<1/2$.

$$
\sum_{p\in S} a_c(p)\log p
\left(\frac{F(x/p)}x-\frac{F(qx/p)}{qx}\right)
\le \frac4n\log q+C x^{-\delta}.
$$

There exists $A\ge1$ such that for every real $B$ there exists $C$ so the inequality holds for all sufficiently large $x$,
all $q\in\mathcal Q$ between $x^A$ and $x^B$, all $c$ and every finite set $S$ of primes.
The order matters. The error constant may depend on $B$ but must work uniformly in $q,c,S$.
A separate input `w924064` in `P.M18924:23` supplies `w812585` (`P.M29208 23–25`). It is [`isLogDenseModuli_splitPrimes`](../Edition/P/ZeroEstimates/S/SplitPrimesLogDensityAndDyadicBound.lean#L29-L105). For $0<A$ it produces $B$ so that $\sum_{x^A\le q\le x^B,\,q\in\mathcal Q}1/q\ge1$ for all large $x$.

Write $\Phi(\varepsilon)=\sum_{q\in\mathcal Q}q^{-(1+\varepsilon)}$ and $n=[L:\mathbb Q]$. Two inputs are used, and both are traced after this argument.

The [first](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L112-L114) gives $|n\Phi(\varepsilon)-\log(1/\varepsilon)|\le K$ for small $\varepsilon>0$. The [second](../Edition/P/ZeroEstimates/L/LogWeightedPrimeSeriesNearOne.lean#L58-L59) bounds $\sum_p(\log p)p^{-(1+\varepsilon)}\le C/\varepsilon$.

Set $M=e^{3n+2\max(K,0)}$, $a=1/(MeCA)$ and $B=C/a+1$. At $\varepsilon=a/\log x$, the first input applied at $\varepsilon$ and $M\varepsilon$ gives $\Phi(\varepsilon)-\Phi(M\varepsilon)\ge3$, because $\log M-2K\ge 3n$.

A [pointwise bound](../Edition/P/ZeroEstimates/S/SplitPrimeReciprocalWindow.lean#L27-L31) bounds that difference from above by the window sum over $x^A\le q\le x^B$ and two tails. Write $S(t)=\sum_p (\log p)p^{-(1+t)}$. The first tail is bounded by $M\varepsilon e S(1/(A\log x))\le M a e C A=1$. The second is bounded by $S(\varepsilon)/(B\log x)\le C/(aB)\le1$. The window sum is therefore at least $1$.

**Where the two inputs come from.** Both are proved from the pole at $s=1$, of $\zeta_L$ for the first and of $\zeta$ for the second.

1. **The prime-norm series.** [`split_prime_dirichlet_log_bound`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L112-L188) (`w225785`, `P.M77887 106–182`) starts from
   [`dedekindZeta_eq_exp_prime_sum`](../Edition/P/ZeroEstimates/D/DedekindZetaExponentialPrimeExpansion.lean#L21-L24) (`w191062`, `P.M48857 15–18`), used here by statement:
   $\zeta_L(w)=\exp\bigl(\sum_pN_p\,p^{-w}+h(w)\bigr)$ for $\operatorname{Re}w>1$, where $N_p$ counts the prime ideals of norm $p$ and $h$ is differentiable on $\operatorname{Re}w>1/2$. At $w=1+\varepsilon$, taking norms and
   logarithms gives $\log\|\zeta_L(1+\varepsilon)\|=S(\varepsilon)+\operatorname{Re}h(1+\varepsilon)$ with $S(\varepsilon)=\sum_pN_p\,p^{-(1+\varepsilon)}$
   ([`P.M77887 143–147`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L149-L153)).
2. **Split and ramified primes.** For $p\nmid\operatorname{disc}L$, [`primesOfNormCount_galois`](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L73-L74) (`w001740`, `P.M48539 67–68`, [proof below](#where-the-split-prime-count-comes-from)) gives $N_p=n$ when $p$ splits
   completely and $N_p=0$ otherwise. A prime dividing the discriminant is never in $\mathcal Q$, since its Frobenius share is $0$
   ([`P.M77887 21–23`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L27-L29)). So $S(\varepsilon)=n\Phi(\varepsilon)+\sum_{p\mid\operatorname{disc}L}N_p\,p^{-(1+\varepsilon)}$
   ([`P.M77887 66–78`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L72-L84), [`96–104`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L102-L110)), and the finite sum lies between $0$ and
   $K'=\sum_{p\mid\operatorname{disc}L}N_p$ because $p^{-(1+\varepsilon)}\le1$ ([`P.M77887 84–94`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L90-L100)).
3. **The residue fixes $K$.** Mathlib's `tendsto_sub_one_mul_dedekindZeta_nhdsGT` says $(s-1)\zeta_L(s)$ tends to the residue $\rho\ne0$ as $s\to1^+$, so for small $\varepsilon$ the number
   $\log\varepsilon+\log\|\zeta_L(1+\varepsilon)\|$ is within $1$ of $\log\|\rho\|$. Continuity of $h$ at $1$ gives $|\operatorname{Re}h(1+\varepsilon)|\le\|h(1)\|+1$
   ([`P.M77887 130–134`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L136-L140), [`151–158`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L157-L164)). Since
   $n\Phi(\varepsilon)-\log(1/\varepsilon)=\bigl(\log\varepsilon+\log\|\zeta_L(1+\varepsilon)\|\bigr)-\operatorname{Re}h(1+\varepsilon)-\sum_{p\mid\operatorname{disc}L}N_p\,p^{-(1+\varepsilon)}$, the triangle inequality gives
   $K=(|\log\|\rho\||+1)+(\|h(1)\|+1)+K'$ ([`P.M77887 168–182`](../Edition/P/ZeroEstimates/S/SplitPrimeDirichletAsymptotics.lean#L174-L188)).
4. **Prime powers are harmless.** [`prime_log_series_eq_neg_zeta_log_deriv_sub_analytic`](../Edition/P/ZeroEstimates/P/PrimeLogSeriesAndZetaDerivative.lean#L111-L123) (`w565709`, `P.M69285 106–118`) writes
   $\sum_p(\log p)p^{-w}=-\zeta'(w)/\zeta(w)-h(w)$ for $\operatorname{Re}w>1$, using Mathlib's `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`. Here $h$ is the $L$-series of `higherPrimePowerWeight`
   $=\Lambda-\log p\cdot\mathbf 1_{\text{prime}}$, which is $\log p$ at $p^{k+2}$ and $0$ elsewhere ([`P.M69285 42–61`](../Edition/P/ZeroEstimates/P/PrimeLogSeriesAndZetaDerivative.lean#L47-L66)).
   It is analytic on $\operatorname{Re}w>1/2$ because [`lseries_summable_higher_prime_powers`](../Edition/P/ZeroEstimates/P/PrimeLogSeriesAndZetaDerivative.lean#L68-L109) (`w919019`, `P.M69285 63–104`) bounds the term at
   $p^{k+2}$ and real $y>1/2$ by $\bigl(\log p/p^{2y}\bigr)\cdot(2^{-y})^k$, a product of the prime series at $2y>1$ and a geometric series.
5. **The pole of $-\zeta'/\zeta$.** [`neg_zeta_log_deriv_pole_at_one`](../Edition/P/ZeroEstimates/P/PrimeLogSeriesAndZetaDerivative.lean#L132-L169) (`w827226`, `P.M69285 127–164`) sets $Z(w)=(w-1)\zeta(w)$ with $Z(1)=1$. It is
   continuous at $1$ by `riemannZeta_residue_one` and differentiable on a punctured neighbourhood, hence analytic at $1$, and $Z(1)\ne0$. Differentiating $(w-1)\zeta(w)$ gives
   $-\zeta'/\zeta=1/(w-1)+R$ near $1$ with $R=-Z'/Z$ analytic at $1$.
6. **The bound $C/\varepsilon$.** [`prime_sum_eventually_le_const_div`](../Edition/P/ZeroEstimates/L/LogWeightedPrimeSeriesNearOne.lean#L58-L103) (`w748093`, `P.M97400 53–98`) puts $K=\|R(1)-h(1)\|+1$. For small $\varepsilon\in(0,1)$, steps 4 and 5
   give $\sum_p(\log p)p^{-(1+\varepsilon)}=1/\varepsilon+R(1+\varepsilon)-h(1+\varepsilon)$ in $\mathbb C$, and continuity of $R-h$ at $1$ bounds the last two terms by $K$
   ([`P.M97400 84–86`](../Edition/P/ZeroEstimates/L/LogWeightedPrimeSeriesNearOne.lean#L89-L91)). So the sum is at most $1/\varepsilon+K\le(1+K)/\varepsilon$, which is the second input with $C=1+K$
   ([`P.M97400 89–98`](../Edition/P/ZeroEstimates/L/LogWeightedPrimeSeriesNearOne.lean#L94-L103)).

**Where the exponential prime expansion comes from.** Step 1 above, and step 3 under "Why a prime estimate can rule out zeros", use [`dedekindZeta_eq_exp_prime_sum`](../Edition/P/ZeroEstimates/D/DedekindZetaExponentialPrimeExpansion.lean#L21-L32) (`w191062`, `P.M48857 15–26`) by statement. Its proof chooses the remainder as a sum over the nonzero prime ideals $\mathfrak p$ of $K$, $h(w)=\sum_{\mathfrak p}r_{\mathfrak p}(w)$ ([reading lines 25–26](../Edition/P/ZeroEstimates/D/DedekindZetaExponentialPrimeExpansion.lean#L25-L26)), where [`eulerFactorRemainder`](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L26-L28) (`w648103`, `P.M91662 20–22`) is

$$
r_{\mathfrak p}(w)=-\log\bigl(1-(N\mathfrak p)^{-w}\bigr)-[N\mathfrak p\text{ is prime}]\,(N\mathfrak p)^{-w}.
$$

On $\operatorname{Re}w>1$, this subtracts the linear term for each degree-one prime ideal from the sum of the Euler-factor logarithms. The remainder series itself converges on the larger half-plane $\operatorname{Re}w>1/2$.

1. **$h$ is differentiable on $\operatorname{Re}w>1/2$.** Let $\ell$ be the rational prime below $\mathfrak p$ and $z=(N\mathfrak p)^{-w}$. For $\operatorname{Re}w\ge\sigma>1/2$, [`norm_eulerRemainder_le`](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L84-L146) (`w703391`, `P.M91662 78–140`) gives $\|r_{\mathfrak p}(w)\|\le2\ell^{-2\sigma}$. Since $N\mathfrak p\ge2$, $\|z\|^2\le1/2$. If $N\mathfrak p$ is prime, then $\|z\|\le3/4$, and Mathlib's `Complex.norm_log_one_add_sub_self_le` bounds the remainder by $\|z\|^2(1-\|z\|)^{-1}/2\le2\|z\|^2\le2(N\mathfrak p)^{-2\sigma}\le2\ell^{-2\sigma}$ ([reading lines 105–121](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L105-L121)). Otherwise the inertia degree is at least $2$, so $\ell^2\le N\mathfrak p$ and $\|z\|\le1/2$, and `Complex.norm_log_one_add_half_le_self` gives $\|\log(1-z)\|\le\frac32\|z\|\le\frac32\ell^{-2\sigma}$ ([reading lines 122–146](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L122-L146)). The majorant is summable: at most $[K:\mathbb Q]$ prime ideals lie over each $\ell$ ([`primes_over_finite_card_le`](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L170-L198), `w803817`, `P.M91662 164–192`), so [`summable_absNorm_under_rpow`](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L200-L219) (`w478069`, `P.M91662 194–213`) compares $\sum_{\mathfrak p}\ell^{-s}$ with $[K:\mathbb Q]\sum_\ell\ell^{-s}$ for $s>1$. Each $r_{\mathfrak p}$ is differentiable on $\operatorname{Re}w>0$, where $\|z\|<1$ keeps $1-z$ in the slit plane ([`eulerRemainder_differentiableAt`](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L148-L168), `w782181`, `P.M91662 142–162`). At a point $w_0$, [`eulerRemainder_tsum_differentiableOn`](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L226-L240) (`w137933`, `P.M91662 220–234`) sets $\sigma=(1/2+\operatorname{Re}w_0)/2$ and applies Mathlib's `Complex.differentiableOn_tsum_of_summable_norm` on the open half-plane $\operatorname{Re}w>\sigma$ with the majorant $2\ell^{-2\sigma}$.
2. **The Euler product.** [`exp_tsum_log_eq_dedekindZeta`](../Edition/P/ZeroEstimates/D/DedekindZetaAsNaturalNumberDirichletSeries.lean#L195-L200) (`w346645`, `P.M35620 189–194`) says $\exp\sum_{\mathfrak p}-\log(1-(N\mathfrak p)^{-w})=\zeta_K(w)$ for $\operatorname{Re}w>1$. Mathlib's Euler product theorem is about functions on $\mathbb N$, so the module encodes ideals as natural numbers. [`idealPrime`](../Edition/P/ZeroEstimates/D/DedekindZetaAsNaturalNumberDirichletSeries.lean#L38-L39) (`w456063`, `P.M35620 32–33`) gives each ideal its own rational prime, the $n$th prime at an injective code of the countable set of ideals. [`idealNat`](../Edition/P/ZeroEstimates/D/DedekindZetaAsNaturalNumberDirichletSeries.lean#L47-L48) (`w071291`, `P.M35620 41–42`) multiplies these primes over the prime factorization of $I$. The multiplicative function [`normPowHom`](../Edition/P/ZeroEstimates/D/DedekindZetaAsNaturalNumberDirichletSeries.lean#L98-L108) (`w546589`, `P.M35620 92–102`) sends the code of $I\ne0$ to $(NI)^{-w}$ ([`normPowHom_idealNat`](../Edition/P/ZeroEstimates/D/DedekindZetaAsNaturalNumberDirichletSeries.lean#L119-L133), `w073600`, `P.M35620 113–127`) and vanishes off the codes. [`tsum_log_primes_eq`](../Edition/P/ZeroEstimates/D/DedekindZetaAsNaturalNumberDirichletSeries.lean#L174-L193) (`w836755`, `P.M35620 168–187`) moves the logarithm sum from prime ideals to rational primes. Then `EulerProduct.exp_tsum_primes_log_eq_tsum` applies with the summability [`summable_norm_normPowHom`](../Edition/P/ZeroEstimates/D/DedekindZetaAsNaturalNumberDirichletSeries.lean#L159-L165) (`w040883`, `P.M35620 153–159`). Finally [`tsum_normPowHom_eq`](../Edition/P/ZeroEstimates/D/DedekindZetaAsNaturalNumberDirichletSeries.lean#L167-L172) (`w269964`, `P.M35620 161–166`) and [`dedekindZeta_eq_tsum_ideals`](../Edition/P/ZeroEstimates/I/IdealCountsAndDedekindZetaSeries.lean#L92-L111) (`w171681`, `P.M58920 86–105`) return to $\sum_{I\ne0}(NI)^{-w}=\zeta_K(w)$.
3. **Grouping the degree-one terms.** [`tsum_prime_norm_term_eq_prime_sum`](../Edition/P/ZeroEstimates/P/PrimeNormIdealDirichletSeries.lean#L61-L90) (`w620007`, `P.M15751 56–85`) says $\sum_{\mathfrak p}[N\mathfrak p\text{ is prime}]\,(N\mathfrak p)^{-w}=\sum_pN_p\,p^{-w}$. It keeps only the prime ideals of prime norm and sums over the fibres of the norm map with `Equiv.sigmaFiberEquiv`. The fibre over $p$ is the set that `primesOfNormCount` counts ([`normPrimeFiberEquiv`](../Edition/P/ZeroEstimates/P/PrimeNormIdealDirichletSeries.lean#L45-L52), `w653724`, `P.M15751 40–47`). It is finite ([`finiteNormPrimeFiber`](../Edition/P/ZeroEstimates/P/PrimeNormIdealDirichletSeries.lean#L54-L59), `w692875`, `P.M15751 49–54`), and every term in it is $p^{-w}$, so it contributes $N_p\,p^{-w}$.

The eight proof lines put these together. The proof rewrites $\zeta_K(w)$ with fact 2 and the prime sum with fact 3. It merges the two series with `tsum_add`, using [`summable_prime_norm_term`](../Edition/P/ZeroEstimates/P/PrimeNormIdealDirichletSeries.lean#L31-L38) (`w272059`, `P.M15751 26–33`) and [`summable_eulerRemainder`](../Edition/P/ZeroEstimates/D/DedekindEulerRemainderAnalyticity.lean#L221-L224) (`w723059`, `P.M91662 215–218`), which needs only $\operatorname{Re}w>1/2$ ([reading lines 27–28](../Edition/P/ZeroEstimates/D/DedekindZetaExponentialPrimeExpansion.lean#L27-L28)). Then it checks termwise that $[N\mathfrak p\text{ is prime}]\,(N\mathfrak p)^{-w}+r_{\mathfrak p}(w)=-\log(1-(N\mathfrak p)^{-w})$ by `simp` and `ring` ([reading lines 29–32](../Edition/P/ZeroEstimates/D/DedekindZetaExponentialPrimeExpansion.lean#L29-L32)). Differentiability of $h$ is fact 1 ([reading line 26](../Edition/P/ZeroEstimates/D/DedekindZetaExponentialPrimeExpansion.lean#L26-L26)).

### How the cutoff disappears

`w528948` (`P.M13249 24–32`) first gives `w536640` (`P.M29208 34–39`), a bound for all primes through some $Z_0\ge X^2$ with $X=qx$.
The second endpoint may be $x'\in[X(1-\varepsilon),X]$ where $\varepsilon=x^{-\delta}$.
`w979540` in `P.M98999 12–129` splits an arbitrary $S$ at $Z_0$.

* For $p\le Z_0$ insert $x'$ between $x$ and $X$. The terms for the first interval are nonnegative, so one can enlarge the sum to all primes up to the cutoff.
* The second interval costs at most $12\log(4)(X-x')/x'\le24\log(4)\varepsilon$ once $\varepsilon\le1/2$.
* The tail costs at most $12\log(4)X/Z_0\le12\log(4)\varepsilon$. This accounts for the replacement $C\mapsto C+36\log(4)$.

### Where the split-prime count comes from

Step 2 of "Where the two inputs come from" uses [`primesOfNormCount_galois`](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L73-L121) (`w001740`, `P.M48539 67–115`). For a Galois extension $L/\mathbb Q$ of degree $n$ and a prime $p\nmid\operatorname{disc}L$, it says $N_p=n$ if $p$ lies in [`splitPrimes`](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndKernelPrimeSums.lean#L63-L64) (`w844987`, `P.M29208 57–58`) and $N_p=0$ otherwise. The set `splitPrimes` consists of the primes $p$ at which the [`frobeniusShare`](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndKernelPrimeSums.lean#L56-L61) (`w761053`, `P.M29208 50–55`) of the identity is $1$. That share is the fraction of the primes $\mathfrak P$ above $p$ at which the identity is an arithmetic Frobenius. So the proof connects this fraction with the norm count. Below, reading lines refer to [FrobeniusSharesAndSplittingCounts](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean) unless another file is linked.

1. **One condition, read two ways.** For $\mathfrak P$ above $p$, the identity is an arithmetic Frobenius at $\mathfrak P$ exactly when $N\mathfrak P=p$ ([`one_is_arith_frob_iff_abs_norm_eq`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L177-L182), `w866996`, `P.M02247 172–177`). Both sides reduce to $x-x^p\in\mathfrak P$ for every $x$: the Frobenius condition through $|\mathbb Z/(\mathfrak P\cap\mathbb Z)|=p$ ([`card_quotient_under_eq`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L42-L45), `w329775`, `P.M02247 37–40`), and the norm through [`abs_norm_eq_iff_sub_pow_mem`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L133-L174) (`w075911`, `P.M02247 128–169`). A prime ideal of norm $p$ lies above $p$, because $p=N\mathfrak P\in\mathfrak P$ ([`mem_primes_over_of_abs_norm_eq`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L185-L192), `w047989`, `P.M02247 180–187`). So `hr` ([reading lines 81–86](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L81-L86)) identifies $N_p$ with the numerator of the share: the number of primes above $p$ at which the identity is a Frobenius. `hCountEqCard` ([reading lines 76–80](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L76-L80)) writes the share as this numerator over the number $g$ of primes above $p$. The denominator $g$ is nonzero by `card_primes_over_ne_zero` (`w138071`, `P.M02247 99–106`).
2. **If the identity is a Frobenius at one prime above $p$, it is one at all of them** ([reading lines 88–97](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L88-L97)). The Galois group acts transitively on the primes above $p$ (Mathlib's `Ideal.exists_smul_eq_of_isGaloisGroup`). Conjugating by $\tau$ with $\tau\mathfrak P_0=\mathfrak P$ turns a Frobenius at $\mathfrak P_0$ into one at $\mathfrak P$, and $\tau\cdot1\cdot\tau^{-1}=1$ (`IsArithFrobAt.conj`). The numerator is then $g$ ([reading lines 98–101](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L98-L101)). The share is $g/g=1$, so $p$ is split ([reading lines 102–103](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L102-L103)). Also $N\mathfrak P_0=p^f$ with $f$ the inertia degree ([`abs_norm_eq_pow_inertia_deg`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L126-L130), `v147938`, `P.M02247 121–125`), and $N\mathfrak P_0=p$ by step 1, so $f=1$ ([reading lines 104–106](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L104-L106)). For unramified $p$, [`card_primes_over_mul_inertia_deg`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L113-L123) (`w959775`, `P.M02247 108–118`) gives $gf=n$, so $N_p=g=n$ ([reading lines 107–110](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L107-L110)).
3. **Otherwise the numerator counts the empty set** ([reading lines 111–115](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L111-L115)). Then $N_p=0$, the share is $0\ne1$, and $p$ is not split ([reading lines 116–121](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L116-L121)).

The hypothesis $p\nmid\operatorname{disc}L$ enters twice. It selects the ratio of counts in the definition of the share and gives $gf=n$ in step 2.

### Passage 1. How large must the arithmetic witness be?

There are **two sets of five inputs**. The record in `P.M66326:14-19` gives a choice of arithmetic data for $L$ with an arbitrarily large threshold. The five hypotheses in `P.M56340:18-19` give a bound **for every** admissible choice of data and parameters. The order of application in `P.M62381:21-28` is essential. First extract the four exponents in the bound, then build parameters for those particular exponents.

#### The first five inputs

Write $d=[L:\mathbb Q]=|\Gamma|$, also the cardinality of the index set of the integral basis (`P.M73159:18-29`, `P.M62381:14-19`). The fields of `w568843` have the following roles.

1. Choose **one** rational arithmetic structure $A$ with local maps preserving joins on the specified family, and with the dimension (the real value of the relative size against $\bot$) of the image of a reduction under a matrix unchanged on raising its entries to the $p$th power. The latter quantifies over every prime and finite row and column types (`P.M32461:26-45`, `P.M04735:28-29`, `P.M22030:52-55`, `P.M96269:19`).
2. Every rational arithmetic structure $A$ admits a degree structure, even without the two additional conditions in field 1. Its real degree is nonpositive on the specified subspaces, additive on direct sums and invariant under reindexing and the action, with further bounds for steps, integer matrices and cuts (`P.M33392:45-58`).
3. For **every** $A$ and degree on it, the nine estimates assembled in `P.M69642:147-157` hold with constant $2000$. This constant belongs to the degree estimates.
4. The interval is $(1,p)$ and the admissibility predicate is equivalent to $7\le p$, $0<\eta<1/4$, $1\le l(1-\eta/4)$ and $l(1+\eta/2)\le p$ (`P.M04735:19-22`, `P.M68397:21-23`, `P.M68397:37-42`).
5. Base change for every Galois number field, $A$ and integral basis supplies the compatible rational basis, extension and restriction data, density, the norm valuation identity and reduction compatibilities away from the discriminant (`P.M03944:34-51`).

One of the nine is the discretization estimate, the [`scaledPartitionFamily` field](../Edition/P/Auxiliary/C/ConeDegreeAndLocalHeightEstimatesPart2.lean#L153-L155) ([`DiscretizationBound`](../Edition/P/Auxiliary/C/ConeDegreeAndLocalHeightEstimatesPart2.lean#L82-L83)). For an adapted partition path $x$, grid width $\delta>0$, shift $\theta$ and truncation $a\ge0$, it says the truncated discretization is finite basic and its degree $D$ is at most $C(\mathrm{norm2}(A.F\,x)+\delta)$.

Its construction is [`discretization_bound_of_step_estimate`](../Edition/P/ZeroEstimates/G/GaussianDiscretizationDegreeBound.lean#L97-L112) (`P.M93616`), assembled at $C=2000$ in [`degree_estimates_with_constant_2000`](../Edition/P/ZeroEstimates/U/UniformAuxiliaryDegreeEstimates.lean#L22-L24).

The truncated discretization is finite basic because its steps are $\top$, $\bot$, or steps of $A.F\,x$ at grid points in a bounded interval ([lines 58-81](../Edition/P/ZeroEstimates/G/GaussianDiscretizationDegreeBound.lean#L58-L81)).

At each height $b$, the negative degree of the step is at most $(3+4\sqrt{m_4})(1+(b/(\lVert x\rVert+\delta))^2)^{-1}$, where $m_4$ is the Gaussian fourth moment.

The top and bottom steps have degree zero. The middle steps use the degree step bound and a Gaussian tail entropy profile bound, and grid rounding moves the height by at most $\delta$ ([lines 83-95](../Edition/P/ZeroEstimates/G/GaussianDiscretizationDegreeBound.lean#L83-L95)).

Integrating that profile over $b$ gives $D\le(3+4\sqrt{m_4})\pi(\lVert x\rVert+\delta)$, since $\int_{-\infty}^{\infty}(1+(b/s)^2)^{-1}\,db=\pi s$ for $s>0$.

The fourth moment is $3$ ([lines 21-25](../Edition/P/ZeroEstimates/G/GaussianDiscretizationDegreeBound.lean#L21-L25)), so $\sqrt{m_4}\le2$ and $\pi\le4$ bound the constant by $44$, well under $2000$ ([lines 27-35](../Edition/P/ZeroEstimates/G/GaussianDiscretizationDegreeBound.lean#L27-L35)).

The degree step bound and the norm identification are cited by statement here.

**Where the profile bound and the profile integral come from.** Both are in [GaussianTailEntropyBounds](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean) (`P.M36161`). Let $z$ be standard Gaussian, $m_4=\mathbb E[z^4]$ and $h$ the binary entropy function. Write $H(b)=h(\mathbb P(b\le\sigma z))$. The probability inside $h$ is `scaledGaussianTail` $\sigma\,b$.
The bound [`binEntropy_le_two_mul_sqrt`](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L24-L35) (`w222609`, `P.M36161 18–29`) gives $h(q)\le2\sqrt q$ for $0\le q\le1$. It applies $-x\log x\le1-x$ at $x=\sqrt q$ and $x=1-q$ ([lines 17–22](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L17-L22)). Multiplying the first inequality by $2\sqrt q$ gives $-q\log q\le 2\sqrt q-2q$. The second gives $-(1-q)\log(1-q)\le q$, so their sum is at most $2\sqrt q-q$.
For a set $s$ on which $|b|\le|\sigma z|$, [`fourth_pow_mul_measure_le`](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L39-L54) (`w945435`, `P.M36161 33–48`) gives $b^4\,\mathbb P(s)\le\sigma^4 m_4$. This is Markov's inequality for $z^4$, since $s$ lies in $\{b^4\le\sigma^4z^4\}$.
Taking square roots gives $|b|^2\sqrt{\mathbb P(s)}\le\sigma^2\sqrt{m_4}$, and $h(\mathbb P(s))\le2\sqrt{\mathbb P(s)}$ then gives $h(\mathbb P(s))\,b^2\le2\sqrt{m_4}\,\sigma^2$ (`binEntropy_mul_sq_le_of_abs_le`, [lines 56–64](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L56-L64)).
[`binEntropy_gaussianTail_mul_sq_le`](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L66-L77) (`w804411`, `P.M36161 60–71`) removes the absolute values. For $b\ge0$ the tail itself meets the condition. For $b<0$ the proof uses $h(1-q)=h(q)$ and applies the lemma to the complement, where $\sigma z<b<0$ gives $|b|\le|\sigma z|$.
[`binEntropy_gaussianTail_le_profile`](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L79-L93) (`w696420`, `P.M36161 73–87`) assumes $\sigma\ge 0$, $\delta>0$ and moves from $b$ to a nearby height $a$ with $|b-a|\le\delta$. It uses $0\le H\le1$, $a^2\le2b^2+2\delta^2$ and $\sigma^2\le(\sigma+\delta)^2$ to get $H a^2\le(2+4\sqrt{m_4})(\sigma+\delta)^2$. Then $H\,(a/(\sigma+\delta))^2\le2+4\sqrt{m_4}$, and adding $H\le1$ gives $H\,(1+(a/(\sigma+\delta))^2)\le3+4\sqrt{m_4}$ [lines 84–93](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L84-L93). In `neg_deg_discretized_step_le`, $a$ is the grid height $\theta+\delta\lceil(b-\theta)/\delta\rceil$, which is within $\delta$ of $b$ by [`abs_shifted_ceil_sub_le`](../Edition/P/ZeroEstimates/G/GaussianDiscretizationDegreeBound.lean#L49-L55) (`w122758`, `P.M93616 44–50`), and $\sigma=\lVert x\rVert$.
[`integral_inv_one_add_div_sq`](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L98-L101) (`w080894`, `P.M36161 92–95`) computes $\int_{\mathbb R}(1+(a/s)^2)^{-1}\,da=s\pi$ for $s>0$. The substitution $a=sx$ multiplies the integral by $|s|$ (`Measure.integral_comp_div`), and $\int_{\mathbb R}(1+x^2)^{-1}\,dx=\pi$. The integrability used in [`discretization_bound_of_step_estimate`](../Edition/P/ZeroEstimates/G/GaussianDiscretizationDegreeBound.lean#L97-L112) (`w601343`, `P.M93616 92–107`) is [`integrable_inv_one_add_div_sq`](../Edition/P/Auxiliary/G/GaussianTailEntropyBounds.lean#L95-L96) (`w042757`, `P.M36161 89–90`), from `integrable_inv_one_add_sq`.

Another of the nine is the evaluation degree estimate, the [`evaluationDegree` field](../Edition/P/Auxiliary/C/ConeDegreeAndLocalHeightEstimatesPart2.lean#L158) ([`EvaluationDegreeBound`](../Edition/P/Auxiliary/C/ConeDegreeAndLocalHeightEstimatesPart2.lean#L96-L97)).

For integral support data $E$ with [matrix height bound $H$](../Edition/P/Auxiliary/C/ConeDegreeAndLocalHeightEstimatesPart2.lean#L46-L52) and a coprime pair $p$ adapted to $E$, it bounds the degree of the evaluation at $p$ by the sum of the section degrees, plus $\mathrm{degree2}^2\,\mathrm{ht}\,p$, plus $C\,\mathrm{degree2}^2\log(2H\,\mathrm{degree2})$.

Its construction is [`evaluationDegreeBound_of_le`](../Edition/P/ZeroEstimates/P/ProductSectionEvaluationBounds.lean#L51-L74) (`P.M64505`), assembled at $C=2000$ in [`degree_estimates_with_constant_2000`](../Edition/P/ZeroEstimates/U/UniformAuxiliaryDegreeEstimates.lean#L22-L27). It needs only $C\ge920$.

The proof takes the first component of the disjoint prime evaluation bound at constant $200$, with trivial local point data and empty prime families. The adjusted degrees then reduce to plain degrees.

It also takes the [product section lower bound](../Edition/P/ZeroEstimates/P/ProductSectionEvaluationBounds.lean#L38-L49). The adjusted degree of the product of sections at twice $\mathrm{degree2}$ is at least the sum of the negative adjusted section degrees minus $360\,\mathrm{degree2}^2(2\log(2H\,\mathrm{degree2}))$.

That bound comes from a section degree lower bound cited by statement. A [logarithm comparison](../Edition/P/ZeroEstimates/P/ProductSectionEvaluationBounds.lean#L26-L32) absorbs the doubled radius. The case $\mathrm{degree2}=0$ is separate.

The height $\mathrm{ht}\,p$ is nonnegative, so the term $\mathrm{ht}\,p$ times the squared norm can be dropped in the direction needed. Also $\log(2\,\mathrm{degree2})\le\log(2H\,\mathrm{degree2})$ once $\mathrm{degree2}$ and $H$ are at least $1$.

The two error allowances then sum to $720+200=920$ times $\mathrm{degree2}^2\log(2H\,\mathrm{degree2})$, and $C\ge920$ closes the goal. The disjoint prime bound and the section degree lower bound are cited by statement only.

`P.M66326:24-30` uses fields 1, 2, 3 and 5 to obtain the extension $H$ (`P.M05540:15-38`). For any real $c_0$, `P.M94723:23-64` takes twelve bounds $b_i$ and an integer $m_0$ and sets

$$
\lambda=100+d+m_0+|c_0|+\sum_{i=1}^{12}|b_i|.
$$

Thus $\lambda\ge c_0$, $1\le m_0\le\lambda$, and all twelve conditions in `P.M90161:128-145` hold together. Field 4 goes into the witness unchanged. For every prime choose an element of $\overline{\mathbb F}_p$ outside $\{0,1\}$, then a core and digits, and for $p\ge7$ a system (`P.M32461:18`, `P.M07851:25-26`, `P.M19709:297`, `P.M21443:32`). The initial set of primes with chosen compatible reductions modulo $p^j$ is **empty**, so all five obligations indexed by its members are vacuous (`P.M33057:14-28`, `P.M66326:31-53`). This proves exactly $\forall c_0\in\mathbb R,\ \exists w,\ c_0\le\lambda(w)$.

One of the twelve is the ideal cover bound, the `cover` field. For every Galois automorphism $\tau$ and nonzero ideal $\mathfrak a$, each $x\in\mathcal O_L$ has a representative $y$ with $x-y\in\mathfrak a$ whose coordinates in the $\tau$-twisted integral basis have absolute value at most $\lambda(\mathrm{absNorm}\,\mathfrak a)^{1/d}$ ([`idealCoverBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L38-L40), `P.M90161:32-34`).

Its threshold is [`exists_idealCoverBound`](../Edition/P/ZeroEstimates/G/GaloisConjugateBounds.lean#L26-L34) (`P.M72526:20-28`). For each $\tau$, [`exists_small_coord_rep_mod_ideal`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L253-L256) applied to the twisted basis gives a constant $C_\tau>0$ with the same conclusion and exponent $1/[L:\mathbb Q]$.

The threshold is $\sum_\tau C_\tau$. Every $\lambda$ at or above it is at least each $C_\tau$, since all terms are positive. The equality $d=[L:\mathbb Q]$ ([`card_index_eq_finrank3`](../Edition/P/ZeroEstimates/G/GaloisConjugateBounds.lean#L23-L24)) converts the exponent.

The small representative lemma is [`exists_small_coord_rep_mod_ideal`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L253-L297) (`P.M12782`). It first takes a representative $y$ with small house from [`exists_small_house_rep_mod_ideal`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L206-L209).

That representative already satisfies $x-y\in\mathfrak a$. Only its coordinates in the chosen basis $\omega$ still need a bound.

Write $y$ in the standard integral basis. The $j$-th $\omega$-coordinate is the sum over $i$ of the $i$-th standard coordinate times the $j$-th $\omega$-coordinate of the $i$-th standard basis element ([lines 266-272](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L266-L272)).

A cited coordinate bound controls each standard coordinate by a fixed operator norm times the house of $y$ ([`abs_basis_repr_le_norm_mul_house`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L114-L123)).

Let $E$ be the sum over all $i$ and $j$ of that operator norm times the absolute basis-change entry ([lines 259-261](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L259-L261)).

The triangle inequality bounds every $\omega$-coordinate by $E$ times the house of $y$ ([lines 273–294](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L273-L294)).

The constant is $(E+1)C$, where $C$ is the small house constant ([lines 263-265](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L263-L265), [lines 295-297](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L295-L297)).

The assembly takes this threshold as one of the twelve bounds ([line 38 of `BoxEstimatesAssembly`](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L38)) and fills `cover` from it ([line 67](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L67)).

The small house representative behind that lemma is [`exists_small_house_rep_mod_ideal`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L206-L251). It starts from generators $b_i$ of $\mathfrak a$ as an integer module. Each generator has house at most $C(\mathrm{absNorm}\,\mathfrak a)^{1/d}$, where $d$ is the degree.

Write $N$ for the norm of $\mathfrak a$. Since $Nx$ lies in the span of the generators, $Nx=\sum_i m_i b_i$ for integers $m_i$ ([lines 213-218](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L213-L218)).

The representative is $y=x-\sum_i (m_i/N)b_i$, with integer division in each coefficient. Then $x-y$ lies in $\mathfrak a$, since every $b_i$ does ([lines 219-221](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L219-L221)).

Multiplying by $N$ replaces each coefficient by its remainder: $Ny=\sum_i (m_i\bmod N)b_i$ ([lines 223-234](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L223-L234)).

Each remainder lies between $0$ and $N$. The house of a sum is at most the sum of the houses, and the house of a product is at most the product of the houses. So the house of $Ny$ is at most $d$ times $N$ times the generator bound ([lines 235-247](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L235-L247)).

Cancelling $N$ gives the bound for $y$. The constant is $dC$ ([lines 210-212](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L210-L212), [lines 248-251](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L248-L251)).

The generators come from [`exists_small_house_ideal_generators`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L124-L204). A cited Minkowski input gives a nonzero $\alpha\in\mathfrak a$ whose value at every infinite place is below $r=c(\mathrm{absNorm}\,\mathfrak a)^{1/d}$. In particular the house of $\alpha$ is at most $r$ ([lines 129-144](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L129-L144)).

Write the principal ideal $(\alpha)$ as $\mathfrak a\mathfrak c$. A cited norm product bound then gives $\mathrm{absNorm}\,\mathfrak c\le c^d$ ([lines 145-152](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L145-L152)).

Write $k$ for the norm of $\mathfrak c$. The auxiliary ideal $\mathfrak b$ consists of the $y$ with $\alpha y\in (k)\mathfrak a$. Its norm is at most $\lceil c^d\rceil^d$, since $k$ itself lies in $\mathfrak b$ ([lines 160-177](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L160-L177)).

A cited bounded norm input gives generators $b_i$ of $\mathfrak b$ with house at most $K$, where $K$ depends only on the norm bound above ([lines 131-133](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L131-L133), [line 178](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L178)).

Each $\alpha b_i$ equals $k a_i$ for some $a_i\in\mathfrak a$. The $a_i$ span $\mathfrak a$. Any $x\in\mathfrak a$ gives a member of $\mathfrak b$ after multiplying by $k$ and dividing by $\alpha$, and cancelling $k$ writes $x$ in terms of the $a_i$ ([lines 161-196](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L161-L196)).

For the house bound, $\mathrm{house}(a_i)\le k\,\mathrm{house}(a_i)=\mathrm{house}(\alpha b_i)\le r\max(K,1)$. The constant is $c\max(K,1)$ ([lines 197-204](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L197-L204)).

The Minkowski input is [`exists_small_nonzero_mem_ideal`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L18-L63). Its constant comes from the volume of a fundamental domain for the lattice basis of the ring of integers.

Write $V$ for that volume times $2$ raised to the real dimension of the mixed embedding space. The volume is finite, so Lean takes its real value `V.toReal` and sets $\lambda=V+1$. The constant is $\lambda^{1/d}$ ([lines 25-31](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L25-L31)).

For a nonzero ideal $\mathfrak a$ of norm $N$, a library Minkowski result is applied to $\mathfrak a$ as a fractional ideal. The radius at every infinite place is $t=(\lambda N)^{1/d}$ ([lines 34-44](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L34-L44)).

The volume condition is checked by rewriting with the volume formula for the convex body. The rewrites also use the Minkowski bound and the volume of the fundamental domain of the fractional ideal.

After the rewrites, the remaining inequality follows from two facts. The convex body factor is at least $1$, and $t^d=\lambda N$ ([lines 39-60](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L39-L60)).

So the result gives a nonzero $\alpha\in\mathfrak a$ below $t$ at every infinite place. Writing $t$ as $\lambda^{1/d}N^{1/d}$ gives the stated bound ([lines 35-38](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L35-L38), [lines 61-63](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L61-L63)).

The norm product bound is [`absNorm_mul_le_pow_of_places_le`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L101-L112). Suppose $(\alpha)=\mathfrak a\mathfrak c$ and every infinite place value of $\alpha$ is at most $r$.

The product of the two norms equals the product over infinite places of $w(\alpha)$ raised to its multiplicity. This step uses the product formula for the norm. It also uses multiplicativity of the norm and the norm of a principal ideal ([lines 105-109](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L105-L109)).

The multiplicities sum to $d$. Bounding each factor by $r$ raised to its multiplicity gives $r^d$ ([lines 110-112](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L110-L112)).

The bounded norm generator input is [`exists_ideal_generators_house_le`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L81-L99). For one nonzero ideal, a spanning tuple comes from a basis of the ideal as an integer module.

The tuple entries lie in the ideal. Every member of the ideal expands in the basis, so the entries span the ideal ([`exists_ideal_int_spanning_tuple`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L65-L79)).

The sum of the houses of the entries bounds each house, since houses are nonnegative ([lines 85-94](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L85-L94)).

Only finitely many ideals have norm at most a given bound. An upper bound for the finitely many house sums gives one constant $K$ for all of them ([lines 95-99](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L95-L99)).

The library results behind these passages are cited by statement only. They are the Minkowski convex body result, the norm product formula, the ideal basis construction and the finiteness of ideals of bounded norm.

Another of the twelve is the `box` field, [`BoxDefectLowerBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L59-L63) (`P.M90161`).
For finite basic $y,z$ that are grid bounded at scales $0<\delta\le R$, and a finite set $s$ of places whose underlying primes differ from every prime in the support of $\nu$, it requires

$$\mathrm{adjustedD}\ \nu\ (y\boxplus_2 z)+\sum_{p\in s}\mathrm{logPrimeWeight}\ p\cdot\mathrm{reductionDefectTerm}\ p\ y\ z\ R\le \mathrm{adjustedD}\ \nu\ y+\mathrm{adjustedD}\ \nu\ z+\lambda R\log(2R/\delta).$$

Its threshold is explicit.
[`box_estimate_of_components`](../Edition/P/ZeroEstimates/C/CenteredGramScoreIdentities.lean#L117-L153) (`P.M61185`), reached through a one-line delegation in `P.M24021` ([`BoxDefectBoundExists`](../Edition/P/ZeroEstimates/B/BoxDefectBoundExists.lean#L24-L25)), uses $96$ as a witness for the threshold.
The assembly [obtains a threshold $c_2$](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L30) as one of its twelve bounds and fills `box` from it ([line 59](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L59)).

At each place $p$ the proof forms the scaled centered sum $(4R)^{-1}\bullet\mathrm{center2}$ of the two reductions ([`scaledCenteredSum`](../Edition/P/ZeroEstimates/C/CenteredGramScoreIdentities.lean#L104-L105)).
Its mean is zero, and the grid bounds on $y$ and $z$ give step bounds for it at every place.
For the rational indicator $\chi$ of these scaled sums, the [estimate on generated submodules](../Edition/P/ZeroEstimates/C/CenteredGramScoreIdentities.lean#L129-L134) is $\chi(S)+\chi(T)-4\le\chi(S\vee T)+\chi(S\wedge T)$.
The [convolution estimate](../Edition/P/ZeroEstimates/G/GridBoundedConvolutionIntegralBound.lean#L73-L80) bounds the step integral for $y\boxplus_2 z$ **below** by the sum of the two separate integrals minus $24\cdot 4R\log(2R/\delta)$. This is where the constant $96$ comes from.
Three rewrites express those integrals through the adjusted degrees and Gram pairings.
The defect identity ([`reduce_add_defect_identity`](../Edition/P/ZeroEstimates/C/CenteredGramScoreIdentities.lean#L107-L113)) splits each defect term into the same three pairings, so the pairing sums cancel between the two sides.
Since $R\log(2R/\delta)\ge0$, the error at $96$ is at most the error at any $\lambda\ge96$, and arithmetic closes the goal.

The three inputs are proved as follows.

The rational indicator is [`ratIndicator`](../Edition/P/ZeroEstimates/W/WeightedLocalScoreFunctional.lean#L20-L22).
For a submodule $S$ it is the normalized degree score of $S$, plus $\sum_{p\in\mathrm{supp}\,\nu}w_p\,\mathrm{height}_p(S)$, plus $\sum_{p\in s}w_p\langle\mathbf 1_{\mathrm{red}_pS},u_p\rangle$.
Here $w_p$ is the log prime weight, $\mathrm{height}_p$ is the height at the local point of $\nu$, and $u_p$ is the test function at $p$.

For generated submodules $S,S'$, the [indicator estimate](../Edition/P/ZeroEstimates/S/ScoreSubmodularityDefect.lean#L80-L116) bounds the sum at $S$ and $S'$ by the sum at their join and meet plus $4$.
The weights are nonnegative, and the places of $\nu$ are disjoint from $s$ ([lines 86-92](../Edition/P/ZeroEstimates/S/ScoreSubmodularityDefect.lean#L86-L92)).
Over both sets of places, the degree score satisfies $\mathrm{score}(S)+\mathrm{score}(S')+\sum_pw_p\,\mathrm{def}_p-4\le\mathrm{score}(S\vee S')+\mathrm{score}(S\wedge S')$, where $\mathrm{def}_p$ is the local join defect ([lines 93-95](../Edition/P/ZeroEstimates/S/ScoreSubmodularityDefect.lean#L93-L95)).
At each place of $\nu$ the height $f$ satisfies $f(S)+f(S')-\mathrm{def}_p\le f(S\vee S')+f(S\wedge S')$ ([lines 28-37](../Edition/P/ZeroEstimates/S/ScoreSubmodularityDefect.lean#L28-L37), [lines 96-104](../Edition/P/ZeroEstimates/S/ScoreSubmodularityDefect.lean#L96-L104)).
At each place of $s$ the pairing with $u_p$ satisfies the same inequality ([lines 105-113](../Edition/P/ZeroEstimates/S/ScoreSubmodularityDefect.lean#L105-L113)).
That step uses the window of length one containing all steps of $u_p$, the dimension identity for $S\vee S'$ and $S\wedge S'$, and a bound of the reduction defect by $\mathrm{def}_p$ ([lines 39-76](../Edition/P/ZeroEstimates/S/ScoreSubmodularityDefect.lean#L39-L76)).
Adding the three estimates cancels the defect terms and leaves the constant $4$ ([lines 114-116](../Edition/P/ZeroEstimates/S/ScoreSubmodularityDefect.lean#L114-L116)).

The integral identity is [`integral_step_eq_neg_add_sum_gram`](../Edition/P/ZeroEstimates/S/ScoreIntegralFormula.lean#L27-L57).
Integrating the indicator along the steps of a finite basic $y$ gives $-\mathrm{adjustedD}\ \nu\ y+\sum_{p\in s}w_p\langle\mathrm{res}_p\,y,u_p\rangle$.
The degree score is integrable for a finite basic filtration. The heights are integrable because the steps have finite range and the heights vanish at $\bot$ and $\top$ ([lines 31-36](../Edition/P/ZeroEstimates/S/ScoreIntegralFormula.lean#L31-L36), [lines 46-51](../Edition/P/ZeroEstimates/S/ScoreIntegralFormula.lean#L46-L51)).
Since $u_p$ has mean zero, each pairing is integrable and integrates to the pairing of the reduced filtration with $u_p$ ([lines 37-42](../Edition/P/ZeroEstimates/S/ScoreIntegralFormula.lean#L37-L42)).
The heights integrate to the Busemann terms of $y$ at the places of $\nu$ ([lines 43-45](../Edition/P/ZeroEstimates/S/ScoreIntegralFormula.lean#L43-L45)).
The degree score integrates to the integrated score, and the adjusted degree collects it with the Busemann terms ([lines 52-57](../Edition/P/ZeroEstimates/S/ScoreIntegralFormula.lean#L52-L57)).

The convolution estimate is [`integral_conv_ge_add_sub_log_error`](../Edition/P/ZeroEstimates/G/GridBoundedConvolutionIntegralBound.lean#L73-L100).
Fix $e\ge0$. The estimate holds for any lattice function $\chi$ vanishing at $\bot$ and $\top$, and any family closed under joins and meets on which $\chi(a)+\chi(b)-e\le\chi(a\vee b)+\chi(a\wedge b)$.
Let $y,z$ be grid bounded at scales $0<\delta\le R$ with all their steps in that family. The step integral of $y$ is $\delta$ times the sum of $\chi$ at the grid points $i\delta$ with $|i|\le R/\delta$.
The step is constant on each grid interval and is $\top$ or $\bot$ outside that range ([lines 18-38](../Edition/P/ZeroEstimates/G/GridBoundedConvolutionIntegralBound.lean#L18-L38)).
The step integral of $y\boxplus_2z$ is $\delta$ times the same kind of sum over a discrete convolution of the two sampled step sequences, out to $2R/\delta$ ([lines 40-71](../Edition/P/ZeroEstimates/G/GridBoundedConvolutionIntegralBound.lean#L40-L71)).
A dyadic cover gives $q$ with $2^q(q+1)\le24(R/\delta)\log(2R/\delta)$ ([lines 81-82](../Edition/P/ZeroEstimates/G/GridBoundedConvolutionIntegralBound.lean#L81-L82)).
A cited bound on sums over the discrete convolution loses at most $e\,2^q(q+1)$ against the two separate sums ([lines 85-89](../Edition/P/ZeroEstimates/G/GridBoundedConvolutionIntegralBound.lean#L85-L89)).
Multiplying by $\delta$ gives the error $24eR\log(2R/\delta)$ ([lines 90-100](../Edition/P/ZeroEstimates/G/GridBoundedConvolutionIntegralBound.lean#L90-L100)).
The box estimate uses $e=4$, which gives $96$.

The degree, height and pairing estimates at single places, the discrete convolution bound, the dyadic cover and the Busemann integral formula are cited by statement only.

Another of the twelve is the house comparison, the `house` field ([`houseCoordComparable`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L41-L43), `P.M90161:35-37`). For every Galois automorphism $\tau$ and every $a\in\mathcal O_L$, each coordinate of $a$ in the $\tau$-twisted integral basis has absolute value at most $\lambda$ times the house of $a$, the maximum of $|\sigma(a)|$ over complex embeddings $\sigma$ of $L$.

The house of $a$ is at most $\lambda$ times the sum of those absolute coordinates.

Its threshold is [`exists_houseCoordComparable`](../Edition/P/ZeroEstimates/G/GaloisConjugateBounds.lean#L36-L61) (`P.M72526:30-55`). For each $\tau$, [`exists_basis_coord_le_mul_house`](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L22-L23) gives a constant $c_\tau\ge0$ bounding the absolute value of every coordinate by $c_\tau$ times the house. Set $K_\tau$ to $c_\tau$ plus the sum of the houses of the twisted basis elements.

The threshold is $\sum_\tau K_\tau$. Every $\lambda$ at or above it is at least each $K_\tau$, since all terms are nonnegative. So $\lambda$ is at least each $c_\tau$, which gives the coordinate bound. It is also at least the house of each twisted basis element.

For the reverse bound, [`house_basis_equivFun_symm_le`](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L81-L82) applied to the coordinate vector of $a$ bounds the house of $a$ by $\sum_j |a_j|\,\mathrm{house}(b_j)$, where $a=\sum_j a_j b_j$ in the twisted basis. Replacing each basis house by $\lambda$ gives the stated bound.

The first basis lemma is [`exists_basis_coord_le_mul_house`](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L22-L60) (`P.M43925`). A library bound controls the coordinates of an algebraic integer in the integral basis reindexed by the complex embeddings by a constant $c_0$ times its house ([lines 27-30](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L27-L30)).

Undoing the reindexing gives the same control in $b=$ `RingOfIntegers.basis L`, with $\max(c_0,0)$ in place of $c_0$ ([lines 31-40](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L31-L40)).

For a general basis $\omega$, each $\omega$-coordinate is a sum of $b$-coordinates times basis-change entries ([lines 41-45](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L41-L45)).

The triangle inequality and the $b$-coordinate bound control that sum by $\max(c_0,0)$ times the house times the sum of the absolute entries in one column ([lines 48-54](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L48-L54)).

Enlarging the column sum to the sum over all entries gives one constant for every coordinate ([lines 46](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L46), [lines 55-60](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L55-L60)).

The second basis lemma is [`house_basis_equivFun_symm_le`](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L81-L88). The element with coordinate vector $y$ is the sum of the integer multiples $y_j$ of the basis elements ([line 83](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L83)).

The house of a sum is at most the sum of the houses. The house of $y_j$ times a basis element is at most $|y_j|$ times the house of that element ([lines 85-88](../Edition/P/ZeroEstimates/I/IntegralBasisHouseBounds.lean#L85-L88)).

The assembly takes this threshold as one of the twelve bounds ([line 39](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L39)) and fills `house` from it ([line 68](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L68)). The library house facts behind the two basis bounds are cited by statement only.

The coordinate norm bound behind the small coordinate representative is [`abs_basis_repr_le_norm_mul_house`](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L114-L122). It bounds the absolute value of the $i$-th standard integral basis coordinate of $y$ by an operator norm fixed for $i$ times the house of $y$.

The operator is the $i$-th coordinate functional of the lattice basis of the canonical embedding. Its operator norm bound at the embedding of $y$ says the absolute value of the coordinate is at most the norm times the size of the embedding ([lines 118-119](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L118-L119)).

Two rewrites identify that coordinate value with the standard integral basis coordinate of $y$. The size of the embedding is the house by definition ([lines 120-122](../Edition/P/ZeroEstimates/S/SmallIdealGeneratorsAndRepresentatives.lean#L120-L122)).

The operator norm bound and the embedding identifications are library facts cited by name.

Another of the twelve is the auxiliary cell bound, the `localBound6` field ([`auxCellBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L124-L130), `P.M90161`). Start with a finite basic $S_0$, grid bounded at scales $\delta$ and $R$, supported on $J$, with integrated score at most $B$. Take $I'$ disjoint from $J$, $1\le R$, $0\le B$, $0<\kappa\le1$ and $0<\delta\le\kappa/(B+3)$.

The bound gives a finite basic $S'$, grid bounded at scales $\delta$ and $R+1$, supported on a set disjoint from $I'$, with $\mathrm{dist}(S',S_0)\le\kappa$ and integrated score at most $B+1$.

For every finite basic $x$ that is grid bounded at scales $\delta$ and $R$, supported on $I'$, with fixed projection of norm at most $\kappa/(B+3)$, the bound is
$\mathrm{score}(S')-\lambda-\lambda R\log(2R/\delta)^2\le\mathrm{score}(S'\boxplus_2 x)$.

Its threshold is [`exists_auxCellBound`](../Edition/P/ZeroEstimates/A/AuxCellBoundConstant.lean#L24-L51) (`P.M92904`). The constant $C$ comes from [`exists_height_lower_bound`](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L251-L256), and $C$ itself is the threshold. Every $\lambda\ge C$ then works.

Set $s=(B+3)/\kappa$. Since $\kappa\le1$, $s\ge3$, and $\kappa/(B+3)=1/s$. Grid boundedness of $S_0$ at scale $R$ also gives grid boundedness at scale $R+1$ ([lines 34-37](../Edition/P/ZeroEstimates/A/AuxCellBoundConstant.lean#L34-L37)).

Apply [`exists_penalized_approx_minimizer`](../Edition/P/ZeroEstimates/P/PenalizedApproximateMinimizer.lean#L17-L19) to the finite basic points that are grid bounded at scales $\delta$ and $R+1$ and supported on a set disjoint from $I'$. The integrated score is nonnegative there, and $S_0$ is a member with score at most $B$.

The minimizer is the required $S'$. It has score at most $B+1$ and satisfies $s\,\mathrm{dist}(S',S_0)\le B+1$. Since $B+1<B+3=\kappa s$ and $s>0$, cancelling $s$ gives $\mathrm{dist}(S',S_0)\le\kappa$ ([lines 43-46](../Edition/P/ZeroEstimates/A/AuxCellBoundConstant.lean#L43-L46)).

It also satisfies $\mathrm{score}(S')-1-s\,\mathrm{dist}(u,S')\le\mathrm{score}(u)$ for every $u$ in that set. That is the minimality hypothesis of the height lower bound at this $s$, where $\delta\le1/s$ and the fixed projection bound is also $1/s$.

The height lower bound gives $\mathrm{score}(S')-C-CR\log(2R/\delta)^2\le\mathrm{score}(S'\boxplus_2 x)$. Replacing $C$ by $\lambda\ge C$ only lowers the left side, since $R\log(2R/\delta)^2\ge0$ ([lines 47-51](../Edition/P/ZeroEstimates/A/AuxCellBoundConstant.lean#L47-L51)).

The assembly takes this threshold as one of the twelve bounds ([line 36](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L36)) and fills `localBound6` from it ([line 65](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L65)).

**The penalized minimizer.** [`exists_penalized_approx_minimizer`](../Edition/P/ZeroEstimates/P/PenalizedApproximateMinimizer.lean#L17-L37) (`P.M56202 11–31`) is a one-step form of Ekeland's principle. On a set $C$ where $f\ge0$, the penalized function $f(u)+s\,\mathrm{dist}(u,S_0)$ is bounded below by $0$, so its infimum is finite, and some $S'\in C$ comes within $1$ of it ([lines 20-26](../Edition/P/ZeroEstimates/P/PenalizedApproximateMinimizer.lean#L20-L26)). Comparing with $u=S_0$ gives $f(S')+s\,\mathrm{dist}(S',S_0)\le B+1$, which yields both $f(S')\le B+1$ and $s\,\mathrm{dist}(S',S_0)\le B+1$ ([lines 27-33](../Edition/P/ZeroEstimates/P/PenalizedApproximateMinimizer.lean#L27-L33)). For any other $u\in C$, the near-minimality and the triangle inequality $\mathrm{dist}(u,S_0)\le\mathrm{dist}(u,S')+\mathrm{dist}(S',S_0)$ give $f(S')-1-s\,\mathrm{dist}(u,S')\le f(u)$ ([lines 34-37](../Edition/P/ZeroEstimates/P/PenalizedApproximateMinimizer.lean#L34-L37)).

**The height lower bound.** [`exists_height_lower_bound`](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L251-L336) (`P.M10549 245–330`) takes the constant $c_1$ of an iterated box estimate and returns $C=5+60c_1$ ([lines 257-258](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L257-L258)). Its input is a base point $S'$ that is near-minimal against every competitor supported off $I'$, and a point $x$ supported on $I'$ with fixed projection of norm at most $1/s$. The proof builds one competitor and reads the inequality off it.

1. **Move $x$ off the base support.** A swap of coordinate slots carries $x$ to a point $v_0$ supported on slots disjoint from $J'\cup I'$. The swap fixes $S'$, so the score of $S'\boxplus_2 v_0$ equals that of $S'\boxplus_2 x$, and it keeps the fixed projection and the bound $\lVert v_0\rVert\le R$ ([lines 265-286](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L265-L286)).
2. **Shrink the free part.** Choose $k$ with $(R/\delta)^2\le2^k$ ([line 287](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L287)). The iterated box estimate halves the non-fixed part of $\lVert v_0\rVert^2$ $k$ times and returns a vector $v$ with the same fixed projection. Replacing $v_0$ by $v$ in $S'\boxplus_2 v_0$ raises the score by at most $k\,c_1(2R+1)\log(2(2R+1)2^k/\delta)$ ([lines 288-292](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L288-L292)). Since the fixed projection has norm at most $1/s$ and $\delta s\le1$, this gives $s\lVert v\rVert\le3/2$ ([lines 293-295](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L293-L295)).
3. **Make a competitor.** A grid-bounded point $w$ within $2\delta$ of $S'\boxplus_2v$ has score at most that of $S'\boxplus_2v$ ([lines 296-298](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L296-L298)). The radius bound for $w$ is $2R+1+2\delta$. Truncating $w$ at the grid level $A=\delta\lfloor(R+1)/\delta\rfloor\le R+1$ makes it admissible at radius $R+1$ and does not raise the score ([lines 299-312](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L299-L312)).
4. **Apply near-minimality.** The truncation lies within $2\delta+\lVert v\rVert$ of $S'$, so $s$ times that distance is at most $7/2$ ([lines 313-330](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L313-L330)). Near-minimality then gives $\mathrm{score}(S')-1-7/2\le\mathrm{score}(S'\boxplus_2x)+k\,c_1(2R+1)\log(\cdots)$. The dyadic count bounds $k\log(\cdots)$ by $20\log(2R/\delta)^2$ ([`exists_dyadic_refinement_count`](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L166-L225)), and $2R+1\le3R$, which leaves $\mathrm{score}(S')-C-CR\log(2R/\delta)^2\le\mathrm{score}(S'\boxplus_2x)$ ([lines 331-336](../Edition/P/ZeroEstimates/I/IteratedTruncationHeightBound.lean#L331-L336)).

The iterated box estimate, the swap construction and the grid approximation are cited by statement only.

Another of the twelve is the threshold projection bound, the `hMain23` field ([`thresholdProjectionBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L117-L122), `P.M90161`). Start with a rational point $y$ at radius $R\ge1$ and score at most $B$, supported on a finite set $I$. Take a second finite set $I_0$ and $0<\delta\le1$.

The bound gives a point $y'$ and a finite set $J$ disjoint from $I_0$. The point $y'$ is supported on $I\cup J$. It is rational at radius $\lambda R$, with score at most $B+\lambda R\log(2R/\delta)$. Its distance from $y$ is at most $\lambda$ times the fixed projection norm of $y$, plus $\delta$. Its own fixed projection norm is at most $\delta$.

For every local point data $\nu$, the adjusted degree of $y'$ is at most that of $y$, plus $\lambda R\log(2R/\delta)$, plus the distance from $y'$ to $y$ times the support weight of $\nu$ ([`supportWeight`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L115)).

Its threshold is [`exists_thresholdProjectionBound`](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L101-L120) (`P.M08187`). Write $a=8d^2$, where $d$ is the basis size. The witness is $2a+3+K$.

Here $K$ combines the maximum of zero and the box defect threshold, scaled by $(a+1)M$, with $|c_0|/\log 2$. The factor $M$ is $1+\log(8(a+1))/\log 2$, and $c_0$ comes from the polar correction below.

The correction is a finite basic point $\varphi$ supported on $J$, with mean zero. It is bounded by $a$ times the fixed projection norm of $y$. The sum $y\boxplus_2\varphi$ lies in the fixed polar, so its fixed projection is zero. The score of $\varphi$ is at most $c_0$ times that projection norm ([`exists_polar_correction`](../Edition/P/ZeroEstimates/D/DisjointSupportPolarCompensation.lean#L152-L155), `P.M49982`).

Set $\varepsilon=\delta/8$ and radius $aR+2\varepsilon$. Grid approximations $y_r$ of $y$ and $p_t$ of $\varphi$ at that radius keep the supports of $y$ and $\varphi$ ([lines 134-137](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L134-L137)).

Their box sum $z=y_r\boxplus_2 p_t$ is finite basic and bounded by twice the radius. Its mean has absolute value at most $4\varepsilon$ ([lines 142-156](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L142-L156)).

The box defect bound, at empty point data, bounds the score of $z$ by the scores of $y_r$ and $p_t$, plus the box constant times the radius times $\log(2\cdot\mathrm{radius}/\varepsilon)$ ([lines 140-141](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L140-L141)).

That logarithm is at most $M\Lambda$, where $\Lambda=\log(2R/\delta)$ ([lines 183-195](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L183-L195)). The radius is at most $(a+1)R$.

The fixed projection norm of $y$ is at most $R$, so the score of $p_t$ is at most $|c_0|/\log 2$ times $R\Lambda$ ([lines 202-211](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L202-L211)). Together these give score at most the score of $y$, plus $\lambda R\Lambda$ ([lines 214-219](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L214-L219)).

Take $y'$ to be the centering of $z$. It is within $4\varepsilon$ of $y\boxplus_2\varphi$, whose fixed projection is zero. So its fixed projection norm is at most $4\varepsilon=\delta/2$ ([lines 160-173](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L160-L173)).

Its distance from $y$ is at most $a$ times the projection norm, plus $4\varepsilon$. The threshold absorbs both terms ([lines 164-168](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L164-L168), [lines 221-230](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L221-L230)).

Centering keeps the score bound.

The mean and radius bounds make $y'$ rational at radius $\lambda R$ with the stated score bound ([lines 224-228](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L224-L228)). The adjusted degree bound then follows from the score bound alone ([lines 231-232](../Edition/P/ZeroEstimates/A/AdjustedHeightSupportLemmas.lean#L231-L232)).

The assembly takes this threshold as one of the twelve bounds ([line 35](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L35)) and fills `hMain23` from it ([line 64](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L64)). The polar correction, the grid approximation, the box defect bound and the adjusted degree step are cited by statement only.

Another of the twelve is the good reduction bound, the `goodReduction` field ([`goodReductionBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L29-L36), `P.M90161`). For expansion data $E$, it gives a defect value at every place. Each defect is nonnegative. Write $D$ for the degree of $E$ and $S$ for the sum of the section scores. Over any finite set of places, the weighted defect sum is at most $2D(S+\lambda D^2\log(2HD))$.

At a reduction $E'$ of $E$ at a place $p$, two more facts hold.

For any nonzero pair over the original field and any nonzero pair over the residue field closure, the squared generic fiber norm of $E'$ at the second pair equals that of $E$ at the first pair plus twice the defect at $p$. For an integral pair whose reduction is adapted to $E'$, the squared distance between the restricted value and the reduced value is at most $4$ times the degree times the defect.

Its threshold is [`exists_goodReductionBound`](../Edition/P/ZeroEstimates/G/GoodReductionDefectBound.lean#L108-L111) (`P.M48255`), with witness $\max(c,0)$. The constant $c$ comes from a weighted dimension jump bound ([`exists_weighted_dim_jump_bound`](../Edition/P/ZeroEstimates/W/WeightedLocalReductionBound.lean#L112-L187), `P.M93608 106–181`).

The defect at $p$ is a dimension defect. It sums, over $e$ from $1$ to twice the degree, the size of the $e$-th product section space of $E'$ minus that of $E$ ([`dimensionDefect2`](../Edition/P/ZeroEstimates/G/GoodReductionDefectBound.lean#L65-L66)).

Where no reduction exists, the defect is $0$. A reduction is unique when it exists, so the choice does not matter ([lines 112-118](../Edition/P/ZeroEstimates/G/GoodReductionDefectBound.lean#L112-L118)).

Each term is nonnegative. Reducing the product sections of $E$ lands inside those of $E'$ ([lines 70-85](../Edition/P/ZeroEstimates/G/GoodReductionDefectBound.lean#L70-L85)). Dimension monotonicity, with reduction preserving dimension, gives the term bound ([lines 87-91](../Edition/P/ZeroEstimates/G/GoodReductionDefectBound.lean#L87-L91)).

The norm identity is the same sum read twice. A cited formula writes each squared generic fiber norm as a sum of product section dimensions, with mean and mass terms. The means agree under reduction and both masses are $1$. Subtracting the two formulas leaves twice the defect ([lines 93-106](../Edition/P/ZeroEstimates/G/GoodReductionDefectBound.lean#L93-L106)).

For the weighted sum, places without a reduction contribute $0$ and drop out. The dimension jump bound then applies to the remaining places. Replacing $c$ by any $\lambda\ge\max(c,0)$ only enlarges the bound, since the logarithm term is nonnegative ([lines 124-145](../Edition/P/ZeroEstimates/G/GoodReductionDefectBound.lean#L124-L145)).

The dimension jump bound first works at one level $e$, then sums the resulting bound over the levels.

1. **Set up the bound.** The [regular matrix entry bound](../Edition/P/ZeroEstimates/R/RegularMatrixHouseBounds.lean#L44-L45) supplies a constant $C\ge1$ that turns a house bound into a coordinate entry bound by multiplication. With $d=[L:\mathbb Q]$, the proof chooses $c=80+20(\log C+\log d)/\log 2$, independent of $E$ and of the places ([lines 117-131](../Edition/P/ZeroEstimates/W/WeightedLocalReductionBound.lean#L117-L131)). The [jet support space is generated and its negative normalized degree score is at most $S$](../Edition/P/ZeroEstimates/S/SupportReductionScoreBound.lean#L24-L25).
2. **Bound the jumps over a prime.** At level $e$, group the places by their underlying rational prime $P$. The weight is constant on each group, equal to $\log P/d$. The [local dimension gain bound](../Edition/P/ZeroEstimates/R/ReductionDimensionJumpDefectBound.lean#L85-L91) bounds the sum of the jumps over that group by the local defect of the binomial row factor of the regular jet matrix. Since the weight is nonnegative, this gives a bound by a $\log P$-weighted sum of prime defects divided by $d$ ([lines 141-169](../Edition/P/ZeroEstimates/W/WeightedLocalReductionBound.lean#L141-L169)).
3. **Bound the prime sum.** The [jet matrix house bound](../Edition/P/ZeroEstimates/J/JetSymmetricPowerMatrixBounds.lean#L136-L138) is $(2H)^{e-1}$, so the regular matrix entries are bounded by $C(2H)^{e-1}$. The [weighted prime defect bound](../Edition/P/ZeroEstimates/N/NormalizedDegreeInequalities.lean#L216-L221) gives the negative normalized degree score plus logarithmic costs. There are $2D$ jet rows and $e$ columns; with $1\le e\le 2D$, [`tower_error_le`](../Edition/P/ZeroEstimates/W/WeightedLocalReductionBound.lean#L29-L110) bounds those costs by $cD^2\log(2HD)$ ([lines 132-140](../Edition/P/ZeroEstimates/W/WeightedLocalReductionBound.lean#L132-L140)). Thus the weighted jump sum at every level is at most $S+cD^2\log(2HD)$.
4. **Sum the levels.** Choose a reduction at each place, write the defect as the sum of its jumps, and interchange the place and level sums. The bound is the same for each of the $2D$ levels, giving the factor $2D$ in front ([lines 170-187](../Edition/P/ZeroEstimates/W/WeightedLocalReductionBound.lean#L170-L187)).

**From houses to regular matrix entries.** In [`exists_coord_matrix_entry_bound`](../Edition/P/ZeroEstimates/R/RegularMatrixHouseBounds.lean#L44-L75) (`P.M01379 38–69`), an entry of the regular matrix for multiplication by $x$ is a coordinate of $xb_j$ in the chosen basis $b$. The [trace-dual basis identity](../Edition/P/ZeroEstimates/R/RegularMatrixHouseBounds.lean#L21-L26) writes that coordinate as $\operatorname{Tr}_{L/\mathbb Q}(xb_j b_i^*)$. The [trace bound](../Edition/P/ZeroEstimates/R/RegularMatrixHouseBounds.lean#L28-L42) sums over the $d$ complex embeddings and bounds each summand by the product of the houses. If $\operatorname{house}(x)\le N$, submultiplicativity gives a bound of $dN\operatorname{house}(b_j)\operatorname{house}(b_i^*)$ for the coordinate. Bounding each basis house by the sum over its basis and taking the maximum with $1$ gives the constant $C$ used above ([lines 48-75](../Edition/P/ZeroEstimates/R/RegularMatrixHouseBounds.lean#L48-L75)).

**From section jumps to a prime defect.** For [`local_dimension_gain_sum_le`](../Edition/P/ZeroEstimates/R/ReductionDimensionJumpDefectBound.lean#L85-L116) (`P.M18767 79–110`), fix a level $e$ and use the jet matrix to express the original and reduced section spaces as preimages of the jet support space and its reduction. Their dimensions can be read as the dimension of the whole-space-plus-support block sum minus the rank of its image under the binomial row factor, by [rank–nullity for the graph of the preimage](../Edition/P/ZeroEstimates/R/ReductionDimensionJumpDefectBound.lean#L32-L39). Reduction preserves dimension, and taking the image after reduction lands inside the reduction of the original image. Thus the jump is at most the local map-image defect $\tau_p$ ([`dim_sections_le_tau`](../Edition/P/ZeroEstimates/R/ReductionDimensionJumpDefectBound.lean#L43-L83)).

Over one rational prime $P$, [`base_change3`](../Edition/P/ZeroEstimates/G/GaloisExtensionModelStructures.lean#L96-L98) bounds the sum of the $\tau_p$ by the defect of the regular matrix on the extended block sum. The proof identifies that extended block sum and regular map with those used by the prime defect bound. The prime defect is finite because the extended block sum is generated, so each $\tau_p$ is finite and passing to real values preserves the sum and the inequalities ([lines 92-116](../Edition/P/ZeroEstimates/R/ReductionDimensionJumpDefectBound.lean#L92-L116)).

**From prime defects to a degree bound.** In [`weighted_prime_defect_sum_le`](../Edition/P/ZeroEstimates/N/NormalizedDegreeInequalities.lean#L216-L242) (`P.M83406 210–236`), the generated support space is transported to the rational model. Taking its preimage under the jet matrix is compatible with taking the preimage under the regular matrix in that model ([lines 222-228](../Edition/P/ZeroEstimates/N/NormalizedDegreeInequalities.lean#L222-L228)). The [adjusted degree inequality for a matrix preimage](../Edition/P/Auxiliary/M/MatrixGraphSubobjectDegree.lean#L102-L107) bounds the $\log P$-weighted defect sum by the negative degree of the transported support space, the degrees of the graph-matrix image and the preimage, and a size cost. Trivial local point data makes the adjusted degrees ordinary degrees. Both the image and preimage are generated and have nonpositive degree, so their terms can be dropped ([lines 227-242](../Edition/P/ZeroEstimates/N/NormalizedDegreeInequalities.lean#L227-L242)).

If the original matrix has $m$ columns and $n$ rows and its regular matrix has entry bound $N\ge1$, the rational matrix has $dm$ columns and $dn$ rows. Dividing by $d$ gives the negative normalized degree score. In the size cost, $\mathrm{sizeLogCost}(d(m+2n))/d$ splits into $\mathrm{sizeLogCost}(m+2n)+(m+2n)\log d$. Thus the remaining terms are $n\log N$ and three times that split size cost ([lines 229-242](../Edition/P/ZeroEstimates/N/NormalizedDegreeInequalities.lean#L229-L242)).

The distance bound is [`dist_sq_reduced_fiber_le_defect`](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L92-L190) (`P.M94142 86–184`), applied at the unique reduction ([lines 148-149](../Edition/P/ZeroEstimates/G/GoodReductionDefectBound.lean#L148-L149)). Write $X$ for the reduction of the value of $E$ at the integral pair and $Y$ for the value of $E'$ at the reduced pair.

1. **Same shape.** [Adaptedness at the reduced pair transfers back to the integral pair](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L41-L59), and $E$ and $E'$ have the same degree and step index ([lines 96-102](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L96-L102)). At each level both steps are images of product section spaces under the evaluation row, on the $X$ side reduced ([lines 103-109](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L103-L109)). Both filtrations are supported in $[-\deg E,\deg E]$ and have the same mean, because reduction preserves the means of the component filtrations `E.z v` and of the evaluated filtration ([lines 110-129](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L110-L129)).
2. **The relative size at one index.** For each index $n$, reducing the product sections of $E$ lands inside those of $E'$, and reducing after evaluation contains evaluating after reduction ([lines 61-85](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L61-L85)). For nested spaces $A\subseteq B$, evaluation $T$ can only decrease the dimension gap, so $\dim T(B)-\dim T(A)\le\dim B-\dim A$ ([`dim_map_sub_dim_map_le`](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L32-L39)). So the relative size of the $E'$ step over the $X$ step, $\dim Y_n-\dim(Y_n\cap X_n)$, is at most the size of the $E'$ sections minus the size of the $E$ sections ([lines 86-90](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L86-L90)).
3. **Integrate.** The relative size is constant on grid intervals of length $1$ and vanishes outside the support, so its integral is a sum over the $2\deg E$ integer levels ([lines 130-152](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L130-L152)). Reindexing the levels to $e=1,\dots,2\deg E$ bounds that sum by the dimension defect ([lines 153-180](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L153-L180)).
4. **Distance.** For two filtrations supported in $[-\deg E,\deg E]$, the squared distance is at most $2\deg E$ times the joint integral of $|x_1-x_2|$. With equal means that integral is twice the relative-size integral, which gives $4\deg E$ times the defect ([lines 182-190](../Edition/P/ZeroEstimates/R/ReductionGenericFiberDistance.lean#L182-L190)).

The assembly takes this threshold as one of the twelve bounds ([line 37](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L37)) and fills `goodReduction` from it ([line 66](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L66)). The jet matrix house bound, the base-change bound for local defects, the adjusted degree inequality and the norm formula are cited by statement only.

Another of the twelve is the frame value height bound, the `hPositiveBound` field ([`frameValueHeightBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L65-L73), `P.M90161`).

For adapted $(s,1)$ with $s\in\mathcal O_L$, and for adapted coprime integer pairs $(p_1,p_2)$, the value is finite basic. Its score is at most the sum of the section scores plus $\lambda$ times the squared degree times a logarithm of the height data.

Its threshold is [`exists_frameValueHeightBound`](../Edition/P/ZeroEstimates/F/FrameAndTowerBounds.lean#L25-L28) (`P.M62568`), with witness $3\max(c_0,0)$.

The base case is an adapted $(0,1)$ value ([lines 29-36](../Edition/P/ZeroEstimates/F/FrameAndTowerBounds.lean#L29-L36)). The generic fiber bound gives the estimate with constant $\max(c_0,0)$ in place of $c_0$.

**The height at $(0,1)$.** In [`height_generic_fiber_le_sum2`](../Edition/P/ZeroEstimates/G/GenericFiberHeightSumUpperBound.lean#L24-L82) (`P.M74494 19–77`), write $D=\deg E$ and $X=\log(2H(D+1))$. Adaptedness identifies the value with the support filtration, so its integrated score is the sum of the negative normalized degree scores of the $2D$ evaluated section steps ([lines 35-41](../Edition/P/ZeroEstimates/G/GenericFiberHeightSumUpperBound.lean#L35-L41)). The [section degree recurrence](../Edition/P/ZeroEstimates/A/AdaptedSectionDegreeRecurrence.lean#L75-L77) bounds each summand by the difference of two consecutive section scores plus an error. For the step $j+1\le 2D$, the proof bounds $\log(2(j+1))$ by $2X$ and the error by $c_1(2D)(2X)$ ([lines 46-66](../Edition/P/ZeroEstimates/G/GenericFiberHeightSumUpperBound.lean#L46-L66)). The initial score is zero, so telescoping leaves the negative score of the last section and a total error of $8c_1D^2X$. The [expansion score lower bound](../Edition/P/ZeroEstimates/E/ExpansionSubobjectScoreLowerBound.lean#L23-L24) bounds that negative score by the sum of the integrated scores of the component filtrations `E.z v` plus $c_2D^2X$, giving $c_0=c_2+8c_1$ ([lines 67-82](../Edition/P/ZeroEstimates/G/GenericFiberHeightSumUpperBound.lean#L67-L82)).

For $(s,1)$, the shear matrix $\begin{pmatrix}1&s\\0&1\end{pmatrix}$ has determinant $1$ ([lines 42-51](../Edition/P/ZeroEstimates/F/FrameAndTowerBounds.lean#L42-L51)).

Moving the expansion data by that matrix sends the $(0,1)$ value to the $(s,1)$ value. Entry houses grow by at most the factor recorded in the new height $H'$ ([lines 52-77](../Edition/P/ZeroEstimates/F/FrameAndTowerBounds.lean#L52-L77)).


**Transport to the standard frame.** [`move`](../Edition/P/ZeroEstimates/E/ExpansionDataUnimodularMove.lean#L32-L93) and its evaluation lemmas (`P.M20845 26–87`) right-multiply each lift by $\gamma$ and retain the filtrations and radii. Since $\det\gamma=1$, the lifts still have determinant one and their first rows remain pairwise independent; the new height is the supplied entry bound $H'$ ([lines 32-71](../Edition/P/ZeroEstimates/E/ExpansionDataUnimodularMove.lean#L32-L71)). For the moved data at $(0,1)$, each adaptedness test is the original test at the second column $\gamma(0,1)$ ([`isAdapted_move_zero_one`](../Edition/P/ZeroEstimates/E/ExpansionDataUnimodularMove.lean#L73-L81)). At adapted pairs, evaluation is evaluation of the support filtration. Its [change of coordinates](../Edition/P/Auxiliary/S/SupportFiltrationTransformationsPart2.lean#L72-L78) identifies the moved value at $(0,1)$ with the original value at that second column ([`move_genericFiber_eq`](../Edition/P/ZeroEstimates/E/ExpansionDataUnimodularMove.lean#L83-L93)).

A logarithm bound then absorbs the height change. The factor $3$ in the threshold covers that step ([lines 78-86](../Edition/P/ZeroEstimates/F/FrameAndTowerBounds.lean#L78-L86)).

**Absorbing the moved height.** The two [logarithm comparisons](../Edition/P/ZeroEstimates/L/LogarithmBoundsAndCoprimeMatrixLift.lean#L19-L57) (`P.M54636 13–51`) compare the new log argument with a cube. Put $B=\deg E+1$. For the shear, write $A=\operatorname{house}(s)$. Rounding gives $H'\le 2H(1+A)+1$. In [`log_bound_of_height`](../Edition/P/ZeroEstimates/L/LogarithmBoundsAndCoprimeMatrixLift.lean#L19-L37), this yields $2H'B\le 8(H+A)^2B\le [2(H+A)B]^3$, using $H+A,B\ge1$. For the integer pair, write $M=\max(|p_1|,|p_2|)\ge1$. In [`log_bound_mul2`](../Edition/P/ZeroEstimates/L/LogarithmBoundsAndCoprimeMatrixLift.lean#L39-L57), $H'=2H(M+1)$ and $2H'B\le 4(2HB)M\le (2HB)^3M^3$ since $2HB\ge2$. Applying the logarithm gives the factor $3$, with the integer-pair term splitting as $3(\log(2HB)+\log M)$.

For a coprime pair, an $SL_2(\mathbb Z)$ completion supplies the moving matrix instead ([lines 88-105](../Edition/P/ZeroEstimates/F/FrameAndTowerBounds.lean#L88-L105)). The same move and logarithm steps close the bound, with $\log\max(|p_1|,|p_2|)$ as the height term ([lines 106-145](../Edition/P/ZeroEstimates/F/FrameAndTowerBounds.lean#L106-L145)).

**A bounded coprime completion.** [`exists_sl2_completion`](../Edition/P/ZeroEstimates/L/LogarithmBoundsAndCoprimeMatrixLift.lean#L59-L117) (`P.M54636 53–111`) starts with $ua+wb=1$ for the coprime column $(a,b)$. If $b=0$, then $|a|=1$ and the matrix with rows $(0,a)$ and $(-a,0)$ has determinant one ([lines 62-83](../Edition/P/ZeroEstimates/L/LogarithmBoundsAndCoprimeMatrixLift.lean#L62-L83)). Otherwise put $u'=u\bmod b$ and $w'=w+(u\mathbin{\mathrm{div}} b)a$ using integer Euclidean division. The division identity preserves $u'a+w'b=1$ and gives $0\le u'<|b|$. Since $|w'b|=|1-u'a|\le 1+|b||a|$ and $|b|\ge1$, one gets $|w'|\le |a|+1$ ([lines 84-105](../Edition/P/ZeroEstimates/L/LogarithmBoundsAndCoprimeMatrixLift.lean#L84-L105)). The matrix with rows $(w',a)$ and $(-u',b)$ has determinant one by Bézout, and all four entries have absolute value at most $\max(|a|,|b|)+1$ ([lines 106-117](../Edition/P/ZeroEstimates/L/LogarithmBoundsAndCoprimeMatrixLift.lean#L106-L117)).

The assembly takes this threshold as one of the twelve bounds ([line 31](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L31)) and fills `hPositiveBound` from it ([line 60](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L60)). The section degree recurrence, the expansion score lower bound and the support-filtration change of coordinates are cited by statement only.

Another of the twelve is the width bound, the `nodeBound` field ([`widthBound3`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L88-L93), `P.M90161`).

For $k,R,Q\ge1$, when every section has the same radius $R$, the height parameter equals $k$, and every lift is the unipotent shear by its index, it bounds the score at $(Q,1)$. The bound is the section score sum, a $\log Q$ Gram pairing term, and $\lambda k^3R^2\log(4dk^2R)$, where $d$ is the basis size.

Its threshold is [`exists_widthBound`](../Edition/P/ZeroEstimates/W/WidthBoundConstant.lean#L30-L34) (`P.M00341`), with witness $c_2+8c_1$. Here $c_1$ comes from a step height lower bound and $c_2$ from a score expansion lower bound.

The score at $(Q,1)$ is a sum over $2kR$ steps ([lines 40-50](../Edition/P/ZeroEstimates/W/WidthBoundConstant.lean#L40-L50)). Each step is bounded by a section score difference, a $\log Q$ degree term, and an error term $m$.

The section differences telescope. The empty product score vanishes, so only the final section term remains ([lines 51-60](../Edition/P/ZeroEstimates/W/WidthBoundConstant.lean#L51-L60)).

The generated degree sum is then bounded by the Gram pairing expression in the statement ([lines 61-69](../Edition/P/ZeroEstimates/W/WidthBoundConstant.lean#L61-L69)). Adaptedness at $(Q,1)$ identifies the support filtration value with the expansion value there.

The remaining terms are absorbed into $\lambda k^3R^2\log(4dk^2R)$. The $c_2$ term uses $\log(2H(kR+1))\le\log(4dk^2R)$. The step errors use the doubled logarithm bound and give the $8c_1$ part ([lines 74-115](../Edition/P/ZeroEstimates/W/WidthBoundConstant.lean#L74-L115)).

The assembly takes this threshold as one of the twelve bounds ([line 33](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L33)) and fills `nodeBound` from it ([line 62](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L62)). The step lower bound, the score expansion bound, the height sum formula and the Gram degree bound are cited by statement only.

Another of the twelve is the node reduction bound, the `node` field ([`nodeReductionBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L99-L107), `P.M90161`).

For a nonzero pair $p\in\mathcal O_L^2$ with both houses at most $H_p\ge1$, the support filtration value at $p$ is finite basic. Its score is at most the node height budget ([`nodeHeightBudget`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L95-L97)). At any place where the reduced pair is nonzero, the squared distance between the two values after reduction is at most $4$ times the degree times the local error. The same budget bounds every finite weighted sum of the nonnegative errors.

Its threshold is [`exists_nodeReductionBound`](../Edition/P/ZeroEstimates/N/NodeReductionBoundConstant.lean#L23-L27) (`P.M19496`), with witness $2c_1$. The constant $c_1$ comes from a cited reduction error bound.

That bound supplies one error term for each of the $2\deg E$ steps. Twice the degree times the scaled height bound fits inside the node height budget once $\lambda\ge2c_1$ ([lines 28-51](../Edition/P/ZeroEstimates/N/NodeReductionBoundConstant.lean#L28-L51)).

Finiteness is a generic fiber fact, traced below. The score is a step sum, and each step is at most the scaled height bound, so the budget comparison gives the score bound ([lines 52-65](../Edition/P/ZeroEstimates/N/NodeReductionBoundConstant.lean#L52-L65)).

The error function is the sum of the step errors. Summing the weighted step bounds gives the same budget bound. The distance estimate below plus the step error bounds gives each reduction distance bound ([lines 66-81](../Edition/P/ZeroEstimates/N/NodeReductionBoundConstant.lean#L66-L81)).

The assembly takes this threshold as one of the twelve bounds ([line 34](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L34)) and fills `node` from it ([line 63](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L63)). The reduction error bound is cited by statement only.

The three generic fiber facts used above have short proofs. Write $y$ for the support filtration value at a nonzero integral pair, and $R$ for the degree.

- **Finiteness.** [`genericFiber_fin_of_ne_zero`](../Edition/P/ZeroEstimates/G/GenericFiberFiniteness.lean#L19-L33) (`P.M44490 14–28`). The steps of $y$ are evaluations of the generated steps of $E$, which take finitely many values. Each step is the image of a generated family under evaluation, so it is generated too ([lines 28-33](../Edition/P/ZeroEstimates/G/GenericFiberFiniteness.lean#L28-L33)).
- **The score as a step sum.** [`height_generic_fiber_eq_step_sum`](../Edition/P/ZeroEstimates/G/GenericFiberHeightStepSum.lean#L21-L88) (`P.M28129 16–83`). The step of $y$ at $a$ is the step at $\lceil a\rceil$, it is the whole space at or below $-R$, and it is zero above $R$ ([lines 25-30](../Edition/P/ZeroEstimates/G/GenericFiberHeightStepSum.lean#L25-L30)). Both ends have score $0$, so the score function is a sum of indicators of the unit intervals $(n-1,n]$ for $-R<n\le R$ ([lines 46-78](../Edition/P/ZeroEstimates/G/GenericFiberHeightStepSum.lean#L46-L78)). Integrating gives the integrated score as minus the sum of the $2R$ step scores ([lines 79-88](../Edition/P/ZeroEstimates/G/GenericFiberHeightStepSum.lean#L79-L88)).
- **The distance estimate.** [`reduction_genericFiber_dist_sq_le`](../Edition/P/ZeroEstimates/G/GenericFiberDistanceIntegral.lean#L91-L138) (`P.M25204 86–133`). The reduced value of $y$ and the value of the reduction $E'$ at the reduced pair are both supported in $[-R,R]$ with steps constant on unit intervals, since reduction sends the whole space to itself and zero to zero ([lines 107-129](../Edition/P/ZeroEstimates/G/GenericFiberDistanceIntegral.lean#L107-L129)). For two such filtrations the integral of the step distance is the sum of the $2R$ step distances ([`integral_dist_eq_sum_of_ceil_steps`](../Edition/P/ZeroEstimates/G/GenericFiberDistanceIntegral.lean#L23-L85)). The filtration distance inequality bounds the squared distance by $2R$ times that integral, which is at most $4R$ times the sum ([lines 130-138](../Edition/P/ZeroEstimates/G/GenericFiberDistanceIntegral.lean#L130-L138)).

Another of the twelve is the discretization height bound, the `scaledPartitionFamily` field ([`discretizeHeightBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L25-L27), `P.M90161`). For an adapted partition path $x$, grid width $\delta>0$, shift $\theta$ and truncation $a\ge0$, the truncated discretization is finite basic. Its integrated score is at most $\lambda(\mathrm{norm2}(W.F\,x)+\delta)$.

Its threshold is [`exists_discretizeHeightBound`](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L93-L100) (`P.M52681`), with witness $2000$.

The extension filtration identifies the two truncated discretizations. Finiteness on the extended side matches finiteness on the rational side, and the integrated score equals the rational degree $D$ ([lines 80-87](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L80-L87)). The norms also match ([lines 90-91](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L90-L91)).

The degree discretization estimate traced above then gives finiteness and $D\le2000(\mathrm{norm2}(A.F\,x)+\delta)$. Rewriting the score and the norm, and using $\lambda\ge2000$ with $\mathrm{norm2}(A.F\,x)+\delta\ge0$, gives the bound.

The assembly takes this threshold as one of the twelve bounds ([line 29](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L29)) and fills `scaledPartitionFamily` from it ([line 58](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L58)).

**The extension filtration facts.** All of them are proved in the same module (`P.M52681 14–66`). The extension map sends a subspace $U$ on the rational side to a subspace on the extended side.

- **Dimension.** The cell map writes the extended subspace as a product of $|D|$ copies of $U$, one for each basis slot. Cancelling the positive factor $|D|$ shows that extension keeps the dimension ([`dim_ext`](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L25-L30)).
- **Top and intersections.** Extension sends the whole space to the whole space and an intersection to the intersection of the extensions, because the cell map is injective and the product of intersections is the intersection of products ([lines 32-40](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L32-L40)).
- **The transported filtration.** Dimension and top preservation let `extFiltration` map a rational filtration step by step ([lines 42-43](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L42-L43)). For an adapted partition path, the extended filtration is exactly this transport of the rational one, by the model's step identity ([lines 45-46](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L45-L46)).
- **Discretization and truncation.** Both act step by step, so they commute with the transport ([lines 48-53](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L48-L53)).
- **Finiteness.** The steps of the transport are the images of the rational steps, so finitely many steps stay finitely many, and each step stays generated ([lines 55-61](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L55-L61)).
- **Score.** For a finite basic rational filtration each step is generated, so at each level the extended score of the transported step equals the rational degree of the original step. Integrating over levels gives $\mathrm{score}=D$ ([lines 63-66](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L63-L66)).
- **Norm.** Extension preserves intersections, so the transport is an isometry. It also sends $0$ to $0$, so $\mathrm{norm2}$ is unchanged ([lines 68-72](../Edition/P/ZeroEstimates/L/LocalExpansionTransferLemmas.lean#L68-L72)).

Another of the twelve is the tower span bound, the `towerSpan` field ([`towerSpanBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L82-L86), `P.M90161`). Take expansion data with $k\ge1$ sections adapted at $(0,1)$, positive step counts $s_v$, and a step sandwich $W$ ([`StepSandwich`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L75-L80)). Write $\mathrm{sg}=\sum_v s_v$.

For a natural number $m$, assume that section $v$ satisfies [`IsIntegerStep`](../Edition/P/Auxiliary/F/FrobeniusDataAndSymmetricPowerMatrices.lean#L28-L29) with radius $m s_v$. The step at $t$ is the step at $\lceil t\rceil$, with the whole space at $-m s_v$ and zero at $m s_v+1$. Then the score at $(0,1)$ is at most the section score sum, plus $\lambda\,\mathrm{sg}^2\log(2H)$, plus $\lambda(m+2)\,\mathrm{sg}\log(24\,\mathrm{sg})$.

Its threshold is [`exists_towerSpanBound`](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L23-L27) (`P.M17377`), with witness $5c_R+8c_F+1$. The constant $c_F$ comes from a prefix cell estimate. The constant $c_R$ comes from a Frobenius step lower bound.

Write $F$ for the value at $(0,1)$ and $g_j$ for its step scores. Joint vertex scores at depths $3\,\mathrm{sg}+1$ and $2\,\mathrm{sg}+1$ give sequences $a_n$ and $b_n$. Section step scores give $Z_n$, and $w_j$ is the size of $W_j$ ([lines 35-46](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L35-L46)).

The prefix estimate bounds $a_n-c_Fc_1$ by a block of $\mathrm{sg}$ step scores plus $b_n$, where $c_1=(3\,\mathrm{sg}+1)(1+\lceil\log_2(3\,\mathrm{sg}+1)\rceil)\log 2$ ([lines 47-53](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L47-L53)). The step lower bound gives $b_n+Z_n$ minus two error terms at most $a_{n+1}$ ([lines 54-55](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L54-L55)).

Summing over $2m+4$ blocks recovers the score of $F$ with a sign change ([lines 56-73](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L56-L73)). Summing $Z_n$ over $2m+3$ blocks gives minus the section score sum ([lines 74-99](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L74-L99)).

Shifting the $a_n$ sum by one leaves the differences $a_{n+1}-b_n$ and the boundary terms $a_{-m}=0$ and $-b_{m+3}\ge0$ ([lines 100-113](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L100-L113)). Adding the two summed inequalities joins the blocks ([lines 114-139](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L114-L139)).

The shifted size differences sum to at most $5$ ([lines 140-145](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L140-L145)). Also $c_1\le4\,\mathrm{sg}\log(24\,\mathrm{sg})$ ([line 154](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L154)).

So $5c_R$ covers the $\mathrm{sg}^2\log(2H)$ error and $2c_R+8c_F$ covers the $(m+2)\,\mathrm{sg}\log(24\,\mathrm{sg})$ error. Both fit under $\lambda$ ([lines 157-169](../Edition/P/ZeroEstimates/T/TowerSpanBoundExistence.lean#L157-L169)).

The assembly takes this threshold as one of the twelve bounds ([line 32](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L32)) and fills `towerSpan` from it ([line 61](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L61)). The prefix estimate, the step lower bound and the score sum identities are cited by statement only.

Another of the twelve is the short generator bound, the `short` field ([`shortGeneratorBound`](../Edition/P/ZeroEstimates/B/BoxEstimateHypotheses.lean#L45-L48), `P.M90161`). For every nonzero ideal $\mathfrak a$ there are $\pi\in\mathfrak a$ and an ideal $\mathfrak m$ with $(\pi)=\mathfrak a\mathfrak m$ and $(m_0)\le\mathfrak m$.

For every embedding $\varphi:L\to\mathbb C$, both $\lVert\varphi\pi\rVert\le\lambda(\mathrm{absNorm}\,\mathfrak a)^{1/d}$ and $(\mathrm{absNorm}\,\mathfrak a)^{1/d}\le\lambda\lVert\varphi\pi\rVert$ hold. Here $d$ is the basis size.

Its threshold is [`exists_shortGeneratorBound`](../Edition/P/ZeroEstimates/G/GaloisConjugateBounds.lean#L63-L75) (`P.M72526`). It sets $m_0$ to the factorial of the ceiling of $C$, and the threshold to $C+c^{-1}$. The constants $c$ and $C$ come from a cited balanced ideal element result.

That result supplies $\pi$, $\mathfrak m$, the product equation, a divisibility giving $(m_0)\le\mathfrak m$, and the two embedding bounds with constants $C$ and $c$ ([lines 64-68](../Edition/P/ZeroEstimates/G/GaloisConjugateBounds.lean#L64-L68)). The factorial makes $m_0$ positive.

The basis size equals $[L:\mathbb Q]$, which converts the exponent ([line 70](../Edition/P/ZeroEstimates/G/GaloisConjugateBounds.lean#L70)). The upper bound then uses $\lambda\ge C$. The lower bound first gives $(\mathrm{absNorm}\,\mathfrak a)^{1/d}\le c^{-1}\lVert\varphi\pi\rVert$, then uses $\lambda\ge c^{-1}$ ([lines 71-75](../Edition/P/ZeroEstimates/G/GaloisConjugateBounds.lean#L71-L75)).

The assembly takes $m_0$ and this threshold as one of the twelve bounds ([line 40](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L40)) and fills `short` from them ([line 69](../Edition/P/ZeroEstimates/B/BoxEstimatesAssembly.lean#L69)).

**The balanced ideal element.** [`exists_balanced_ideal_element`](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L76-L171) (`P.M64554 70–165`) is the cited result. Write $d=[L:\mathbb Q]$ and $N=\mathrm{absNorm}\,\mathfrak a$. It gives $c,C>0$ such that every nonzero ideal $\mathfrak a$ contains a nonzero $\pi$ with $cN^{1/d}\le\lVert\sigma\pi\rVert\le CN^{1/d}$ at every embedding $\sigma$, together with an ideal $\mathfrak m$ with $(\pi)=\mathfrak a\mathfrak m$, $\mathrm{absNorm}\,\mathfrak m\le C$ and $\mathfrak m\mid(\lceil C\rceil!)$.

The upper bound comes first, from Minkowski's convex body theorem ([`exists_small_nonzero_ideal_element2`](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L24-L74), `P.M64554 18–68`). Let $M$ be the Minkowski bound of the unit ideal and $B=M+1$ ([lines 28-31](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L28-L31)). The box where every infinite place is below $t=BN^{1/d}$ has volume at least $t^d=B^dN$, while the Minkowski bound of $\mathfrak a$ is $NM<NB^d$ ([lines 46-63](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L46-L63)). So $\mathfrak a$ has a nonzero element $\pi$ with $w(\pi)<BN^{1/d}$ at every infinite place $w$ ([lines 64-74](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L64-L74)).

The theorem takes $C=B^d$ and $c=1/B^d$ ([lines 85-91](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L85-L91)). The norm of $(\pi)$ is the product of $w(\pi)^{m_w}$ over the infinite places, with $m_w$ the place multiplicity ([lines 19-22](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L19-L22)). Each factor is below $t^{m_w}$, so this product is at most $t^d=B^dN$ ([lines 102-109](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L102-L109)). Since $(\pi)\subseteq\mathfrak a$, the norm of $(\pi)$ is a multiple of $N$, and in particular at least $N$ ([lines 110-115](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L110-L115)).

1. **The cofactor.** Write $(\pi)=\mathfrak a\mathfrak m$. Then $N\cdot\mathrm{absNorm}\,\mathfrak m\le B^dN$, so $\mathrm{absNorm}\,\mathfrak m\le B^d$ ([lines 116-123](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L116-L123)).
2. **The lower bound.** Suppose some place had $w(\pi)<N^{1/d}/B^d$. Bounding the other factors by $t^{m_{w'}}$ would make the whole product less than $(1/B^d)\,t^d=N$, contradicting the bound from below ([lines 129-160](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L129-L160)).
3. **The upper bound.** $w(\pi)<BN^{1/d}\le B^dN^{1/d}$ ([lines 161-163](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L161-L163)).
4. **The divisibility.** The norm of $\mathfrak m$ is a positive integer at most $\lceil B^d\rceil$, so it divides $\lceil B^d\rceil!$. The norm of an ideal lies in the ideal, so $\lceil B^d\rceil!\in\mathfrak m$ ([lines 164-171](../Edition/P/ZeroEstimates/B/BalancedIdealElementsInNumberFields.lean#L164-L171)).

Minkowski's convex body theorem and the volume formulas come from Mathlib and are cited by statement.

#### Where the threshold enters

Fix natural numbers $c,c',b,h$ with $1\le c$. Here $b$ is `w879939` and $h$ is `cH`. Given the preceding existence statement, `w564197` in `P.M14558:102-106` gives $A\in\mathbb N$, $A\ge1$, such that for every $B\in\mathbb N$ there is $D\in\mathbb R$ and, for all sufficiently large natural $m$, **every** prime $q\in\mathcal Q$ with
$m^{2A-1}\le q\le m^{2B}$ admits $w$ and a record `w022612` with $\ell\le D\log m$. There is no assertion that this interval contains a suitable prime.

1. `P.M14558:107-127` sets
   $u=c'+b+1$, $v=4(u+1)+uh+c'b+c'+b$, $W=(v+u)(c'+b+h)$,
   $g=W+v+c+c'+5$, $j=u(h+1)$ and $a_*=20(g+u)+j(4d+1)+1$.
   Apply `P.M60906:14-23` at exponent $a_*>0$ to get $B_*,C_*$ with $C_*>0$. **Now** choose $w$ with $\lambda(w)\ge C_*$. Return $A=c+c'+3$. Neither $B$ nor $q$ was needed.
2. Given $B$, take $r=(4B+5)d+2B+c+c'+8$, $T=m^r$ and
   $D=r(v+1)+r(\lceil B_*\rceil_++1+W)+r+4B+2b+20$, where the ceiling takes values in $\mathbb N$. Take $\ell=D\log m$. The eventual conditions include $m\ge200$, $8m_0,\lambda^{10},e^\lambda,C_*\le m$ and $\ell^c\le m$. In particular $\lambda\le\log m\le\ell$ (`P.M14558:128-148`, `P.M14558:158-183`, `P.M14558:191-209`, `P.M14558:302-305`).
3. At $T$ the allowed interval $[T^{-a_*/(3d)},1]$ contains $\zeta=T^{-j}$. The choice gives a **new** $w'$ preserving $H,\lambda,m_0$, an integer $Y_0\in[T^{a_*},T^{B_*}]$ and primes $Y_0<p\le Y_0(1+\zeta)$ with weights $\log p/\Lambda$, where $\Lambda=\sum\log p\ge\zeta^{d+1}Y_0/C_*\ge T^{20(g+u)}$ (`P.M14558:210-234`, `P.M60906:34-49`, `P.M60906:70-106`).
   This supplies actual reductions on the support. The ideal has absolute norm $Y_0$ and there are $H_0\in\mathcal O_L$ and a positive integer $m_*\le\lambda$ with $H_0\mid m_*x$ for every ideal element $x$ and
   $Y_0^{1/d}/\lambda\le|\phi(H_0)|\le\lambda Y_0^{1/d}$ for every complex embedding. At each support prime $H_0$ is nonzero modulo $p$ and some $u_p$ of house at most $\zeta Y_0^{1/d}$ makes $H_0+m_*u_p$ vanish modulo $p$ but survive modulo $p^2$ (`P.M44901:15-22`, `P.M33057:36-38`, `P.M33057:53`). The integer $m_*$ here is existential inside the predicate.
4. Use scales of lengths $2m$ and $1$ with the same weights, $T$, $e=T^{-u}$, $\tau=T^{-v}$, $G=T^g$, lower endpoint $Y_0$ and $Y=2Y_0$. Set $\beta=T^v$, $T'=T^u$ (`P.M87508:10-23`, `P.M14558:235-246`). The grid construction takes
   $\eta=(50m^{c'+1})^{-1}$, $l=\lfloor\log(q(1-4/m))/\eta\rfloor$ and $K=l+\lceil\log(4m^{c+2})/\eta\rceil$.
   Hence $V=e^{l\eta}$ satisfies $q(1-6/m)\le V\le q(1-4/m)$, $V\le q(1-1/T)$ and $\log q\le l\eta+7/m$ (`P.M96058:9-16`, `P.M96058:27-29`, `P.M96058:48-61`, `P.M96058:83-95`).
5. Put $Z=(qm^2)^2$, $X=(2Y_0T^W)^{2m+2}$. Since $\log X\le Z$, choose auxiliary primes away from the discriminant in $(Z,4Z]$ with product $X\le N_0\le4ZX$ (`P.M03419:36-39`, `P.M14558:247-265`). For $i\le2m$ use
   $N_i^*=m_0N_0\,2^{e_i}\lceil T^b\rceil$ with nondecreasing $e_i$ and $2^{e_i}\ge T^b q^{(i+1)/d}$. Dyadic rounding gives $N_i^*\mid N_{2m}^*$ while
   $\log N_i^*\le\log N_0+(i+1)\log q/d+(2b+3)\ell$
   (`P.M54493:158-182`, `P.M74274:117-122`). `P.M14558:266-301` checks in particular $\log N_{2m}^*\le m\ell^2$, $(4Z)^d\le T$ and $32cm\le Z$. `P.M14558:308-359` fills the record, including the bounds at both $T$ and $T'$.

#### What the five hypotheses of the prime estimate buy

The five predicates of `w621260` appear in `P.M56340:18-19`. Each row describes its use. The full quantified conditions are part of the hypothesis, including the scale and size restrictions at the indicated lines.

| Input | What is supplied |
| --- | --- |
| `w416668` (`P.M09036:22-27`) | For each precision exponent a uniform exponent giving equivariant maps for bounded, measurable, decreasing layers constant on grid cells and zero off them, at the allowed moduli (`P.M04735:33-35`, `P.M52190:13-15`, `P.M33057:64-71`). |
| `w796216` (`P.M09036:29-62`) | Two exponents, a finite family of profiles approximating the quartic kernel and **two** simultaneous approximation bounds for any admissible maps. |
| `w354439` (`P.M71675:18-48`) | A rational approximant with a distance bound and an upper bound on the modified height subtracting a sum of local contributions. |
| `w327258` (`P.M71675:50-79`) | When one layer changes on the specified interval, the two permitted lifts have scaled local images at distance at most $\beta/T$. |
| `w782170` (`P.M71675:81-103`) | One auxiliary variable and approximant for all selected Frobenius pairs with the local bound involving $s(\log p+\log\lvert\Theta\rvert+3\eta)$ and $200\,n_{\rm sc}\log(\beta T)\beta e^{i_\alpha\eta}/p$, with an additional $\beta/T$ after summation. |

Two of the five predicates are constructed from the band approximant hypothesis. The local estimate at Frobenius pairs, `w782170`, is [`TruncatedRectangleEstimate`](../Edition/P/ZeroEstimates/Q/QuantitativeMainBoundComponents.lean#L87-L109) (`P.M71675:81-103`).

Its construction is [`cap_estimates_of_band_approximant`](../Edition/P/ZeroEstimates/S/SphereCapEstimates.lean#L123-L138) (`P.M25603:117-132`). The final assembly applies it to the band approximant data ([line 38](../Edition/P/ZeroEstimates/F/FieldCriterionFromMainHypotheses.lean#L37-L38)).

The proof first takes a threshold $c_2\ge10$ from [`exists_cap_threshold_bound`](../Edition/P/ZeroEstimates/S/SphereCapEstimates.lean#L53-L61) (`P.M25603:47-55`). Component data from the band approximants then gives $c_F\ge c_2$ ([`exists_component_data_of_band`](../Edition/P/ZeroEstimates/C/ComponentDataFromBandApproximants.lean#L23)).

The cap threshold at $(c_2,c_F)$ gives $c_1$. The component data at $c_F$ gives $c_3$. The exponent in the predicate is $\max(c_1,c_3)$, so both inputs apply at once.

For data satisfying the cap input conditions at that exponent, the component data gives a prime stage context $U$. The cap threshold gives the local bound at every selected prime for that same $U$.

The conclusion packages the fields of $U$. These are the auxiliary variable $Z$ and its joint uniformity with the entire family of pairs $(X_\alpha,V_\alpha)$, the base point in the fixed polar with its invariance, norm and path approximation bounds, and the local bound at each prime. The component data lemma is used here by statement. The cap threshold is derived as follows.

The cap threshold itself combines three bounds. Their thresholds are merged by taking a maximum, and the working exponent is at least $39$ ([lines 62-71](../Edition/P/ZeroEstimates/S/SphereCapEstimates.lean#L62-L71)).

In the [two cases](../Edition/P/ZeroEstimates/S/SphereCapEstimates.lean#L76-L85), when $\sigma=1$ the trivial twist bound applies directly. At $\sigma\ne1$ the proof combines the prime component bound with the layer and separation bounds.

Two elementary estimates absorb the error terms. They are a logarithmic ratio bound ([`log_ratio_bound2`](../Edition/P/ZeroEstimates/S/SphereCapEstimates.lean#L25-L35)) and a small product bound ([`small_product_le`](../Edition/P/ZeroEstimates/S/SphereCapEstimates.lean#L37-L50)). The condition $c\ge39$ ensures $T^{39}\le T^c\le\beta$ in the logarithmic bound. The trivial twist bound is opened in the next paragraph. The layer, separation and prime component bounds are used here by statement.

The trivial twist bound is [`trivial_twist_cap_bound`](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L28-L173) (`P.M44766:23-168`). Write $y$ for the point of $U$, $s_\alpha$ for the weight $s_\alpha(p)$ and $T_2=T^{30}$ for the inner scale of $U$. The [identity case of the stabilizer size bound](../Edition/P/ZeroEstimates/I/IdentityStabilizerSizeBounds.lean#L33) gives $\|y\|^2\le T^6$, so $\|y\|\le T^3$ ([lines 50-59](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L50-L59)). The weights are rescaled by their maximum $M$: $s_\alpha=M\,t_\alpha$ with $t_\alpha\le1$, and $M\le\beta T$ ([lines 71-89](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L71-L89)).

The [cover estimate](../Edition/P/ZeroEstimates/P/PolarAndStabilizerCoverEstimates.lean#L53) bounds the cap pairing by the stage pairing of $y$ with the weighted mixture plus $\sum_\alpha s_\alpha\log|\Theta_\alpha|$. The [rescaling lemma](../Edition/P/ZeroEstimates/M/MixedResidueStagePairingBound.lean#L51) bounds that stage pairing by $M$ times the residue pairing at the weights $t$, plus $2\|y\|\le2T^3$ ([lines 90-91](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L90-L91)).

Because $\sigma=1$, every residue $x$ at $p$ satisfies $x=x^P$, so the [residue field has exactly $P$ elements](../Edition/P/ZeroEstimates/F/FrobeniusFixedResidueCardinality.lean#L19) ([lines 99-103](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L99-L103)). The [stabilizer cover bound](../Edition/P/ZeroEstimates/I/IdentityStabilizerPrimeDivisibility.lean#L54) then bounds the residue pairing by $\sum_\alpha t_\alpha\log P+T\sqrt{T_2^{-10}}+T_2^{-10}$ ([line 92](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L92)). Since $T_2^{-10}=T^{-300}$, the error is at most $2T^{-3}$, and the factor $M\le\beta T$ turns it into $2\beta/T^2$ ([lines 105-139](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L105-L139)).

The cap pairing is therefore at most $\sum_\alpha s_\alpha(\log P+\log|\Theta_\alpha|)+2\beta/T^2+2T^3$. The error budget has the same two sums, the nonnegative terms $3\eta s_\alpha$ and $200\,n\log(\beta T)\,\beta e^{i_\alpha\eta}/P$, and $\beta/T$. With $T\ge100$ and $\beta\ge T^{10}$, both $2\beta/T^2$ and $4T^3$ are at most $\beta/(2T)$ ([lines 155-170](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L155-L170)), which closes the bound ([lines 172-173](../Edition/P/ZeroEstimates/T/TrivialTwistCapBound.lean#L172-L173)). The five lemmas linked by description in these paragraphs are used by statement.

A second predicate also comes from the band approximant hypothesis. The layer change bound, `w327258`, is [`PerturbationDistanceBound`](../Edition/P/ZeroEstimates/Q/QuantitativeMainBoundComponents.lean#L56-L85) (`P.M71675:50-79`).

Its construction is [`derived_from_shear`](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L114-L115). The assembly applies it to the same band data ([lines 37-38](../Edition/P/ZeroEstimates/F/FieldCriterionFromMainHypotheses.lean#L37-L38)).

The reduction has two steps. The [profile estimate from band approximants](../Edition/P/ZeroEstimates/B/BandApproximationPerturbationTransfer.lean#L45) turns the band hypothesis into [`ProfilePerturbationBound`](../Edition/P/ZeroEstimates/P/ProfilePerturbationData.lean#L81-L97). That bound is used here by statement only.

[`perturbation_bound_of_aux_hypothesis`](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L20-L25) then takes the exponent $c$ from the auxiliary bound unchanged. The two layers at the changed index satisfy $f_{\rm low}\le f_{\rm up}\le f_{\rm low}+1$ at every cell, with equality off $[l,l+L_w)$ ([lines 31-36](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L31-L36)).

Write $a_{\rm low},a_{\rm up}$ for the corresponding step functions. At each $(m,\mu)$ they satisfy $a_{\rm up}(m+1,\mu)\le a_{\rm low}(m,\mu)\le a_{\rm up}(m,\mu)$ ([lines 53-63](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L53-L63)).

Where the two step functions differ at $(m,\mu)$, $\mu$ lies between $\beta e^{\min(l,K)\eta}$ and $\beta e^{\min(l+L_w,K)\eta}$. There $\beta/T^2\le\beta(a_{\rm up}-a_{\rm low})\le\mu$ ([lines 64-97](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L64-L97)).

The window endpoints satisfy $\beta\le lo\le hi\le\beta T^2$ ([lines 37-45](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L37-L45)). The ratio $hi/lo$ is at most $p(1-1/T)$, from the hypothesis $e^{L_w\eta}\le p(1-1/T)$ ([lines 46-52](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L46-L52)).

At every other automorphism the two layers are equal ([lines 98-103](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L98-L103)).

These facts fill the perturbation data record, with the step functions as layers and $\beta$ as the scale ([lines 104-110](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L104-L110)). The auxiliary bound applied to that record gives the distance bound $\beta/T$ directly ([lines 111-112](../Edition/P/ZeroEstimates/P/PerturbationBoundFromAuxiliaryHypothesis.lean#L111-L112)).

A third predicate also comes from the band approximant hypothesis. The combined height estimate, `w354439`, is [`CombinedHeightEstimate`](../Edition/P/ZeroEstimates/Q/QuantitativeMainBoundComponents.lean#L24-L54) (`P.M71675:18-48`).

Its construction is [`quantitative_estimate_of_height_bound`](../Edition/P/ZeroEstimates/C/CombinedHeightFromIndependentRows.lean#L100-L101). The final assembly applies it to the band data ([line 37](../Edition/P/ZeroEstimates/F/FieldCriterionFromMainHypotheses.lean#L37)).

The exponent is $\max(c_0,12)$. Here $c_0$ comes from the local box estimate applied to the band data and the resulting profile perturbation bound ([lines 102-103](../Edition/P/ZeroEstimates/C/CombinedHeightFromIndependentRows.lean#L102-L103)). That estimate is used here by statement only.

When the index type is empty, the approximant is $0$. The zero approximant has a rational top path. The remaining estimates follow from nonnegativity ([lines 142-159](../Edition/P/ZeroEstimates/C/CombinedHeightFromIndependentRows.lean#L142-L159)).

Otherwise each selected place gets a finite model from the local box estimate. Places outside the selected set get the trivial model ([lines 183-206](../Edition/P/ZeroEstimates/C/CombinedHeightFromIndependentRows.lean#L183-L206)).

The local target subtracts $\beta/(2T)$ from each auxiliary term. The error radius is $10\min({\rm radius},\beta T)\sqrt{kz}$, where $k$ is the number of indices and the minimum is taken separately at each place ([lines 169-182](../Edition/P/ZeroEstimates/C/CombinedHeightFromIndependentRows.lean#L169-L182)).

The $N$ rows are then reindexed. Both the local data and the combined approximant become box sums over those rows ([lines 209-237](../Edition/P/ZeroEstimates/C/CombinedHeightFromIndependentRows.lean#L209-L237)).

A rounded average over the rows gives the approximant $y$. Its error parameters are $\varepsilon\sqrt k$, $2\sqrt T\,k$ and $1/(NT^5)$ ([lines 257-262](../Edition/P/ZeroEstimates/C/CombinedHeightFromIndependentRows.lean#L257-L262)). That averaging result is used here by statement only.

Size bounds and an error absorption step convert the average into the stated bounds. The power $12$ is absorbed by the exponent $\max(c_0,12)$ ([lines 263-300](../Edition/P/ZeroEstimates/C/CombinedHeightFromIndependentRows.lean#L263-L300)).

The band approximant predicate itself, `w416668`, is [`BandApproximantExists`](../Edition/P/ZeroEstimates/A/ApproximationExistenceAndDepthStep.lean#L27-L32) (`P.M09036:22-27`). For each precision exponent $c_1$ it gives one exponent $c$ for all decreasing profiles that are constant on grid bands and bounded by $1$, given a witness at scale $c$ and a modulus in the range $Y^n(\beta T)^c\le q\le \exp T$.

Its construction is [`main_of_constant_bound`](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L90-L94). The final assembly feeds it interval approximants built from the interval profile bound ([lines 32-34](../Edition/P/ZeroEstimates/F/FieldCriterionFromMainHypotheses.lean#L32-L34)). That interval input is used here by statement only.

If the interval input has exponent $C$, the output exponent is $(c_1+3)\cdot8+(c_1+3)C\cdot4+40$ ([lines 90-95](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L90-L95)).

For each grid band $i<K$ and layer $j<n$, [`exists_grid_band_approximant`](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L28-L38) gives an approximant for the band profile glued at layer $j+1$.

It applies the interval input at scale $T^{c_1+3}$ to $(\lambda,\lambda e^\eta]$, where $\lambda=\beta e^{i\eta}$ and $e^\eta<1.09$ ([lines 51-65](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L51-L65), [lines 74-88](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L74-L88)).

The coefficient at $(i,j)$ is the drop $a_j-a_{j+1}$ at the right band endpoint ([lines 161-162](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L161-L162)). A weighted sum over all $Kn$ pairs combines the band approximants with these coefficients ([lines 163-166](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L163-L166)). That summation result is used here by statement only.

The weighted sum of glued profiles equals $a$. This uses the grid decomposition of a band constant decreasing profile ([lines 167-173](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L167-L173)).

The proof then checks the modulus and prime size side conditions ([lines 180-199](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L180-L199)). The [tolerance lemma](../Edition/P/ZeroEstimates/E/EnlargingResidueTolerance.lean#L21-L25) allows a larger residue radius $\tau'=(T^{4c_1+4})^{-1}$ because $\tau=(X^4)^{-1}\le\tau'$. It adds an error term to the first error parameter ([line 200](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L200)).

A final monotonicity step enlarges the size parameters to $T^c$ and $\beta T^c$. It also sets both error parameters to $(T^{c_1})^{-1}$, absorbing the bounds from the parameter chain ([line 118](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L118), [lines 204-231](../Edition/P/ZeroEstimates/F/FromIntervalToBandApproximants.lean#L204-L231)).

The depth step predicate, `w796216`, is [`InductiveDepthStep`](../Edition/P/ZeroEstimates/A/ApproximationExistenceAndDepthStep.lean#L34-L67) (`P.M09036:29-62`).
Its construction is [`quantitative_bound_of_three_estimates`](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L30-L35).
The final assembly applies it to three earlier estimates ([line 35](../Edition/P/ZeroEstimates/F/FieldCriterionFromMainHypotheses.lean#L35)).
Those are the interval profile estimate, the depth one plateau estimate and the parameterized profile estimate.
They are used here by statement only.

Two thresholds come first.
The plateau estimate gives a single layer bound.
All three estimates together give a vanishing weight bound ([lines 32-33](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L32-L33)).
Write $B$ for the larger threshold. It is at least $10$.
The scale parameter choice at $B$ returns exponents $c$ and $c'$.
The predicate then uses $c$ and $(c'+1)B$ as its two exponents ([lines 34-39](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L34-L39)).
That choice is [`exists_admissible_scale_parameters`](../Edition/P/ZeroEstimates/S/ScaleParameterExistence.lean#L16-L29), which uses $B$ as its input `κ` and takes $c=40B+2$ and $c'=10^7B^3$ ([lines 30-34](../Edition/P/ZeroEstimates/S/ScaleParameterExistence.lean#L30-L34)).
Two comparisons drive its proof. The scale conditions give $T^{c'}\le\beta$ and $m\le m^{c'}\le T$, so $m\le\beta T$, and they give $(\beta T)^{c'}\le Y$, so $c'\log(\beta T)\le\ell$ and $\ell\ge200$ ([lines 62-92](../Edition/P/ZeroEstimates/S/ScaleParameterExistence.lean#L62-L92)).
It then sets $S=m^{40B}$, $G=(\beta T)^{2000B}$ and $k=m^{40B^2+40B+4}$, and takes for $h$ the least exponent with $2^h>m^6$, so that $2^h\le2m^6$ ([lines 110-135](../Edition/P/ZeroEstimates/S/ScaleParameterExistence.lean#L110-L135)).
Each regime condition is then a comparison between powers of $m$, $T$, $\beta T$ and $e^{L\eta}\ge m^{c'}$, with every exponent at most $c'$ and every numerical constant absorbed by $m\ge c'\ge10^6$ ([lines 136-236](../Edition/P/ZeroEstimates/S/ScaleParameterExistence.lean#L136-L236)).
The same comparisons give $S^3\le m^{c'}$, $\tau\le S^{-20}$ and $e\le m^{-30}$ ([lines 237-253](../Edition/P/ZeroEstimates/S/ScaleParameterExistence.lean#L237-L253)), and the two admissible modulus conditions ([lines 254-266](../Edition/P/ZeroEstimates/S/ScaleParameterExistence.lean#L254-L266)).

At admissible parameters the scale choice supplies the height, the level count and the scale values ([lines 60-61](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L60-L61)).
A mollified height bound then gives the layer indices for each profile ([lines 93-96](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L93-L96)).
That bound is [`mollified_height_bound`](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L22-L41).
Its proof uses the grid $\beta'e^{sh_0}$ with $\beta'=j_0/2$ and step $h_0=m^{-40}$, and the grid indices $j_2$ and $j_3$ just below $M$ and $a$ ([lines 42-70](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L42-L70)).
The cutoff $\phi$ takes values strictly between $0$ and $1$ only in a window around $j_2$ and a window around $j_3$, each of logarithmic half-width at most $1/20+h_0$ by [the radius estimate](../Edition/P/ZeroEstimates/M/MollifiedLogWindowLevelSets.lean#L21-L26) ([lines 159-178](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L159-L178)).
Since $M\ge8j_0$ and $a\ge8M$, $\log(M/\beta')\ge15/16$ and $\log(a/M)\ge7/8$, so the two windows are disjoint even after allowing one grid step $h_0\le 1/40000$ for rounding ([lines 71-99](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L71-L99)).
For each $\alpha<A$ the set where $A\phi\ge\alpha+1$ is then an interval $[u_\alpha,v_\alpha)$, with $u_\alpha$ within a factor $10/9$ of $M$ and $v_\alpha$ within a factor $10/9$ of $a$ ([lines 100-146](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L100-L146)).
The layer indices are the grid indices of $g$ at these endpoints, $i_\alpha=\lceil\log(u_\alpha/\beta)/\eta\rceil$ and $t_\alpha=\lceil\log(v_\alpha/\beta)/\eta\rceil$. This puts $\beta e^{i_\alpha\eta}$ between $0.8M$ and $1.3Me^\eta$, and $\beta e^{t_\alpha\eta}$ between $0.8a$ and $1.3ae^\eta$ ([lines 147-193](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L147-L193)).
The first integral bounds the squared difference between the ramp $\min(1,\max(A\phi-\alpha,0))$ and the band indicator. They agree outside the two windows and the rounding intervals of width at most $\eta$ on the log scale ([lines 194-196](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L194-L196)).
For the second estimate, $\phi$ vanishes outside $(0,2a)$ and each $v_\alpha$ is at most its rounded grid endpoint. This bounds $A\int_0^\infty\phi$ by the sum of the upper grid endpoints plus $2a$ ([lines 197-203](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L197-L203)).
The third estimate uses a different cutoff $\psi$ for the window from $0$ to $j_2$ and the reversed layer $A-1-\alpha$. Above $j_0$ and before the window around $j_3$, $\psi=1-\phi$. From that window onward $\psi=0$ and all the lower grid endpoints have already been passed ([lines 204-222](../Edition/P/ZeroEstimates/R/RadialMollifierGridScaleEstimate.lean#L204-L222)).

Write $A=2^h$ for the number of levels in each direction.
The profile family is indexed by pairs from a set of size $A$, so it has $k=A^2$ members.
Each member takes its scale $r_\alpha$ from its top layer index.
Its tower comes from the tiling construction.
Its profile $F_\alpha$ comes from the depth ratio construction.
The shared shift is the scaled density at $m$ ([lines 98-108](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L98-L108)).
The tiling and depth ratio estimates are used here by statement only.

The quartic lower bound uses the profiles $F_\alpha$, and the upper bound uses the tower depths. Both are proved one first coordinate at a time.
For each fixed first coordinate, summing over the second gives the quartic term.
The error is at most $200A$ on each side.
Since $200\le\ell^c$, those errors fit inside the stated $k\ell^c$ allowance ([lines 160-205](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L160-L205)).
The same summing gives the count bound $\sum r_\alpha n_\alpha\le4R\kappa+k\ell^c$ ([lines 206-230](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L206-L230)).
Here $R=\sum_\alpha r_\alpha$ and $\kappa$ is the shared shift.

The two simultaneous bounds close the proof.
The first family of weights goes through the single layer bound.
Its moduli are first checked admissible and large enough ([lines 231-267](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L231-L267)).
The second family goes through the vanishing weight bound ([lines 268-279](../Edition/P/ZeroEstimates/I/InductiveDepthStepAssembly.lean#L268-L279)).
Both end with the stated range and error $(m^2)^{-1}$.
The error terms from the two thresholds are absorbed by $\ell^c$.

With exactly these hypotheses, there exist $c,c',b,h\in\mathbb N$ with $c\ge1$ and $C\in\mathbb R$ such that for **every** $w,m,q$, record `P : w022612 w c c' w879939 cH m q₀` (`P.M56340:20-21`) and $\sigma\in\Gamma$,

$$
\sum_{p\le\lfloor Z\rfloor,\ p\ {\rm prime}} a_\sigma(p)\log p\,
  \underbrace{\left(\frac{F(m^2/p)}{m^2}-\frac{F(Vm^2/p)}{Vm^2}\right)}_{f_p}
\le \frac4d\log q+C\frac{\ell^{2c+8}}m .
$$

Here $l$ is the record's `Lp` and $\ell$ is a real number. The proof takes **$C=10^7(c+b+1)^2$** (`P.M56340:22-34`). The admissibility conditions are all the fields in `P.M14558:22-99`, including `P.M24752:12-22`, `P.M24752:46-70` and `P.M44901:37-40` through the scale predicates. The construction above is one way to satisfy them.

<details>
<summary>Which inequalities must an arbitrary parameter record satisfy?</summary>

Use the notation above for the two scales, grid, auxiliary set, product and moduli. Here $T,T',\ell,\beta,\eta$ are the supplied reals, $K,l$ are naturals and $N^*=N^*_{2m}$. The two scales agree except in length. The auxiliary set consists of primes in $(Z,4Z]$ not dividing the discriminant. The product formula for $N_i^*$ and positivity hold for **all** $i$. For $i\le2m$ require the dyadic lower bound above, $e_i\le e_{2m}$ and
$\log(m_0 2^{e_i}\lceil T^b\rceil)\le(i+1)\log q/d+(2b+3)\ell$.
Full monotonicity of the exponents is a feature of the construction (`P.M14558:22-52`).

* `P.M14558:53-67` requires $c'\le m$, $2\le\ell\le m$, $\lambda,\log Y\le\ell$, $\ell^c\le m$, $Y\le4\,\mathrm{lo}$ and the scale predicate at $c'$. Also $\eta\le m^{-c'}$, $m^{c'}\le V,T$, $4a\le\beta e^{K\eta}$ with $a=m^{c+2}\beta V$, $Y^{2m}(\beta T)^{c'}\le N^*$, $\log N^*\le m\ell^2$ and $N_i^*\ge\max(Y(\beta T)^{c'},e^{\ell^c})$ for $i\le2m$.
* `P.M14558:68-80` imposes the scale predicate at $b$, $1/T\le\eta$, $q\in\mathcal Q$, $q\le T$, $K\le2l$, both stated bounds comparing $V$ with $q$, $(4Z)^d\le T$, $Y^{2m}(\beta T)^{b(2m+2)}\le N_0$, $dm\ell^2\le T$ and $m^{c'b}\le\beta$.
* `P.M14558:81-99` requires $2m^{c'}a(\log N^*+\ell^c)\le G$, $ca/m,2a\le\beta T$, $T\le T'$, $1/T'\le e$, the predicate `w819806` at $(h,T')$, $(\beta T')^h\le G$, $1/\beta\le\tau\le(T')^{-h}$, $Y^{2m}(\beta T')^h\le N^*$ and $Y(\beta T')^h\le N_i^*$ for $i\le2m$. Finally $\log q\le l\eta+7/m$, $\eta\le1/m$, $\log T,\log(\beta T)\le\ell$, $V\ge2$ and $32cm\le Z$.

In `P.M44901:37-40` the scale predicate `w451918` at $j$ adds $e\le T^{-j}$ and $\beta^{-1}\le\tau$ to `w819806` at $(j,T)$. At $(j,S)$ the latter requires $K,e^{K\eta}\le S$, $S^j\le\beta$, $(\beta S)^j\le\mathrm{lo},\Lambda$, integral $\mathrm{lo}$, $Y\le2\,\mathrm{lo}$, $\lambda^{10}\le S$ and the support and ideal conditions above with $Y_0=\mathrm{lo}$ and $\zeta=S^{-j}$ (`P.M24752:66-70`, `P.M04735:58-73`). Each scale of length $n_{\rm sc}\ge1$ has support in $[\mathrm{lo},Y]$, $n_{\rm sc}\log Y\le T$, $100\le T\le G$, $0<e\le1/T$, $0<\tau\le(e/T)^4$, $(G/e)^{20}\le\Lambda$. The grid has $\beta>0$ and $0<\eta\le1/50$.

</details>

#### Why the coefficient is four

**1. Choose the profiles.** Write $x_i=\beta e^{i\eta}$, $j_0=\beta V$, $w_0=j_0m^c$, $M=mw_0$, $a=mM$ and $u_0=\ell^c$.
`P.M56340:31-64` uses `P.M09036:40-54` to obtain $0<k\le m^{c'}$, $m/u_0\le\kappa\le m$, $1/2\le r_\alpha\le2$ and indices $l\le i_\alpha\le j_\alpha\le K$ with $H_\alpha=x_{i_\alpha}\in[M/c,cM]$ and $x_{j_\alpha}=r_\alpha a$.
Each integer sequence $t_{\alpha,i}$ decreases weakly from $n_\alpha\le2m$, is constant for $i<l$, is $1$ on $[i_\alpha,j_\alpha)$ and vanishes from $j_\alpha$ on. Its real step function $t_\alpha$ uses $n_\alpha$ up to $\beta$ and $t_{\alpha,i}$ on $(x_i,x_{i+1}]$ for $i<K$, then zero (`P.M24752:72-89`).

For $\mu\ge j_0$ the measurable $F_\alpha$ lies between zero and $\min(m,cM/\mu)$. As $\mu$ increases it can rise by at most $10$, $\mu F_\alpha(\mu)$ is nondecreasing, and $F_\alpha\le t_\alpha$ up to $r_\alpha a$. Write $R=\sum r_\alpha$ and $\varphi(y)=(1-\max(1-y,0)^4)/y$. For $\mu\ge2j_0$,

$$
R\kappa\varphi(\mu/w_0)-ku_0\le\sum_\alpha r_\alpha F_\alpha(r_\alpha\mu),\qquad
\sum_\alpha r_\alpha t_\alpha(r_\alpha\mu)\le R\kappa\varphi(\mu/w_0)+ku_0.
$$

Crucially $\sum r_\alpha n_\alpha\le4R\kappa+ku_0$. This is where the leading $4$ enters the final budget.

**2. Price the two families separately.** `P.M24888:227-233` upgrades the first hypothesis to maps at scale $T'$. On cells $i<K$ use
$A_{\alpha,i}=\mathbf{1}_{[i_\alpha,j_\alpha)}(i)$ and
$B_{\alpha,i}=\mathbf{1}_{i<i_\alpha}(t_{\alpha,i}-t_{\alpha,i+l})$
(`P.M60849:11-21`). Use the identity at modulus $N^*_{n_\alpha}$ and $\sigma$ at $N^*_{2m}$ respectively. The code subtracts one from each positive $N_i^*$ because the first modulus argument is written as a successor (`P.M56340:65-103`).

For jointly uniform finite-coordinate inputs (`P.M27058:13-18`, `P.M27058:25-29`), both families admit approximations within $m^{-2}\sqrt{k}$, with range parameter $m^{c'}$ and respective height bounds

$$
D_A=\sum_\alpha r_\alpha a\log N^*_{n_\alpha}+kau_0,\qquad D_B=kmMu_0.
$$

The approximant has finitely many admissible steps, mean zero, top step at minus the range parameter and bottom above the range. Its height is the negative integral of the step degrees normalised by $d$. The modified height subtracts the local pairings weighted by $\log p/d$ (`P.M30483:55-57`, `P.M73159:71-75`, `P.M47483:13-14`, `P.M51880:20-28`, `P.M51880:35-41`).

**3. Compare both bounds on the same prime interval.** For $32cm\le p\le Z$, evaluate
$\Delta_\alpha(\mu)=\mu\max(F_\alpha(\max(\mu,j_0))-t_\alpha(V\mu),0)$
at $\mu=r_\alpha a/p$. Call the result $s_\alpha$ if it is at least $\beta/T$, and put $s_\alpha=0$ otherwise. Then $0\le s_\alpha\le\min(2ma/p,cM)$ (`P.M06867:10`, `P.M56340:104-177`).
Here $16r_\alpha a\le pH_\alpha$, $p>\lambda$ and $p^d\le T$. The auxiliary primes are disjoint from this interval. `P.M56340:178-247` also checks both height bounds against $G$.

For a cell sequence $U$ put
$J(U,H,s,p)=\sum_{i<K,\ x_i\ge3H/p}\eta\min(U_i x_i,s)$ (`P.M52190:17-19`, both cell weights are $1$). The common quantity is

$$
B_p=\sum_\alpha\big[J(A_\alpha,r_\alpha a,s_\alpha,p)
 +J(B_\alpha,H_\alpha,s_\alpha,p)-s_\alpha\log p\big].
$$

Integrating $\Delta_\alpha(\mu)/\mu$ up to $r_\alpha a/p$ gives a lower bound on the integral sum from the profile inequalities and an upper bound from the two cell sums (`P.M06867:196-205`, `P.M35480:199-209`). Applying `P.M72782:35-62` to the singleton $\{p\}$ and multiplying by the nonnegative Frobenius weight gives the lower comparison with loss

$$
E_p=\sum_\alpha\left(\frac{4n_\alpha H_\alpha}p+
 \frac\beta T\log\frac{r_\alpha a}\beta+4\eta s_\alpha K\eta\right)
 +k(2u_0+100)a/p.
$$

Write $\langle f\rangle=\sum_{32cm\le p\le Z}a_\sigma(p)\log p\, f_p$ over primes. Put $z=dm\ell^2$, $J_0=10^4\lambda^2m^{-2}\sqrt z$. The arithmetic comparison (`P.M77734:50-92`) sums over residue maps satisfying $\iota(\sigma x)=\iota(x)^p$. Grouping those pairs by $p$ converts $\log p/d$ into $a_\sigma(p)\log p$ (`P.M45037:66-76`, `P.M19006:78-84`). Together `P.M56340:248-283` and `P.M56340:284-339` give

$$
\begin{aligned}
R\kappa a\langle f\rangle-\langle E\rangle
 &\le\langle B\rangle\\
 &\le D_A+D_B-(1-\eta)\log N_0\sum_\alpha(r_\alpha a-H_\alpha)\\
 &\quad+\langle H'\rangle+k(2aJ_0\log N_0+2a+10\beta),\\
H'_p&=\sum_\alpha\left(3\beta/T+2maJ_0/p+3\eta s_\alpha+2bm\ell H_\alpha/p\right).
\end{aligned}
$$

**4. Cancel the large modulus.** Insert the bound for $\log N_i^*$. The subtraction leaves only
$[\eta Ra+(1-\eta)\sum H_\alpha]\log N_0$
from the $\log N_0$ part of $D_A$. The term $a(\log q/d)\sum r_\alpha n_\alpha$ gives the main term after division by $R\kappa a$. Use $\langle1\rangle\le2T$, $\langle1/p\rangle\le2\ell+2$ (`P.M24572:107-110`, `P.M56340:340-359`). `P.M08527:67-77` and `P.M08527:317-351` bound the remaining error on this interval by $2u_0 P/m$ with $P\le2\cdot10^5(c+b+1)^2u_0\ell^6$. Restoring the smaller primes costs at most $64c(4+2\log m)/m\le200c\ell/m$ (`P.M19006:17-24`, `P.M74274:23-25`). This gives the stated $C$ in `P.M56340:360-372`.

With $m=\lceil\sqrt x\rceil$ and $B$ replaced by $\lceil B\rceil_+$, `P.M62381:85-111` places $Vm^2$ in $[qx(1-x^{-\delta}),qx]$. Moving the first endpoint back to $x$ and absorbing the logarithms gives the error constant $|C||D|^{2c+8}+24(8\lceil B\rceil_++10)$ before removing the cutoff (`P.M62381:112-178`). This step needs $\delta<1/2$.

## Passage 2. Why a one-sided bound gives weighted absolute integrability

`w409637` in `P.M42408:39-44` works for **any nonempty finite type** $\Gamma$, now of cardinality $n$. It uses no group law. Assume the following.

* $a_c:\mathbb N\to\mathbb R$ are nonnegative and $\sum_c a_c(p)\le1$ for **all naturals** $p$. The primes where this sum differs from $1$ form a finite set $E$ (`P.M29208:18-20`).
* $\mathcal Q\subseteq\mathbb N$ has the reciprocal sum property above. For each real $A>0$ some real $B$ and $\rho>0$ give $\sum_{q\in\mathcal Q,\ x^A\le q\le x^B}1/q\ge\rho$ eventually. No primality of $q$ is required here (`P.M29208:23-25`).
* $0<\delta\le1/2$ and the finite-set estimate `w238839` holds with its stated quantifiers (`P.M29208:27-32`).

For $a:\mathbb N\to\mathbb R$ and $\alpha\in\mathbb R$ write

$$
\begin{aligned}
D_{a,\alpha}(t)&=\int_0^t\left(e^{-v}\sum_{p\le e^v,\ p\ {\rm prime}}
       a(p)\log p\,\log(e^v/p)-\alpha\right)dv,\\
T_{a,\alpha}(t)&=\int_0^\infty(12e^{-u}-24e^{-2u}+12e^{-3u})D_{a,\alpha}(t+u)\,du .
\end{aligned}
$$

The shift is forward (`P.M29208:64-71`, `P.M30865:11-12`). Set $S_c=T_{a_c,1/n}$ and $U_0=T_{1,1}$ (`P.M12242:11-19`, `P.M40988:30-31`). For each $c$ there is **one real** $\ell_c$ such that for every real $\sigma<\delta$,

$$
\int_0^\infty |S_c(t)-\ell_c|e^{\sigma t}\,dt<\infty .
$$

All integrability statements use Lebesgue measure on $(0,\infty)$. The norm here is real absolute value.

### The missing weight occurs twice

Put $b(p)=1-\sum_c a_c(p)$ on primes and zero elsewhere, and $M_E=\sum_{p\in E}\log p$.

**In the prime sum.** `P.M63332:13-26` extracts a $q$ from the positive reciprocal sum for the $A$ supplied by the estimate. For $x\ge2$ sufficiently large, $q\ge x^A\ge x$. Choose $x'=qx$ **before** choosing the finite prime set. For $p\in E$ eventually $p\le x$. The kernel difference $B_p(x,x')=F(x/p)/x-F(x'/p)/x'$ is nonnegative (`P.M16688:115-117`) and for such $p$ is at most
$(25/12+\log x)/x\le(49/12)x^{-\delta}$
(`P.M63332:28-62`). Indeed $F(y)=4y-3y^2+4y^3/3-y^4/4$ on $[0,1]$ and $F(y)=25/12+\log y$ for $y\ge1$ (`P.M10533:36-37`, `P.M10533:58-59`). Lean gives the integrand value zero at $0$ by division by zero, which does not affect the integral.

Summing the $n$ estimates and adding back $b$ proves `w598519` (`P.M40988:18-22`, `P.M63332:64-138`). For some constant $C_*=nC+49M_E/12$, eventually in $x$ there exists $x'\ge2x$ such that for **every** finite set $S$ of primes,

$$
\sum_{p\in S}\log p\,B_p(x,x')\le4\log(x'/x)+C_*x^{-\delta}.
$$

**In the smoothed functions.** `P.M42408:52-77` sets $E_0=T_{b,0}$. Linearity over the index type with one extra element for $b$ gives $\sum_c S_c(t)=U_0(t)-E_0(t)$ for $t\ge0$, since the centering constants sum to $1$ (`P.M45845:46-67`). For $0\le a,\alpha\le1$ pointwise and $1\le x\le x'$, `P.M23175:137-193` proves exactly

$$
T_{a,\alpha}(\log x')-T_{a,\alpha}(\log x)
 =\sum_p a(p)\log p\,B_p(x,x')-4\alpha\log(x'/x).
$$

The difference of the two kernels $4\max(1-e^{T-v},0)^3$ vanishes for $v\le\log x$ when $T=\log x,\log x'$ (`P.M03828:11-12`). The error constant in the weaker version `P.M20616:28-36` is actually chosen to be zero. Taking $x=1$, $x'=e^t$ gives

$$
m_E=E_0(0)+\sum_{p\in E}b(p)\log p\,F(1/p),\qquad
E_0(t)-m_E=-e^{-t}\sum_{p\in E}b(p)\log p\,F(e^t/p).
$$

Thus $|E_0(t)-m_E|\le5M_Ete^{-t}$ for $t\ge1$ since $|F(e^t/p)|\le4+t$ (`P.M20616:51-101`). The initial value $E_0(0)$ matters because smoothing looks ahead.

### Why one endpoint suffices for the unweighted estimate

**1. Find the limit independently.** In `P.M97673:15-39` the extra hypotheses are functions $h,R:\mathbb C\to\mathbb C$ with $h$ analytic on $\Re w>1/2$, $R$ analytic at $1$, and

$$
-\zeta'(w)/\zeta(w)=1/(w-1)+R(w)
\quad\text{in a punctured neighbourhood of }1,\qquad
\sum_p(\log p)p^{-w}=-\zeta'(w)/\zeta(w)-h(w)
\quad(\Re w>1).
$$

`P.M69285:11-14` and `P.M69285:106-118` use the L-series of the von Mangoldt function minus its prime part for $h$. `P.M69285:127-144` takes $R=-Z'/Z$ for $Z(w)=(w-1)\zeta(w)$ updated to $Z(1)=1$.

Set $Q(w)=-\zeta'(w)/\zeta(w)-1/(w-1)-h(w)$ off $1$, $Q(1)=R(1)-h(1)$ and
$A(s)=(Q(1+s)-s-2)/(1+s)^2$ (`P.M76666:14-18`).
With $\widehat D(s)=\int_0^\infty D_{1,1}(t)e^{-st}\,dt$, `P.M19752:15-20` gives $\widehat D(s)=A(s)/s$ on $\Re s>0$.
`P.M58427:17-75` proves $A(0)$ real and uses the continuous extension of the transform of $D_{1,1}-c_0$ to $\Re s\ge0$, where $c_0=\Re A(0)$. The Lipschitz limit lemma (`P.M99335:11-16`) gives $D_{1,1}\to c_0$. The smoothing kernel has mass $12-24/2+12/3=4$, hence $U_0\to4c_0$ (`P.M30865:50-64`).

The Lipschitz limit lemma is [`tendsto_zero_of_laplace_continuousOn`](../Edition/P/ZeroEstimates/L/LipschitzLaplaceTransformVanishing.lean#L17-L22) (`P.M99335:11-16`).
A real function $G$, Lipschitz on $[0,\infty)$ with constant $L$, tends to $0$ when its Laplace transform on $\Re s>0$ extends continuously to $\Re s\ge0$.
Here $G=D_{1,1}-c_0$.
Its proof (`P.M99335:17-65`) is a scaling argument.
Write $M$ for `kernelAbsoluteFirstMoment`, the integral of $|u|$ against the norm of the inverse bump kernel ([`P.M65040 13`](../Edition/P/ZeroEstimates/L/LaplaceBoundaryConvolutionBound.lean#L18)).
The key claim is that for every $c>0$ and $\varepsilon>0$, eventually $|G(T)|\le LcM+\varepsilon$ (`P.M99335:17-18`).
Rescaling to $t\mapsto G(ct)$ multiplies the Lipschitz constant by $c$ (`P.M99335:20-27`).
The rescaled transform $c^{-1}F(s/c)$ stays continuous on the closed half-plane (`P.M99335:28-31`), and the substitution $v=ct$ in the integral, through `integral_comp_mul_left_Ioi`, identifies it as the Laplace transform of the rescaled function (`P.M99335:32-49`).
The cited bound `eventually_abs_le_kernel_moment_add` ([`P.M65040 134–138`](../Edition/P/ZeroEstimates/L/LaplaceBoundaryConvolutionBound.lean#L139-L143)) then gives $|G(ct)|\le LcM+\varepsilon$ eventually, and $t=T/c$ turns this into the key claim (`P.M99335:50-54`).
For the limit, take $c=\varepsilon/(4(LM+1))$ and apply the key claim with $\varepsilon/4$ in place of $\varepsilon$.
Since $LM/(LM+1)\le1$, the term $LcM$ is at most $\varepsilon/4$, so $|G(T)|\le\varepsilon/2$ eventually (`P.M99335:55-65`).
The proof of `eventually_abs_le_kernel_moment_add` (`P.M65040:134-149`) splits $G(T)$ into a convolution term and an error term.
The error bound is [`norm_sub_convolution_le`](../Edition/P/ZeroEstimates/L/LaplaceBoundaryConvolutionBound.lean#L51-L93) (`P.M65040:46-88`).
Since the inverse bump kernel has integral $1$, the constant $G(T)$ is its own convolution against the kernel.
Subtracting the convolution of the damped extension of $G$ at damping parameter $0$ leaves an integrand with factor $G(T)-G(T-u)$ for $u<T$.
The Lipschitz condition bounds that factor by $L|u|$, which integrates to $LM$.
For $u\ge T$ the damped extension is $0$, and $|G(T)|\le |G(0)|+LT$ bounds the integrand’s scalar factor on the kernel tail $\int_T^\infty \lVert\text{kernel}\rVert\,du$.
That tail term tends to $0$ even after multiplication by $|G(0)|+LT$ ([`affine_mul_kernel_tail_tendsto_zero`](../Edition/P/ZeroEstimates/L/LaplaceBoundaryConvolutionBound.lean#L95-L137), `P.M65040:90-132`).
For $T\ge1$, $T$ times the tail is at most the tail of the first-moment integral $\int_T^\infty |u|\,\lVert\text{kernel}\rVert\,du$, and dominated convergence sends that tail to $0$.
The convolution term itself is identified with a boundary Fourier integral of the bump times $F$ on the imaginary axis, and its norm tends to $0$ as $T\to\infty$.

The identification is [`conv_damped_eq_boundary_fourier`](../Edition/P/ZeroEstimates/B/BoundaryLaplaceFourierConvolutionLimit.lean#L116-L126) (`P.M56053`). At positive damping $\sigma$, the formula `damped_convolution_eq_laplace_integral` writes the convolution as the Fourier integral of the bump times $F(\sigma+2\pi i\xi)$. Both sides then pass to $\sigma\to0^+$. Uniqueness of limits gives the equality at $\sigma=0$.

The formula is [`damped_convolution_eq_laplace_integral`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L56-L62) (`P.M30461`). Its inputs are the Lipschitz bound on $G$ over $[0,\infty)$, the identity $F(s)=\int_0^\infty G(t)e^{-st}\,dt$ for $\Re s>0$, and $\sigma>0$.

First the kernel is written as a Fourier integral. It equals $\int e^{2\pi iu\xi}\,\text{bump}(\xi)\,d\xi$ ([`inverseBumpKernel_eq_integral`](../Edition/P/ZeroEstimates/S/SmoothBumpInverseFourierKernel.lean#L45-L48)). That step unfolds the kernel definition through `Real.fourierInv_eq'`.

The convolution is then a double integral over $u$ and $\xi$. The library result `integral_integral_swap` exchanges the order of integration ([`P.M30461`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L63-L65)).

The swap needs the damped extension to be integrable. That holds at $\sigma>0$ ([`integrable_damped_positive_extension`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L50-L54)). For $t>0$ the norm of the extension is $|G(t)|e^{-\sigma t}$.

The Lipschitz bound gives $|G(t)|\le |G(0)|+Lt$ ([`abs_le_of_lipschitz_on_nonneg`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L18-L23)). The majorant $(|G(0)|+Lt)e^{-\sigma t}$ is integrable on $(0,\infty)$. The proof uses `exp_neg_integrableOn_Ioi` and `integrableOn_rpow_mul_exp_neg_mul_rpow` ([`integrable_on_laplace_integrand`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L25-L45)).

Product integrability follows from integrability of the damped extension and Schwartz integrability of the bump. Measurability comes from the extension in the first variable and continuity of the Fourier factor in both variables. The oscillatory factor has norm $1$, so it does not change the norm of the integrand ([`P.M30461`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L95-L108)).

With $\xi$ fixed, the substitution $t=T-u$ moves the convolution variable. Lean records that step as `integral_sub_left_eq_self` ([`P.M30461`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L68-L76)).

For $t>0$ the exponents combine as $e^{-\sigma t}e^{2\pi i(T-t)\xi}=e^{2\pi iT\xi}e^{-(\sigma+2\pi i\xi)t}$. For $t\le0$ the damped extension is $0$ ([`P.M30461`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L77-L92)).

The inner integral is therefore $\text{bump}(\xi)e^{2\pi iT\xi}\int_0^\infty G(t)e^{-(\sigma+2\pi i\xi)t}\,dt$. The real part of $\sigma+2\pi i\xi$ is $\sigma$, which is positive. Thus the Laplace identity replaces the integral over $t>0$ by $F(\sigma+2\pi i\xi)$. The full integrand in $\xi$ is $\text{bump}(\xi)e^{2\pi iT\xi}F(\sigma+2\pi i\xi)$ ([`P.M30461`](../Edition/P/ZeroEstimates/D/DampedHalfLineConvolutionFormula.lean#L93-L94)).

The convolution side uses dominated convergence ([`tendsto_conv_dampedIndicator_zero`](../Edition/P/ZeroEstimates/B/BoundaryLaplaceFourierConvolutionLimit.lean#L46-L67)). Its dominator is $(|G(0)|+L|T|+L|u|)\lVert\text{kernel}(u)\rVert$. That dominator is integrable from the kernel facts. Pointwise convergence is continuity of the damped extension in $\sigma$.

The Fourier side also uses dominated convergence ([`tendsto_bump_fourier_laplace_zero`](../Edition/P/ZeroEstimates/B/BoundaryLaplaceFourierConvolutionLimit.lean#L69-L114)). The bump has compact support. So $F$ only needs a bound on the compact set of points $\sigma+2\pi i\xi$ with $0\le\sigma\le1$ and $\xi$ in the closure of the nonzero set of the bump (`tsupport`). Continuity of $F$ on the closed half-plane gives the bound.

The dominator is a constant multiple of $\lVert\text{bump}\rVert$, integrable since the bump is Schwartz. Pointwise convergence is continuity of $F$ at $2\pi i\xi$ from inside the half-plane.

The limit in $T$ is [`tendsto_bump_fourier_atTop_zero`](../Edition/P/ZeroEstimates/B/BoundaryLaplaceFourierConvolutionLimit.lean#L128-L140). It is the Riemann-Lebesgue lemma in the form `Real.tendsto_integral_exp_smul_cocompact`, applied to $\xi\mapsto\text{bump}(\xi)F(2\pi i\xi)$. Composing with $T\mapsto -T$ sends $T\to\infty$ into the cocompact filter, the filter of complements of compact sets. A short rewriting step matches the Fourier character with the factor $e^{2\pi iT\xi}$.

So eventually the convolution and the tail term are each below $\varepsilon/2$, and the triangle inequality gives $|G(T)|\le LM+\varepsilon$.
The kernel facts used here (integrability, integral $1$, first-moment integrability) come from one construction in `P.M63315`.
The bump `complexBump` is a smooth compactly supported function with value $1$ at $0$ ([`complexBump`](../Edition/P/ZeroEstimates/S/SmoothBumpInverseFourierKernel.lean#L17-L30)).
Compact support and smoothness make it a Schwartz function. The bump and every derivative decay faster than any inverse power of $|u|$ ([`bumpSchwartz`](../Edition/P/ZeroEstimates/S/SmoothBumpInverseFourierKernel.lean#L32-L33)).
The kernel `inverseBumpKernel` is its inverse Fourier transform, and it agrees with the inverse transform of the Schwartz function ([`inverseBumpKernel_eq_coe`](../Edition/P/ZeroEstimates/S/SmoothBumpInverseFourierKernel.lean#L35-L43)).
Schwartz functions are integrable, and multiplying by $|u|$ keeps integrability.
Those two facts give `inverseBumpKernel_integrable` and `abs_mul_norm_kernel_integrable` ([`P.M63315`](../Edition/P/ZeroEstimates/S/SmoothBumpInverseFourierKernel.lean#L50-L57)).
The integral is $1$ by Fourier inversion at $0$.
Taking the Fourier transform of the inverse transform returns the bump, whose value at $0$ is $1$ ([`integral_inverseBumpKernel_eq_one`](../Edition/P/ZeroEstimates/S/SmoothBumpInverseFourierKernel.lean#L59-L64)).

**2. Force an eventual sign.** Take $x=e^t$. For the chosen $x'$ set $t'=\log x'\ge t+\log2$. The integral identity in `P.M77103:58-62` and the estimate through prime cutoff $N$ leave an error $12\log(4)x'/N$. Holding $x'$ fixed and sending $N\to\infty$ cancels $4(t'-t)$ and gives $U_0(t')-U_0(t)\le C_*e^{-\delta t}$ (`P.M47327:11-17`, `P.M47327:100-135`). No upper bound on the jump is needed. The $k$th iterate is at least $t+k\log2$, so telescoping to the known limit gives
$4c_0-U_0(t)\le C'e^{-\delta t}$ eventually, with $C'=\max(C_*,0)/(1-2^{-\delta})$ (`P.M01728:11-75`).
Consequently $f(t)=U_0(t)-4c_0+C'e^{-\delta t}$ is eventually nonnegative.

**3. Continue along the real axis.** Put $(a_1,a_2,a_3)=(12,-24,12)$, $M(s)=\sum_{j=1}^3 a_j/(j-s)$ and $P(s)=\sum_{j=1}^3 a_j\widehat D(j)/(j-s)$. For $0<\Re s<1$, `P.M30865:66-71` and `P.M97673:40-93` give

$$
\widehat f(s)=M(s)\,\operatorname{dslope}(A,0)(s)
 +c_0\,\frac{4(s^2-6s+11)}{(1-s)(2-s)(3-s)}-P(s)+\frac{C'}{s+\delta}.
$$

The divided difference is $(A(s)-A(0))/s$ with value $A'(0)$ at zero. The rational factor multiplying $c_0$ is $(M(s)-4)/s$ after cancellation. `P.M97673:94-116` needs analyticity at **real points** $-\delta<\sigma<1$. Here $\sigma>-1/2$ and $\zeta(1+\sigma)\ne0$ by `P.M99974:18-24` and `P.M47825:174-175`, with the pole separately removed in $Q$. This step assumes no zero-free complex strip.

**4. Convert the sign to integrability.** `w401512` in `P.M97673:117-125` applies `P.M24095:39-94` with endpoints $-\delta,0,1$. If convergence failed at some $\sigma>-\delta$, the infimum $s_*$ of real convergence parameters would lie in $[\sigma,0]$. In an analytic ball of radius $\rho$ about $s_*$, expand at $a=s_*+\rho/4$ and evaluate at $a-r$ with $r=3\rho/8$. The Taylor terms are the integrals of $(rt)^nf(t)e^{-at}/n!$. Eventual nonnegativity allows summation on the tail, giving integrability at $a-r<s_*$, a contradiction (`P.M24095:95-176`, `P.M86562:11-16`).
This proves precisely $\exists c_0,C'\in\mathbb R,\ \forall\sigma>-\delta,\ f(t)e^{-\sigma t}\in L^1(0,\infty)$ under the extra hypotheses and `w598519`. `w583970` in `P.M97673:127-147` supplies $h,R$, substitutes $-\sigma$, subtracts $C'e^{(\sigma-\delta)t}$ and takes absolute values. Thus $|U_0-4c_0|e^{\sigma t}$ is integrable for every $\sigma<\delta$.

### Return to one component

1. `P.M42408:17-26` gives Lipschitz bounds via `P.M30865:33-48`. For $U_0$ use the weighted integral $I$ at $\delta/2$. If $y=|U_0(t)-4c_0|$ and $L$ is a Lipschitz constant, then the error stays at least $y/2$ for the next $y/(2(L+1))$ units. Thus $y\le C_0e^{-\delta t/4}$ with $C_0=\sqrt{4(L+1)I}$ (`P.M54108:12-28`). The total differs from $4c_0-m_E$ by at most $C_2e^{-\delta t/4}$ for $t\ge1$, with $C_2=|C_0|+5M_E/(1-\delta/4)$ (`P.M42408:78-94`).
2. `P.M58880:13-28` and `P.M58880:48-80` give an upper bound $Ce^{-\delta t}$ for each increment over $\log q$ in the allowed range. Subtract the other increments from the total increment. The two endpoint errors of the total give a two-sided bound $(n|C|+2|C_2|)e^{-\delta t/4}$ (`P.M42408:95-145`).
3. The full reciprocal sum hypothesis now matters. For $\gamma=\delta/4$ and any $0<\epsilon\le1$, choose two admissible shifts with $e^{-\gamma t/2}\le d'=\log(q'/q)\le\epsilon$ (`P.M82583:27-31`). The common endpoint $s+d'+\log q=s+\log q'$ controls increments of length $d'$. Iterating to $t+\lceil t/d'\rceil d'$ reaches $[2t,2t+1]$, and Lipschitz continuity controls the gaps. Iterating these longer steps gives the Cauchy criterion and limits $\ell_c$ (`P.M56117:13-64`, `P.M56117:115-148`, `P.M56117:150-268`, `P.M42408:146-150`).
4. Apply the one-endpoint argument again, now at the original rate, to get $\ell_c-S_c(t)\le D_c e^{-\delta t}$ eventually. Uniqueness of the limit gives $\sum_c\ell_c=4c_0-m_E$ (`P.M42408:151-183`). For $e_i=S_i-\ell_i$, write $e_i=\sum_j e_j+\sum_{j\ne i}(-e_j)$. Together with the lower bound this gives, eventually,

$$
|e_i(t)|\le |U_0(t)-4c_0|+5M_Ete^{-t}+\left(\sum_j|D_j|\right)e^{-\delta t}.
$$

`P.M42408:184-243` uses the **integral** estimate for the first term. After multiplication by $e^{\sigma t}$ the other two tails are integrable because $1-\sigma,\delta-\sigma>0$. Continuity handles the initial compact interval (`P.M42408:28-37`). The temporary exponent $\delta/4$ therefore costs nothing in the conclusion.

## Why a prime estimate can rule out zeros

**1. Continue each weighted series.** Write $R_i(z)$ for the Laplace transform of $S_i-\ell_i$. The norm of the integrand is $|S_i(t)-\ell_i|e^{-\Re(z)t}$, so `P.M85263:28-58` gives holomorphy on $\Re z>-\delta$. For $D=D_{a_i,1/n}$ and $P$ formed as above with this $D$, put $B(z)=(1-z)(2-z)(3-z)$. Away from $1,2,3$ we have $B(z)M(z)=24$. The [kernel calculation `hLaplaceAway`](../Edition/P/ZeroEstimates/A/AnalyticContinuationOfWeightedPrimeSeries.lean#L97-L120) in `exists_holomorphic_ext_primeSeries` (`P.M85263:91-114`) clears the denominators in $B(z)P(z)$ to give the polynomial

$$
Q(z)=12\widehat D(1)(2-z)(3-z)-24\widehat D(2)(1-z)(3-z)+12\widehat D(3)(1-z)(2-z).
$$

**Why treat zero separately?** On $\Re z>0$, [`hLaplaceDEqG`](../Edition/P/ZeroEstimates/A/AnalyticContinuationOfWeightedPrimeSeries.lean#L121-L138) identifies $\widehat D(z)$ with
$G(z)=(B(z)(\ell_i/z+R_i(z))+Q(z))/24$.
At $j=1,2,3$ only one term in $Q$ survives, giving $Q(j)=24\widehat D(j)$. Lean gets equality at all three points in one step. [`eq_of_eq_off_one_two_three`](../Edition/P/ZeroEstimates/A/AnalyticContinuationOfWeightedPrimeSeries.lean#L18-L32) (`P.M85263:12-26`) shows that the functions agree eventually in each punctured neighbourhood, then uses uniqueness of the limit.

Zero lies outside that half-plane. To cross it, [the proof defines](../Edition/P/ZeroEstimates/A/AnalyticContinuationOfWeightedPrimeSeries.lean#L139-L154)

$$
V(z)=\frac{B(z)(\ell_i+zR_i(z))+zQ(z)}{24}.
$$

This formula is holomorphic on $\Re z>-\delta$ and gives $V(0)=\ell_i/4$. The identity $V(z)=z\widehat D(z)$ is needed only for $\Re z>0$, so the argument never assumes convergence of the integral defining $\widehat D$ at zero.
Then `P.M85263:149-179` and `P.M64602:13-30` give the holomorphic function $s^2V(s-1)+(s+1)/n$ on $\Re s>1-\delta$, equal for $\Re s>1$ to

$$
\sum_p a_i(p)(\log p)p^{-s}-\frac{1/n}{s-1}.
$$

**2. Recover an intermediate field.** For $K\subseteq L$ put $H=\operatorname{Gal}(L/K)$, $m=|H|$.
Away from discriminant primes, `w272371` in `P.M48539 37–40` counts prime ideals of $K$ of norm $p$ by
$r_K(p)=(n/m)\sum_{c\in H}a_c(p)$. The finitely many corrections give an entire Dirichlet polynomial (`P.M18855 39–55` and `P.M18855 75–91`).
The pole coefficient becomes $(n/m)m(1/n)=1$.
Thus `P.M18855 92–124` continues $G(s)=\sum_p r_K(p)(\log p)p^{-s}-1/(s-1)$.
`P.M66954 33–68` glues the continuations by uniqueness on overlaps, so the open half-plane $U$ is covered without taking $\delta=1/2$.

**3. Build the nowhere zero function.** Put $P(s)=\sum_p r_K(p)p^{-s}$ on $\Re s>1$.
`P.M48857 15–26` gives $\zeta_K(s)=\exp(P(s)+h(s))$ there with $h$ holomorphic on $U$.
Since $P'=-G-1/(s-1)$, the derivative of $\log(s-1)+P(s)+h(s)$ is $h'-G$.
This derivative extends to $U$. `P.M53963 34–39` supplies a primitive $V$ there.
`P.M15506 14–55` shows that $V$ differs from the displayed logarithm by a constant $b$ on $\Re s>1$.
Consequently $W=\exp(V-b)$ works, even at $s=1$. The logarithm itself was needed only on $\Re s>1$.

**4. Remove the embedding.** `P.M58923 12–20` uses `P.M15433 28–49` to realize an arbitrary number field as an isomorphic intermediate field in a normal closure and transport the zeta function.
This completes the second input to the reflection argument.

### Why a zero would force local vanishing

A related argument for the Riemann zeta function uses [local uniqueness for a linear differential equation](../Edition/P/ZeroEstimates/A/AnalyticLinearOdeLocalUniqueness.lean#L16-L29). Suppose $f$ is analytic at $\rho$, $f(\rho)=0$, $V$ is continuous at $\rho$, and $f'=-Vf$ near $\rho$. If $f$ does not vanish on a neighborhood, it has finite positive order there. Write $f(z)=(z-\rho)^{m+1}g(z)$ with $g(\rho)\ne0$.

[Differentiate and cancel](../Edition/P/ZeroEstimates/A/AnalyticLinearOdeLocalUniqueness.lean#L30-L42) $(z-\rho)^m$ only for $z\ne\rho$. The remaining identity is

$$
(m+1)g(z)+(z-\rho)\bigl(g'(z)+V(z)g(z)\bigr)=0.
$$

[Letting $z$ tend to $\rho$](../Edition/P/ZeroEstimates/A/AnalyticLinearOdeLocalUniqueness.lean#L43-L52) gives $(m+1)g(\rho)=0$, a contradiction. This proves local vanishing. In [the application to $\zeta$](../Edition/P/ZeroEstimates/Z/ZeroFreeStripFromBoxKernelGap.lean#L72-L78), the identity theorem extends it across a convex open set to a point with real part greater than one, where $\zeta$ is nonzero.

## Scope of the translation

`P.M26845:13-18` assembles the first record from `P.M20829:13-19`, `P.M44547:28-34` and `P.M43707:14-24`. `P.M13249:24-37` supplies the five further predicates, applies the finite estimate through the rounding argument and removes the cutoff. The guide now traces the assembly of all twelve box estimates. The individual passages identify which auxiliary lemmas they use by statement. The prime supply, the discretization estimate, the evaluation degree estimate, the Frobenius pair local estimate construction, the layer change bound construction, the combined height estimate construction, the band approximant construction, the inductive depth step construction, the ideal cover estimate, the box defect estimate, the house coordinate comparison, the small coordinate representative bound, the basis coordinate house bounds, the small house representative, the small house ideal generators, the coordinate norm bound, the auxiliary cell estimate, the threshold projection bound, the good reduction bound, the frame value height bound, the width bound, the node reduction bound, the discretization height bound, the tower span bound, the short generator bound, the Lipschitz limit lemma, the kernel convolution bound behind it, the kernel integrability facts, the boundary Fourier identification with its limit, and the damped convolution formula at positive damping are traced above. In that formula the Laplace identity for $F$ is a hypothesis. The integral swap, the substitution, the inverse Fourier transform formula, and the exponential and Schwartz integrability facts are library results cited by name. The line references check the source of the statements and their use in these passages. They do not certify those upstream proofs independently.

## Source dictionary

Numbers refer to the original `project-zeros` modules. The table quotes declaration headers in their source context. The section variables for the parameter record, the weights and the analytic lemma are in `P.M14558:20`, `P.M44901:13`, `P.M29208:16`, `P.M29208:45` and `P.M97673:13`. The longer theorem types follow the table.

| Symbol | File and line | Lean signature | Mathematical meaning |
| --- | --- | --- | --- |
| `w568843` | `P.M66326:14` | `structure w568843 : Prop` | Input proposition with five fields |
| `w135404` | `P.M66326:21` | `def w135404 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop` | Arbitrarily large thresholds |
| `w991270` | `P.M66326:24` | `theorem w991270 (h : w568843) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : w135404 L` | Construction of witnesses from the five fields |
| `w178017` | `P.M33057:14` | `structure w178017 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends v166225 L` | Field data, threshold and compatible reductions |
| `w809109` | `P.M33057:15` | `w809109 : ℝ` | $\lambda$, the threshold |
| `w467740` | `P.M33057:22` | `w467740 : Set Nat.Primes` | Primes with chosen reductions |
| `w482337` | `P.M60906:14-19` | [Full signature](#w482337) | Threshold for selecting the weighted primes |
| `w022612` | `P.M14558:22` | `structure w022612 (w : w178017 L) (c c' w879939 cH m : ℕ) (q₀ : Nat.Primes)` | Admissibility at $m,q$ for exponents $c,c',b,h$ |
| `w819806` | `P.M44901:37` | `def w819806 (c : ℕ) (sc : w816080) (g : w566519) (T' : ℝ) : Prop` | Scale and ideal conditions at a second scale |
| `w451918` | `P.M44901:40` | `def w451918 (c : ℕ) (sc : w816080) (g : w566519) : Prop` | Scale and precision conditions at the original scale |
| `w255117` | `P.M14558:33` | `w255117 : ℕ → ℕ` | $i\mapsto N_i^*$ |
| `w875734` | `P.M14558:34` | `w875734 : ℕ` | $N_{2m}^*$ |
| `w564197` | `P.M14558:102-106` | [Full signature](#w564197) | Uniform logarithmic size bound |
| `w416668` | `P.M09036:22` | `def w416668 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop` | Existence of maps on layers |
| `w796216` | `P.M09036:29` | `def w796216 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop` | Profiles and simultaneous approximations |
| `w354439` | `P.M71675:18` | `def w354439 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop` | Modified height bound |
| `w327258` | `P.M71675:50` | `def w327258 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop` | Stability at a residue map |
| `w782170` | `P.M71675:81` | `def w782170 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop` | Local estimate at Frobenius pairs |
| `w621260` | `P.M56340:18-26` | [Full signature](#w621260) | One-sided estimate through $(qm^2)^2$ |
| `w761053` | `P.M29208:50` | `noncomputable def w761053 (c : L ≃ₐ[ℚ] L) (p : ℕ) : ℝ` | Frobenius fraction $a_c(p)$ |
| `w844987` | `P.M29208:57` | `def w844987 : Set ℕ` | Set $\mathcal Q$ of primes with full identity weight |
| `w155627` | `P.M40988:12` | `noncomputable def w155627 (y : ℝ) : ℝ` | $\varphi$, the quartic kernel divided by its argument |
| `w873176` | `P.M40988:15` | `noncomputable def w873176 (y : ℝ) : ℝ` | $F$, the integral of $\varphi$ |
| `w909312` | `P.M29208:18` | `def w909312 (sh : Γ → ℕ → ℝ) : Prop` | Conditions on the total weight and exceptional primes |
| `w812585` | `P.M29208:23` | `def w812585 (𝒬 : Set ℕ) : Prop` | Reciprocal mass in power intervals |
| `w238839` | `P.M29208:27` | `def w238839 (sh : Γ → ℕ → ℝ) (𝒬 : Set ℕ) (δ : ℝ) : Prop` | Uniform bound for every finite prime set |
| `w598519` | `P.M40988:18` | `def w598519 (δ : ℝ) : Prop` | Unweighted bound with a single larger endpoint |
| `w006301` | `P.M29208:64` | `noncomputable def w006301 (a : ℕ → ℝ) (X : ℝ) : ℝ` | Logarithmically weighted prime sum |
| `w788793` | `P.M29208:67` | `noncomputable def w788793 (a : ℕ → ℝ) (α : ℝ) (t : ℝ) : ℝ` | Centred primitive $D_{a,\alpha}$ |
| `w197371` | `P.M30865:11` | `noncomputable def w197371 {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ` | Forward exponential smoothing |
| `w356871` | `P.M29208:70` | `noncomputable def w356871 (a : ℕ → ℝ) (α : ℝ) : ℝ → ℝ` | $T_{a,\alpha}$ |
| `w254366` | `P.M12242:18` | `noncomputable def w254366 (t : ℝ) : ℝ` | $D_{1,1}$ |
| `w630800` | `P.M40988:30` | `noncomputable def w630800 : ℝ → ℝ` | $U_0$ |
| `w222583` | `P.M76666:14` | `noncomputable def w222583 (h R : ℂ → ℂ) (w : ℂ) : ℂ` | Regularised logarithmic derivative $Q$ |
| `w181287` | `P.M76666:17` | `noncomputable def w181287 (h R : ℂ → ℂ) (s : ℂ) : ℂ` | $A$ with $\widehat D(s)=A(s)/s$ |
| `w401512` | `P.M97673:15-23` | [Full signature](#w401512) | Integrability after adding the exponential correction |
| `w583970` | `P.M97673:127-130` | [Full signature](#w583970) | Absolute integrability for the unweighted error |
| `w409637` | `P.M42408:39-44` | [Full signature](#w409637) | Absolute integrability for a single component |
| `w458222` | `P.M85263:28-33` | [Full signature](#w458222) | Recovery of the pole-subtracted series |

#### w482337

`P.M60906:14-19`

```lean
theorem w482337 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : w178017 L, C ≤ w.w809109 → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : w178017 L) (ω : v052466) (Y : ℕ), w'.tov166225 = w.tov166225 ∧ w'.w809109 = w.w809109 ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.w183439 ω Y ζ ∧ ω.v804745 Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ
```

#### w564197

`P.M14558:102-106`

```lean
theorem w564197 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : w135404 L)
    (c c' w879939 cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ w844987 L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : w178017 L) (P : w022612 w c c' w879939 cH m q₀), P.ℓ ≤ D * Real.log m
```

#### w621260

`P.M56340:18-26`

```lean
theorem w621260 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : w416668 L)
    (w144644 : w796216 L) (hC : w354439 L) (hR : w327258 L) (w307653 : w782170 L) :
    ∃ c c' w879939 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : w178017 L) (m : ℕ) (q₀ : Nat.Primes)
      (P : w022612 w c c' w879939 cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, w761053 L σ p * Real.log p *
          (w873176 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            w873176 (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m
```

#### w401512

`P.M97673:15-23`

```lean
theorem w401512
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (w472162 : δ ≤ 1 / 2) (w777486 : w598519 δ) :
    ∃ c C' : ℝ, ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => (w630800 t - 4 * c + C' * rexp (-δ * t)) * rexp (-σ * t)) (Ioi 0)
```

#### w583970

`P.M97673:127-130`

```lean
theorem w583970 {δ : ℝ} (hδ : 0 < δ) (w472162 : δ ≤ 1 / 2)
    (h : w598519 δ) :
    ∃ ℓ : ℝ, ∀ σ < δ,
      IntegrableOn (fun t => |w630800 t - ℓ| * rexp (σ * t)) (Set.Ioi 0)
```

#### w409637

`P.M42408:39-44`

```lean
theorem w409637 {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (w800729 : w909312 sh) {𝒬 : Set ℕ} (w384668 : w812585 𝒬) {δ : ℝ} (hδ : 0 < δ) (w472162 : δ ≤ 1 / 2)
    (h : w238839 sh 𝒬 δ) (c : Γ) :
    ∃ ℓ : ℝ, ∀ σ < δ, IntegrableOn
      (fun t => |w356871 (sh c) (1 / Fintype.card Γ) t - ℓ| * rexp (σ * t))
        (Set.Ioi 0)
```

#### w458222

`P.M85263:28-33`

```lean
theorem w458222 {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t => |w356871 a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1)
```
