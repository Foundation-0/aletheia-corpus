# Dedekind’s conjecture through two quotient representations

A difference of characters gives a formal quotient of $L$-functions.
Why should it be entire? Here the difference is the character of an actual representation on a quotient vector space.
The proof then shows that this representation has no fixed vectors. That last step removes the possible pole at $1$.

This guide follows the Alpöge–Anonymous–Claude `project-zeros` source. The reading edition renames the two entry points.
The internal theorems below are imported from the archive. This account traces their statements and proof bodies without a new Lean build.

## Two parts of the published statement

`Statements.DedekindConjecture 10–22` defines `Statement` as a conjunction.
For each row one seeks an entire $f$ satisfying the given identity for all $\Re s>1$.

| Entry | Fields | Identity |
| --- | --- | --- |
| [C, quotient](../EntryPoints/project-zeros/DedekindConjectureC.lean#L12-L24) | A number field extension $k\subseteq K$ | $f(s)\zeta_k(s)=\zeta_K(s)$ |
| [E, compositum](../EntryPoints/project-zeros/DedekindConjectureE.lean#L95-L103) | Number fields $K_1,K_2$ in a fixed algebraic closure of $\mathbb Q$ | $f(s)\zeta_{K_1}(s)\zeta_{K_2}(s)=\zeta_{K_1K_2}(s)\zeta_{K_1\cap K_2}(s)$ |

Neither row assumes that the displayed fields are Galois over $\mathbb Q$.
The product formulations avoid division at possible zeros. The equality with the original zeta functions only has to hold in the domain of convergence.

`P.M72031 6–10` names the two results `w715011` and `w353361`. Their types `w552363` and `w158968` in `P.M52719 14–23` write the identities in the opposite direction.
The second type takes intermediate fields in an arbitrary ambient **number field**. The published ambient algebraic closure is larger, so E also needs a transport step.

## The analytic input both proofs use

Both calls in `P.M72031` take `w920300.v556251.w750324` (`P.M13623 7–8`) as their argument.
This theorem supplies `w165825`, defined in `P.M58662 40–50`, for **all** finite-dimensional complex representations of a Galois group.
It allows a factor $(s-1)^{-\dim V^G}$ multiplying an entire function in the Euler product formula.
The [published Artin entry](../EntryPoints/project-zeros/ArtinHolomorphy.lean#L12-L14) handles nontrivial irreducible representations. The two results share `w619974` in `P.M20676 54–71`.
The quotient representations used here may be reducible or even zero-dimensional.

Work inside a finite Galois extension $M/\mathbb Q$ with group $G$.
Write $\mathcal L(\chi,s)$ for `w258296`, the series in `P.M82919 23–39`.
It sums over primes $v$ and positive integers $j$, averaging the character over the pairs of primes above $v$ and lifts of the $j$th power of Frobenius.
The multiplier is $(Nv)^{-js}/j$. On $\Re s>1$ it is additive and subtractive in the character by `P.M13345 60–78`.

For a representation $\rho$ with $V^G=0$, `w621281` in `P.M13345 97–108` gives an entire $f$ with

$$
f(s)=\exp\mathcal L(\chi_\rho,s)\qquad(\Re s>1).
$$

The proof chooses valid local factors using the first half of the Artin theorem.
Its second half gives a limit of the product, with $(s-1)^0=1$.
`P.M81545 41–49` identifies another limit of the same product as the exponential. `HasProd.unique` equates them.

For a subfield $E$ of $M$ let $H_E$ fix $E$ pointwise and put $\pi_H=\operatorname{Ind}_H^G\mathbf 1$.
Then `w579001` and `w903744` (`P.M13345 82–95`) give

$$
\zeta_E(s)=\exp\mathcal L(\pi_{H_E},s)\qquad(\Re s>1).
$$

Two ingredients matter. The trivial character over $E$ gives its zeta function (`P.M29016 110–119`).
Induction to $\mathbb Q$ preserves the series by grouping terms with matching powers of ideal norms (`P.M62316 82–96`).
All that remains is to construct the right characters.

### Tracing the analytic package (`P.M13345`, `P.M29016`, `P.M81545`)

The three steps below are theorems in the quoted modules, except for one
explicit hypothesis: `w165825`, the Artin meromorphy statement for **all**
finite-dimensional representations. [`artinMeromorphyStatement`](../Edition/P/Zeta/A/ArtinLFunctionStatements.lean#L53-L56)
(`P.M58662 47–50`) says that every such $\rho$ has `hasEntireArtinNumerator`:
valid local Euler factors $P_v$ exist at every $v$, and for every such
choice there is a differentiable $f$ whose product of inverse Euler
factors has limit $f(s)/(s-1)^{\dim V^G}$ on $\Re s>1$
([`hasEntireArtinNumerator`](../Edition/P/Zeta/A/ArtinLFunctionStatements.lean#L46-L51),
`P.M58662 40–45`). Nothing in `P.M13345`, `P.M29016`, or `P.M81545` proves
`w165825`; `w621281` below takes it as the argument `h`.

**Additivity and subtractivity on $\Re s>1$.**
[`logL_sub`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L66-L75)
(`P.M13345 60–69`) proves
$\mathcal L(\varphi-\psi,s)=\mathcal L(\varphi,s)-\mathcal L(\psi,s)$, and
[`logL_add`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L77-L84)
(`P.M13345 71–78`) proves the analogous identity for $+$, both under the
single hypothesis $1<\Re s$ (the `Log` section variables at
`P.M13345 58` are only number fields $K\subseteq L$; no Galois hypothesis
is used). Neither proof works term-by-term directly. Each first rewrites
the pointwise sum or difference as a finite linear combination over
`Bool`: coefficients `if b then 1 else -1` for subtraction
(`P.M13345 62–66`), coefficients identically $1$ for addition
(`P.M13345 73–76`), closed by `Fintype.sum_bool` (and
`sub_eq_add_neg` for subtraction). The rewrite then applies the upstream
proved lemma
[`artinLogSeries_linear_sum`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L182-L190)
(`P.M24581 176–184`) with $S=\mathrm{Finset.univ}$ on `Bool`. That lemma
uses termwise linearity of the local terms
([`artinLogTerm_linear_sum`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L60-L66),
`P.M24581 54–60`, itself resting on linearity of the Frobenius average at
`P.M24581 43–52`) and
[`summable_artinLogTerm`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L177-L180)
(`P.M24581 171–174`) to interchange the finite sum with the `tsum` — this
interchange is exactly where $1<\Re s$ is consumed, via
`Summable.tsum_finsetSum` and `tsum_mul_left` (`P.M24581 182–184`).
Simplifying the two-element `Bool` sum recovers the claimed difference or
sum, with the sign of $\mathcal L(\psi,s)$ negative in the first case
(`P.M13345 67–69`, `77–78`).

**From the Artin input to an entire exponential when $V^G=0$.**
The bridge is the proved theorem
[`hasProd_inv_euler_factors_eq_exp`](../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L47-L55)
(`P.M81545 41–49`): for `[IsGalois K L]`, `[FiniteDimensional ℂ V]`, a representation $\rho$, local
factors $P$ satisfying $w969198\ \rho\ v\ (P\ v)$ at every $v$, and
$1<\Re s$, the same inverse Euler factors have product limit
$\exp\mathcal L(\chi_\rho,s)$. Its proof chooses the data in each Euler
factor (`P.M81545 47`), establishes the factorwise identity to
$\exp$ of the local $j$-sum (`key`, `P.M81545 48–49`), and closes with
the exponential-of-partial-sums product at `P.M81545 74–76`; the
trace–determinant identity and the inertia-trace identification used
inside `key` (`P.M81545 63–72`) are proved helpers, traced below. They
are not hypotheses of the statement.
[`exp_logL_entire_of_no_invariants`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L103-L114)
(`w621281`, `P.M13345 97–108`) now combines the two halves of `h`:
`obtain ⟨hex, hP⟩ := h ℚ M W ρ` (`P.M13345 102`) takes existence of the
$P_v$ from the first half, `choose P w403388 using hex`
(`P.M13345 103`) fixes such a choice, and
`obtain ⟨f, hf, w728137⟩ := hP P w403388` (`P.M13345 104`) takes the
differentiable $f$ from the second half. For $1<\Re s$, `w728137 s hs`
(`P.M13345 106`) gives a `HasProd` of the inverse Euler factors with
limit $f(s)/(s-1)^{\dim V^G}$. The hypothesis
`h0 : Module.finrank ℂ ρ.invariants = 0` (`P.M13345 99`) is rewritten at
`P.M13345 107` by `pow_zero` and `div_one`, turning that limit into
$f(s)$ itself — this is the only place $V^G=0$ is used, and the exponent
is exactly $\dim V^G$, not an estimate. The same product has limit
$\exp\mathcal L(\chi_\rho,s)$ by `w434123`, so the final term
`(v335278.w434123 ρ P w403388 hs).unique h1` (`P.M13345 108`) applies
`HasProd.unique` to equate the two limits, in the direction
$\exp\mathcal L(\chi_\rho,s)=f(s)$ stated at `P.M13345 100–101`.

The three helpers behind that bridge are proved as follows.

* **The trace series exponentiates to an inverse determinant.**
  [`exp_trace_log_series_eq_inv_det`](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L38-L94)
  takes an endomorphism $A$ with $A^n=1$ for some $n\ge1$ and a point $z$
  with $\|z\|<1$. The polynomial $X^n-1$ is separable, so $A$ is semisimple
  (lines 44–48). A maximal linearly independent set of eigenvectors is then
  a basis (lines 49–60). Write $d_i$ for the eigenvalues. Each $d_i$ has
  norm $1$, since $d_i^n=1$ and the basis vector is nonzero (lines 61–72).
  In this basis $A^k$ is diagonal with entries $d_i^k$, so its trace is
  $\sum_i d_i^k$, and $\det(1-zA)=\prod_i(1-zd_i)$ (lines 76–83).
  The witness is $w=\sum_i-\log(1-zd_i)$. The Taylor series for
  $-\log(1-zd_i)$ applies because $\|zd_i\|<1$. Summing over $i$ and using
  the trace formula gives the stated series (lines 84–90). Exponentiating
  turns the sum of logarithms into $\prod_i(1-zd_i)^{-1}$, which is the
  inverse determinant (lines 91–93). In the bridge, $A$ is the chosen
  operator on the inertia invariants, $n$ is the order of $\sigma$, and
  $z$ is the norm power, whose norm is below $1$ on $\Re s>1$.

* **The Frobenius average is a trace on inertia invariants.**
  [`averageFrobeniusValue_eq_invariant_trace`](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L167-L224)
  fixes a prime $Q$ over $v$, a Frobenius element $\sigma$ at $Q$, and an
  operator $A$ on the inertia invariants that acts as $\rho(\sigma)$.
  For $j\ge1$ it identifies the average of the character over all
  Frobenius pairs at $(v,j)$ with $\operatorname{tr}(A^j)$.
  The pair set is finite because every prime over $v$ is a Galois
  translate of $Q$ (lines 174–185). The average then splits by the prime
  in each pair. Conjugation by the translating element moves the fiber
  over $\tau Q$ to the fiber over $Q$. It preserves both the fiber size
  and the character sum, since character values are unchanged by
  conjugation (lines 195–223). So every fiber contributes the same
  average as the fiber over $Q$.
  That fiber is the congruence set at $Q$. Its elements are exactly the
  inertia coset $I_Q\sigma^j$, so summing over it means summing
  $\operatorname{tr}(\rho(h\sigma^j))$ over the inertia group (lines 105–128 of
  [`sum_trace_over_congruence_set`](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L96-L165)).
  The inertia sum $S=\sum_{h\in I_Q}\rho(h)$ lands in the invariants
  and acts there as multiplication by $\#I_Q$ (lines 129–142). Writing
  $\rho(\sigma^j)S$ through the invariants and cycling the trace gives
  $\#I_Q\operatorname{tr}(A^j)$ (lines 143–165). The factor $\#I_Q$ is
  the fiber size, so it cancels in the average. This is the identity the
  bridge uses to rewrite each local term as a trace of a power of $A$.

* **Exponentials of inner sums multiply to one exponential.**
  [`hasProd_exp_partial_tsum`](../Edition/P/Zeta/E/ExpProductOfPartialSums.lean#L17-L19)
  takes a summable function $f$ on pairs $(a,j)$. Summability splits the
  total sum over the first coordinate. The inner sums over $j$ form a
  summable family whose sum is the total sum. Applying the exponential to
  this `HasSum` identity gives
  $\prod_a\exp(\sum_j f(a,j))=\exp(\sum_{a,j}f(a,j))$ as a `HasProd`.
  In the bridge $a$ ranges over the places $v$ and $f$ is the local term,
  with summability supplied on $\Re s>1$. This is the closing step that
  turns the factorwise identities into the product over all places.

**The trivial character gives $\zeta_E$, and induction writes it over $\mathbb Q$.**
[`exp_artinLogSeries_trivial_eq_dedekindZeta`](../Edition/P/Zeta/T/TrivialCharacterDedekindZeta.lean#L116-L134)
(`w298242`, `P.M29016 110–128`) proves, for `[IsGalois K L]` and
$1<\Re s$, that $\exp\mathcal L(\mathbf 1,s)=\zeta_K(s)$ — note this
direction, opposite to its later use. The helpers are all proved in the
same module: the Frobenius pair set is finite (`P.M29016 22–27`); it is
nonempty because a prime $Q$ over $v$ exists and an arithmetic
Frobenius $\sigma$ exists there, with $(\,Q,\sigma^j)$ satisfying the
pair congruence for every $j$ (`P.M29016 46–78`, using invariance of the
ring of integers at `P.M29016 29–44`); hence the average of the constant
function $1$ over a nonempty finite set is $1$
([`averageFrobeniusValue_one`](../Edition/P/Zeta/T/TrivialCharacterDedekindZeta.lean#L86-L94),
`P.M29016 80–88`). With that value, each local $j$-series is the Taylor
series of $-\log(1-N^{-s})$ for $N=\mathrm{absNorm}(v)\ge2$
([`hasSum_neg_log_one_sub_cpow`](../Edition/P/Zeta/T/TrivialCharacterDedekindZeta.lean#L96-L110),
`P.M29016 90–104`; the bound $\|N^{-s}\|<1$ uses $1<\Re s$ at
`P.M29016 94–96`), assembled at `P.M29016 113–119`. The theorem then
splits the $(v,j)$ sum with `tsum_prod'`, applies the product identity for the exponential of the sum of negative logarithms,
and reindexes `HeightOneSpectrum (𝓞 K)` by the nonzero prime ideals (`P.M29016 120–128`).
[`dedekindZeta_eq_exp_logL`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L88-L94)
(`w579001`, `P.M13345 82–88`) rewrites $\zeta_K$ backwards by `w298242`
(`P.M13345 86`), then `congr 1` reduces the goal to equality of the two
series, closed by `(series_induction_eq … hs).symm` at `P.M13345 88` —
using, without repeating it here, the regrouping theorem traced in the
passage translation below, with the constant function $\varphi\equiv1$
for which the pullback to the fixing subgroup is definitionally
constant. Thus $\zeta_E(s)=\exp\mathcal L(\pi_{H_E},s)$ on $\Re s>1$.
The intermediate-field form
[`dedekindZeta_intermediate_eq_exp`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L96-L101)
(`w903744`, `P.M13345 90–95`) adds only `[Algebra M₀ M]` with
`[IsGalois ℚ M]`: `IsGalois.tower_top_of_isGalois ℚ K M` supplies
`[IsGalois K M]` (`P.M13345 94`), and `fixing_subgroup_eq_embedded`
identifies the two fixing subgroups (`P.M29580 51–54`).

In short: `w165825` is a hypothesis; `logL_add`/`logL_sub`, `w434123`
with its three helpers traced above, `w298242` (modulo the cited
$\exp$–product identity for $\zeta_K$), and `w579001`/`w903744` (modulo
`series_induction_eq`) are the proved theorems that turn it into the
entire $\exp\mathcal L(\chi_\rho,s)=f(s)$ and into
$\zeta_E(s)=\exp\mathcal L(\pi_{H_E},s)$.

## Functions on cosets

`P.M70825 15–29` uses right translation $(R_x f)(g)=f(gx)$ on functions $G\to\mathbb C$.
Write $U_H$ for the subspace of functions invariant under **left** multiplication by $H$.
These are functions on $H\backslash G$. Right translation preserves the space because $h(gx)=(hg)x$.

* `P.M29580 11–28` shows $H\le H'$ implies $U_{H'}\subseteq U_H$ and $U_{H_1}\cap U_{H_2}=U_{\langle H_1,H_2\rangle}$. For the latter identity the left translations fixing a given function form a subgroup.
* `P.M29580 30–40` proves stability and shows every vector fixed by all $R_x$ lies in every $U_H$.
* `P.M50705 40–49` identifies the trace of $R_g$ on $U_H$ with $\pi_H(g)$ using the averaging projection over $H$. The definition in `P.M41277 20–21` counts conjugating elements $x$ with $x^{-1}gx\in H$ and divides by the order of $H$.

### Tracing coset subspaces, their traces, and the fixing-subgroup lattice

Recall the definitions: right regular representation $(R_xf)(g)=f(gx)$ and $U_H=\{f\mid \forall h\in H,\forall g,\
f(hg)=f(g)\}$ at `P.M70825 15–29`
([`rightRegularRepresentation`](../Edition/P/Zeta/R/RegularActionAndFixedSubspaces.lean#L20-L34),
[`inducedFunction`](../Edition/P/Zeta/R/RegularActionAndFixedSubspaces.lean#L26-L34) in the same file). The group-action lemmas in
`P.M29580 11–40` hold for an arbitrary group $G$. Only the later fixing-subgroup lemmas use number fields.

* **Antitonicity and intersection.**
  [`left_invariant_functions_antitone`](../Edition/P/Zeta/I/InvariantFunctionSubspaceRelations.lean#L16-L33)
  (`P.M29580 11–28`) is, for the inclusion half, the one-line proof `fun f hf x hx g => hf x (h hx) g` (`P.M29580
  11–12`): if $H\le H'$ then a function invariant under the larger $H'$ is invariant under $H$, i.e. $U_{H'}\subseteq
  U_H$. For `left_invariant_inf_eq_sup` $U_{H_1}\cap U_{H_2}=U_{H_1\vee H_2}$ (`P.M29580 14–28`), the forward
  direction introduces the left stabilizer $S=\{h\mid\forall g,\ f(hg)=f(g)\}$ as a subgroup: closure under
  multiplication is `mul_assoc` applied to the two invariance properties, the identity is `one_mul`, and inverses use
  `← ha (a⁻¹ * g)` with `mul_inv_cancel_left` (`P.M29580 20–24`). Both $H_1,H_2\le S$, so $H_1\vee H_2\le S$ by
  `sup_le` (`P.M29580 25–26`); note $\vee$ is the subgroup **join** $\langle H_1,H_2\rangle$. The reverse direction is
  antitonicity along `le_sup_left`/`le_sup_right` (`P.M29580 27–28`).

* **Stability, and fixed vectors lie everywhere.**
  [`right_regular_preserves_left_invariant`](../Edition/P/Zeta/I/InvariantFunctionSubspaceRelations.lean#L35-L39)
  (`P.M29580 30–34`) shows $R_g$ preserves $U_H$: after `show`, the goal $f(hxg)=f(xg)$ is `mul_assoc` followed by
  $H$-invariance (`P.M29580 31–34`).
  [`left_invariant_of_right_fixed`](../Edition/P/Zeta/I/InvariantFunctionSubspaceRelations.lean#L41-L45) (`w300955`,
  `P.M29580 36–40`) shows that if $R_xf=f$ for **every** $x$ then $f\in U_H$ for every $H$: evaluating
  $R_{g^{-1}hg}f=f$ at $g$ gives $f(g(g^{-1}hg))=f(g)$ by `congrFun` (`P.M29580 39`), and `simpa [mul_assoc]`
  simplifies the argument to $hg$ (`P.M29580 40`); the membership hypothesis on $h$ is discarded, which is why the
  conclusion holds for all $H$ simultaneously. In a tower $K\subseteq L\subseteq M$,
  [`fixing_subgroup_le_of_tower`](../Edition/P/Zeta/I/InvariantFunctionSubspaceRelations.lean#L47-L54) (`P.M29580
  42–49`) gives $H_L\le H_K$ via `IsScalarTower.algebraMap_apply`, hence $U_{H_K}\subseteq U_{H_L}$ by antitonicity —
  the direction used for case C below.

* **The averaging projection identifies the trace with $\pi_H$.**
  [`invariant_trace_eq_induced_one`](../Edition/P/Zeta/I/InvariantTraceAsInducedCharacter.lean#L45-L90) (`P.M50705
  40–85`) proves $\operatorname{tr}(R_g|_{U_H})=\pi_H(g)$. Its setup (`P.M50705 40–49`) defines the projection
  $p=(\#H)^{-1}\sum_{h\in H}\mathrm{funLeft}(h\cdot)$ on $G\to\mathbb C$, with $(\#H:\mathbb C)\ne0$ from
  `Nat.card_pos` (`P.M50705 43`) and $p(u)(y)=(\#H)^{-1}\sum_h u(hy)$ (`P.M50705 45–49`). The body checks: $R_g$
  preserves $U_H$ directly (`P.M50705 50–55`); $p$ lands in $U_H$ by reindexing with `Equiv.mulRight` on $H$
  (`P.M50705 56–62`); $p$ is the identity on $U_H$, each summand being $u(y)$, via `Finset.sum_const` and
  `inv_mul_cancel_left₀` (`P.M50705 63–68`); and $R_g\circ p=(\#H)^{-1}\sum_h\mathrm{funLeft}(h\cdot g)$ in the sense
  $x\mapsto hxg$ (`P.M50705 69–73`). The trace computation (`P.M50705 74–85`) unfolds `w800957` with `dif_pos`,
  replaces the restricted trace by $\operatorname{tr}(R_g\circ p)$ using the proved helper
  `trace_restrict_eq_trace_comp_project` ([`P.M50705
  20–28`](../Edition/P/Zeta/I/InvariantTraceAsInducedCharacter.lean#L25-L33)), expands the definition
  [`inducedFunction2`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L26-L27) (`P.M41277 20–21`), and rewrites
  $\operatorname{tr}(\mathrm{funLeft}\,\sigma)$ as the fixed-point count `∑ y, if σ y = y then 1 else 0` ([`P.M50705
  13–18`](../Edition/P/Zeta/I/InvariantTraceAsInducedCharacter.lean#L18-L23)). After `Finset.sum_comm`, reindexing by
  `Equiv.inv`, converting $h(xg)=x\iff h=x(xg)^{-1}=(xgx^{-1})^{-1}$, and the indicator lemma for a subgroup
  (`P.M50705 30–37`), the count is exactly the conjugates $x^{-1}gx$ counted by $\pi_H$, with no extra sign or factor.

* **Fixing subgroups of joins and meets.**
  [`embedded_fixing_eq_map_fixing`](../Edition/P/Zeta/E/EmbeddedFixingSubgroupLattice.lean#L16-L26) (`P.M86696 11–21`)
  identifies the embedded fixing subgroup of $K\subseteq M_0$ with the fixing subgroup of the mapped field in $M$.
  [`embedded_fixing_sup`](../Edition/P/Zeta/E/EmbeddedFixingSubgroupLattice.lean#L28-L31) (`P.M86696 23–26`) then
  gives $\mathrm{Fix}(K_1\vee K_2)=\mathrm{Fix}(K_1)\cap\mathrm{Fix}(K_2)$ with **no** Galois hypothesis, by `map_sup`
  and `fixingSubgroup_sup`. The meet identity needs $[M/\mathbb Q]$ Galois:
  [`embedded_fixing_inf`](../Edition/P/Zeta/E/EmbeddedFixingSubgroupLattice.lean#L33-L43) (`P.M86696 28–38`) proves
  $\mathrm{Fix}(K_1\cap K_2)=\mathrm{Fix}(K_1)\vee\mathrm{Fix}(K_2)$ by first mapping the meet correctly
  (`Set.image_inter` for the injective algebra map, `P.M86696 30–34`) and then applying `map_inf` of the Galois
  correspondence `intermediateFieldEquivSubgroup` under `OrderDual` (`P.M86696 35–38`). Writing $I=H_1\cap H_2$ and
  $J=\langle H_1,H_2\rangle$ matches the next subsection.

* **Trace of a sum of subspaces.**
  [`subspace_trace_sup_add_inf`](../Edition/P/Zeta/I/InvariantSubspaceTraceModularity.lean#L39-L41) (`P.M81087 34–36`)
  proves, for finite-dimensional $X$ and $f$ preserving $U$ and $V$ separately, $\operatorname{tr}_{U\vee
  V}(f)+\operatorname{tr}_{U\cap V}(f) =\operatorname{tr}_U(f)+\operatorname{tr}_V(f)$ in `w800957` form. Stability of
  the sum and intersection is derived inside (`P.M81087 38–49`); the proof then applies the upstream trace split
  `w238218` twice (`P.M81087 51–52`, cited there as an input), identifies the pieces by intertwining equivalences
  including `LinearMap.quotientInfEquivSupQuotient` (`P.M81087 53–65`), and closes by `linear_combination` (`P.M81087
  66–67`). For $f=R_g$, $U=U_{H_1}$, $V=U_{H_2}$, using $U_{H_1}\cap U_{H_2}=U_J$ and the trace identity above, this
  rearranges (with this sign) to $\operatorname{tr}(R_g|_{U_{H_1}+U_{H_2}}) =\pi_{H_1}(g)+\pi_{H_2}(g)-\pi_J(g)$.

* **A common Galois overfield, and assembly of the quotients.**
  [`exists_galois_extension_over_rat_and_base`](../Edition/P/Zeta/C/CommonGaloisOverfieldOfNumberFields.lean#L16-L34)
  (`P.M19830 11–29`) needs only $L/K$: taking $M$ to be the normal closure of $L$ over $\mathbb Q$ inside $\overline{L}$
  (`P.M19830 15–19`) makes $M$ Galois over $\mathbb Q$. The composite map gives the $K$-algebra structure on $M$ and the scalar tower
  (`P.M19830 23–27`), and `IsGalois.tower_top_of_isGalois` shows that $M/K$ is Galois (`P.M19830 29`). In case C,
  [`exists_rep_induced_difference`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L28-L37) (`w224306`, `P.M13345
  22–31`) feeds `w807072` with $U=U_{H'}$, $Y=U_H$ in that argument order (`P.M13345 27–29`): the inclusion is
  antitonicity, stability is `right_regular_preserves_left_invariant` for $H'$ then $H$, and `hinv` is
  `left_invariant_of_right_fixed` at $H'$ — exactly the statement that fixed vectors lie in the smaller subspace —
  before rewriting both traces to $\pi_H-\pi_{H'}$ (`P.M13345 30–31`). Applied at `P.M13345 112–114` with $H=H_L$,
  $H'=H_K$ from the tower lemma, the quotient is $U_{H_L}/U_{H_K}$ with character $\pi_{H_L}-\pi_{H_K}$. In case E,
  [`exists_rep_inclusion_exclusion`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L39-L60) (`w237447`, `P.M13345
  33–54`) takes $Y=U_{H_1\cap H_2}$ and $U=U_{H_1}+U_{H_2}$: the inclusion uses antitonicity at
  `inf_le_left`/`inf_le_right` (`P.M13345 39–40`), stability of the sum decomposes along `Submodule.mem_sup`
  (`P.M13345 41–45`), and `hinv` needs only `left_invariant_of_right_fixed` at $H_1$ plus `Submodule.mem_sup_left`
  (`P.M13345 48`). Its character computation rewrites the modularity identity by $U_{H_1}\cap U_{H_2}=U_{H_1\vee H_2}$
  and the three trace identities, then closes by `linear_combination (-1 : ℂ) * hs` (`P.M13345 50–54`), the sign
  giving $\pi_{H_1\cap H_2}+\pi_{H_1\vee H_2}-\pi_{H_1}-\pi_{H_2}$. The final assemblies are `P.M13345 110–123` (case
  C, rewriting the two zeta functions by `w579001`) and `P.M13345 125–142` (case E, rewriting the four zeta functions by
  `w903744` and the lattice identities `embedded_fixing_sup`/`embedded_fixing_inf` above).

### Why a fixed coset must vanish

The passage is theorem `w807072` in `P.M15249 31–81`.
Its first half constructs the quotient character (`P.M15249 31–55`).
Its second half proves that the invariant space vanishes (`P.M15249 56–81`).

The statement is (`P.M15249 31–38`):

```lean
theorem w807072 {G : Type*} [Group G] [Fintype G] {X : Type} [AddCommGroup X]
    [Module ℂ X] [FiniteDimensional ℂ X] (ρ : Representation ℂ G X) (U Y : Submodule ℂ X)
    (hUY : U ≤ Y) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (hinv : ∀ y ∈ Y, (∀ g, ρ g y = y) → y ∈ U) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ G W),
      (∀ g, ρ'.character g = w800957 Y (ρ g) - w800957 U (ρ g)) ∧
        Module.finrank ℂ ρ'.invariants = 0 := by
```

No hypothesis is added or dropped.
The source assumes that $X$ is finite-dimensional.
It keeps the stability of $U$ and the stability of $Y$ as separate hypotheses.
The hypothesis `hinv` quantifies over every vector of $Y$ fixed by every $g$.
The conclusion chooses $W$, then its additive group, module and finite-dimensionality instances, and only then the representation $\rho'$.

Both traces are instances of `w800957`, which returns the trace on a stable subspace and $0$ otherwise (`P.M70825 34–35`).

| Identifier | Archive lines | Lean excerpt or abbreviated form | Meaning |
| --- | --- | --- | --- |
| `w807072` | `P.M15249 31–38` | `theorem w807072 ... : ∃ (W : Type) ... (ρ' : Representation ℂ G W), (∀ g, ρ'.character g = w800957 Y (ρ g) - w800957 U (ρ g)) ∧ Module.finrank ℂ ρ'.invariants = 0` | quotient character with no invariants |
| `w099778` | `P.M15249 14–18` | `def w099778 ... (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y) : Representation ℂ G Y` | restriction of $\rho$ to a stable subspace |
| `w468125` | `P.M15249 20–25` | `def w468125 ... (hU : ∀ g, U ≤ U.comap (σ g)) : Representation ℂ G (Y ⧸ U)` | quotient representation |
| `w800957` | `P.M70825 34–35` | `def w800957 (U : Submodule ℂ X) (f : X →ₗ[ℂ] X) : ℂ := if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace ℂ U (f.restrict h) else 0` | trace on a stable subspace |
| `w238218` | `P.M05420 12–15` | `LinearMap.trace ℂ X f = LinearMap.trace ℂ U (f.restrict hU) + LinearMap.trace ℂ (X ⧸ U) (U.mapQ U f hU)` | trace split along a stable subspace |
| `w372342` | `P.M15249 42` | `∀ g, U' ≤ U'.comap (σ g)` | stability of `U.comap Y.subtype` |
| `w592256` | `P.M15249 45` | `w238218 (σ g) U' (w372342 g)` | the trace split applied to $\sigma(g)$ |
| `w757708` | `P.M15249 46–49` | `LinearMap.trace ℂ U ((ρ g).restrict (hU g)) = LinearMap.trace ℂ U' ((σ g).restrict (w372342 g))` | the two stable-subspace traces agree |
| `w149527` | `P.M15249 51` | `LinearMap.trace ℂ Y ((ρ g).restrict (hY g)) = LinearMap.trace ℂ Y (σ g)` | definitional equality |
| `w573381` | `P.M15249 63` | `set v : X := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g (y : X) with w573381` | defining equation of the averaged vector $v$ |
| `w482259` | `P.M15249 64` | `v ∈ Y` | the average lies in $Y$ |
| `w660710` | `P.M15249 65–69` | `∀ h, ρ h v = v` | the average is fixed |
| `w961853` | `P.M15249 71–72` | `(Submodule.Quotient.mk (⟨v, w482259⟩ : Y) : Y ⧸ U') = 0` | the averaged class vanishes |
| `w120694` | `P.M15249 73–75` | `(⟨v, w482259⟩ : Y) = (Fintype.card G : ℂ)⁻¹ • ∑ g, σ g y` | the average computed inside $Y$ |
| `w062960` | `P.M15249 76–77` | `∀ g, (Submodule.Quotient.mk (σ g y) : Y ⧸ U') = Submodule.Quotient.mk y` | the class of $y$ is fixed |

#### Passage 1: the quotient character (`P.M15249 31–55`)

1. Restrict $\rho$ to $Y$ by `w099778 ρ Y hY` and call the restriction $\sigma$ (`P.M15249 40`).
   Define $U'=U.\mathrm{comap}\;Y.\mathrm{subtype}$ (`P.M15249 41`).
2. Stability of $U$ gives $U'\le U'.\mathrm{comap}\;\sigma(g)$ for every $g$.
   This is `w372342` (`P.M15249 42`).
3. The witness space is $W=Y\mathbin{/}U'$ with its inferred instances.
   The witness representation is `w468125 σ U' w372342` (`P.M15249 43`).
4. Apply `w238218` (`P.M05420 12–15`) to $\sigma(g)$, $U'$ and `w372342 g` (`P.M15249 42`).
   The resulting instance `w592256` (`P.M15249 45`) gives

   $$
   \operatorname{tr}_Y(\sigma(g))
   =\operatorname{tr}_{U'}\bigl(\sigma(g)|_{U'}\bigr)
   +\operatorname{tr}_{Y/U'}\bigl(\overline{\sigma(g)}\bigr).
   $$

5. Since $U\le Y$, `Submodule.comapSubtypeEquivOfLe hUY` identifies $U'$ with $U$.
   `w757708` uses `LinearMap.trace_conj'` to identify the trace on $U$ with the trace on $U'$ (`P.M15249 46–49`).
6. The two `w800957` terms are unfolded with `dif_pos` at the stability proofs `hY g` and `hU g`, and `w757708` is rewritten in (`P.M15249 50`).
7. `w149527` (`P.M15249 51`) is the definitional equality between the trace of the restricted operator and the trace of $\sigma(g)$.
   Rewriting it and `w592256`, simplifying `Representation.character`, and normalizing the resulting ring expression closes the character identity by `rfl` (`P.M15249 52–55`).
   The proved identity is

   $$
   \chi_{\rho'}(g)=\operatorname{tr}_Y\bigl(\rho(g)|_Y\bigr)-\operatorname{tr}_U\bigl(\rho(g)|_U\bigr).
   $$

#### Passage 2: the invariant space vanishes (`P.M15249 56–81`)

1. Rewrite the zero-dimensional goal as equality of the invariant submodule with $\bot$, then as elimination of every invariant vector.
   For $w$ in the invariant submodule, `hw'` unpacks fixedness under every quotient operator (`P.M15249 57–60`).
2. Choose $y\in Y$ with $w=[y]$ by `Submodule.Quotient.mk_surjective` (`P.M15249 61`).
3. The complex cast of $\#G$ is nonzero by `Nat.cast_ne_zero` and `Fintype.card_ne_zero` (`hc`, `P.M15249 62`).
   This nonzero hypothesis is what later allows `inv_mul_cancel₀`.
4. Set $v$ to the average, with defining equation `w573381` (`P.M15249 63`):

   $$
   v=\frac{1}{\#G}\sum_{g\in G}\rho(g)y.
   $$

   Each summand $\rho(g)y$ lies in $Y$ by `hY`.
   Hence `w482259` shows $v\in Y$, since $Y$ is closed under sums and scalar multiplication (`P.M15249 64`).
5. Reindexing the finite sum by left multiplication by $h$ gives $\rho(h)v=v$ for every $h$.
   This is `w660710` (`P.M15249 65–69`).
   Hence `hinv` applies, so $v\in U$ (`hvU`, `P.M15249 70`).
6. Since $v\in U$, the class of $\langle v,w482259\rangle$ in $Y\mathbin{/}U'$ is zero.
   This is `w961853` (`P.M15249 71–72`).
7. Inside $Y$, the same average is $(\#G)^{-1}\sum_g\sigma(g)y$ (`w120694`, `P.M15249 73–75`).
   Invariance of $w$ gives $[\sigma(g)y]=[y]$ for every $g$ (`w062960`, `P.M15249 76–77`).
8. Substitute `w120694` (`P.M15249 73–75`) into `w961853` (`P.M15249 71–72`) and push the quotient map through the scalar sum.
   Using `w062960` (`P.M15249 76–77`), `Finset.sum_const` and `Finset.card_univ` gives $(\#G)^{-1}\cdot(\#G\cdot[y])=0$, where the inner scalar is a natural number (`P.M15249 78–79`).
   `Nat.cast_smul_eq_nsmul` turns it into a complex scalar and `smul_smul` gives $((\#G)^{-1}\cdot\#G)\cdot[y]=0$.
   Cancellation by `inv_mul_cancel₀ hc` and `one_smul` leaves $[y]=0$ (`P.M15249 80`).
9. Since $w=[y]$, this proves $w=0$ (`P.M15249 81`).

A fixed **class** $[y]$ may have a representative $y$ that moves under the group action.
The average $v$ is a genuine fixed vector with $[v]=[y]$, so `hinv` applies to it.

**Traced and cited inputs.** The statement and the local proof steps above are traced directly in `P.M15249 31–81`.
The project-local theorem `w238218` is cited at `P.M15249 45`.
Its statement is read at `P.M05420 12–15`, as [`trace_eq_restrict_add_quotient`](../Edition/P/Zeta/T/TraceDecompositionAlongSubspaces.lean#L17-L37).
For an endomorphism $f$ of a finite-dimensional complex space $X$ and a submodule $U$ with $f(U)\subseteq U$, it states $\operatorname{tr}_X(f)=\operatorname{tr}_U(f|_U)+\operatorname{tr}_{X/U}(\bar f)$.
Its proof (`P.M05420 16–32`) runs as follows.

1. Choose a basis `basisU` of $U$ and a basis `bQ` of $X\mathbin{/}U$ with `Module.Free.chooseBasis` (`P.M05420 17–18`).
   `Module.Basis.sumQuot` combines them into a basis `b` of $X$ indexed by the disjoint union of the two index types (`P.M05420 19`).
2. Rewrite all three traces as matrix traces in these bases with `LinearMap.trace_eq_matrix_trace` (`P.M05420 20–21`).
   Unfolding `Matrix.trace` and `Matrix.diag` and applying `Fintype.sum_sum_type` splits the diagonal sum for $X$ into its $U$ part and its quotient part (`P.M05420 22`).
   `congr 1` reduces the goal to two equalities of sums (`P.M05420 23`). In each branch `Finset.sum_congr` reduces the comparison to one diagonal entry (`P.M05420 24, 29`).
3. On a $U$ index $i$, invariance gives $f(\mathrm{basisU}\ i)\in U$ (`P.M05420 25`).
   `Module.Basis.sumQuot_inl` identifies the basis vector, and `Module.Basis.sumQuot_repr_inl_of_mem` identifies the $i$th coordinate of the image in `basisU` with its `Sum.inl i` coordinate in `b` (`P.M05420 26–27`).
   The diagonal entry is therefore the corresponding entry of the matrix of $f|_U$ (`P.M05420 28`).
4. On a quotient index $j$, `Module.Basis.sumQuot_repr_inr` computes the `Sum.inr j` coordinate of a vector by projecting it to $X/U$ and taking its $j$th coordinate in `bQ` (`P.M05420 29–30`).
   By `Module.Basis.sumQuot_inr`, the class of `b (Sum.inr j)` is `bQ j`. Thus `Submodule.mapQ_apply` identifies the class of the image under $f$ with the image of `bQ j` under $\bar f$ (`P.M05420 31–32`).
   The diagonal entry is therefore the corresponding entry of the matrix of $\bar f$.

The definitions `w099778` and `w468125` are read at `P.M15249 14–25`.
The project-local definition `w800957` is read at `P.M70825 34–35`. It is unfolded, not used as a hidden proof input.

**Unexpanded external names.** The proof also uses standard Mathlib lemmas about traces, quotient modules, finite sums and scalar cancellation.
They include `LinearMap.trace_conj'`, `Submodule.comapSubtypeEquivOfLe`, `Representation.character`, `Representation.mem_invariants`, `Submodule.finrank_eq_zero`, `eq_bot_iff`, `Submodule.mem_bot`, `Submodule.Quotient.mk_surjective`, `Nat.cast_ne_zero`, `Fintype.card_ne_zero`, `Submodule.Quotient.mk_eq_zero`, `Equiv.sum_comp`, `Equiv.mulLeft`, `Finset.sum_const`, `Finset.card_univ`, `Nat.cast_smul_eq_nsmul`, `smul_smul`, `inv_mul_cancel₀`, `one_smul`, `Module.Free.chooseBasis`, `Module.Basis.sumQuot`, `LinearMap.trace_eq_matrix_trace`, `Fintype.sum_sum_type`, `Finset.sum_congr`, `Module.Basis.sumQuot_inl`, `Module.Basis.sumQuot_repr_inl_of_mem`, `Module.Basis.sumQuot_repr_inr`, `Module.Basis.sumQuot_inr` and `Submodule.mapQ_apply`.
They are cited as black-box rewriting inputs and are not expanded here.

## C. The quotient of two zeta functions

`w778041` (`P.M13345 110–123`) uses `w070653` (`P.M19830 11–27`) to embed the tower $k\subseteq K$ in a common normal closure $M$.
By `P.M29580 42–49`, $H_K\le H_k$. Thus $U_{H_k}\subseteq U_{H_K}$.
`w224306` (`P.M13345 22–31`) takes the quotient

$$
V=U_{H_K}/U_{H_k},\qquad \chi_V=\pi_{H_K}-\pi_{H_k}.
$$

The fixed functions are constant and already lie in $U_{H_k}$. Applying the analytic input and adding $\mathcal L(\pi_{H_k},s)$ to $\mathcal L(\chi_V,s)$ gives the desired product identity after exponentiating.
`Statements.DedekindConjectureProvedC 8–32` contains several tactic alternatives. With the type of `w715011` in view, the order $k,K$ and symmetry of the equation suffice.

## E. Why the intersection factor has a plus sign

`w233032` (`P.M13345 125–142`) starts with $K_1,K_2$ in a number field $M_0$, passing to a Galois overfield $M$.
Write $H_i=H_{K_i}$, $J=\langle H_1,H_2\rangle$ and $I=H_1\cap H_2$.
`P.M86696 11–38` checks that the fixing subgroup of the compositum is $I$ and that of the intersection is $J$.
The second equality uses the Galois correspondence in $M$. The subgroup join means the subgroup generated by both subgroups, even when they do not commute.

`w237447` (`P.M13345 33–54`) takes

$$
V=U_I/(U_{H_1}+U_{H_2}).
$$

The denominator lies in $U_I$ and contains every constant function.
Trace additivity in `P.M81087 34–36` gives the character of the sum as $\pi_{H_1}+\pi_{H_2}-\pi_J$, since the intersection of the two subspaces is $U_J$.
Subtracting this from $\pi_I$ gives

$$
\chi_V=\pi_I+\pi_J-\pi_{H_1}-\pi_{H_2}.
$$

The term $\pi_J$ restores the overlap counted twice. Exponentiating the corresponding sum of series gives the four zeta factors.

**Check with a biquadratic extension.** Take $K_1=\mathbb Q(\sqrt2)$ and $K_2=\mathbb Q(\sqrt3)$ inside their compositum.
The group has order four, $I$ is trivial and $J=G$. At the identity the character equals $4+1-2-2=1$.
If instead $K_1\subseteq K_2$, the quotient space vanishes because the two spaces of coset functions are nested. In that case $f=1$ works.

### Two conjugate cubic fields leave the sign character

Let $a=\sqrt[3]{2}$ be real and $\omega$ a primitive cube root of unity.
Take $K_1=\mathbb Q(a)$ and $K_2=\mathbb Q(\omega a)$. Together they
generate the splitting field $M=\mathbb Q(a,\omega)$ of $X^3-2$.
It has degree six since $X^3-2$ is Eisenstein at $2$ and $\omega$ is
nonreal. Thus $G$ permutes the three roots as $S_3$.

The two point stabilizers $H_1,H_2$ have order two and intersect trivially.
Their set product has only four elements, but the two transpositions
generate all six permutations. This is why
[`embedded_fixing_inf`](../Edition/P/Zeta/E/EmbeddedFixingSubgroupLattice.lean#L33-L43)
(`P.M86696 28–38`) uses the subgroup **join**. It gives $K_1\cap K_2=\mathbb Q$.

Each $\pi_{H_i}$ counts fixed roots. Indeed, $H_i x$ corresponds to
$x^{-1}$ applied to the chosen root, so right multiplication by $g$
acts on the roots by $g^{-1}$. For $I$ the cosets are singletons, so
only the identity fixes any. For $J$ there is just one coset, fixed
by every permutation. Substituting these counts into
[`exists_rep_inclusion_exclusion`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L39-L60)
([`P.M13345 33–54`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M13345.lean#L33-L54))
gives the full character.

| Type of $g$ | $\pi_I$ | $\pi_J$ | $\pi_{H_1}$ | $\pi_{H_2}$ | $\chi_V$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Identity | 6 | 1 | 3 | 3 | 1 |
| Transposition | 0 | 1 | 1 | 1 | $-1$ |
| Three-cycle | 0 | 1 | 0 | 0 | 1 |

The quotient is the sign representation. On the two cosets of $A_3$,
even permutations fix both cosets and odd permutations exchange them.
Hence $\chi_V+\pi_G=\pi_{A_3}$. The fixed field of $A_3$ is
$\mathbb Q(\omega)$ since cycling the three roots preserves their
successive ratio $\omega$. Thus
[`dedekindZeta_intermediate_eq_exp`](../Edition/P/Zeta/D/DedekindZetaQuotients.lean#L96-L101)
(`P.M13345 90–95`) identifies the entire factor from E on $\Re s>1$ by
$f(s)\zeta_{\mathbb Q}(s)=\zeta_{\mathbb Q(\omega)}(s)$.

### Returning to the algebraic closure

[The transport lemma](../EntryPoints/project-zeros/DedekindConjectureE.lean#L19-L36) matches ideals of each norm through a ring equivalence.
`Statements.DedekindConjectureProvedE 11–28` obtains norm preservation by comparing the finite quotient rings. This gives equality of the defining coefficients of both zeta functions.

[The normal closure argument](../EntryPoints/project-zeros/DedekindConjectureE.lean#L38-L59) takes the normal closure of $K_1K_2$ inside the given algebraic closure.
`Statements.DedekindConjectureProvedE 30–51` restricts both fields to this finite ambient field, applies the intermediate-field result and identifies both join and meet after lifting.
The first route in `Statements.DedekindConjectureProvedE 87–99` has the required types after reversing the equality.
The additional routes via subfields or complex embeddings are tactic alternatives. They impose no extra hypotheses.

## Line-anchored passage translation: the regrouping of the local series

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-zeros, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-zeros P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

The question is the analytic equality behind the first route above: the Dirichlet
series over `ℚ` of the induced class function equals the series over `K` of the
original one, for `Re s > 1`. The proof regroups one convergent sum along a map that forgets which prime of
`K` one came from, keeping only the rational prime below it and a power index.
Ramified primes are not excluded at any point. Residue degrees determine the index shift. The local Frobenius average
accounts for all lifts, including those at ramified primes.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w677200` | `P.M62316:82–84` | `theorem w677200 [Algebra K M] [IsGalois K M] (φ : Gal(M/K) → ℂ) {s : ℂ} (hs : 1 < s.re) : w258296 (K := ℚ) (w376962 (w229611 K M) (w303974 φ)) s = w258296 φ s` | the series over `ℚ` of the induced function equals the series over `K`: reading name `series_induction_eq` |
| `w258296` | `P.M82919:34–35` | `def w258296 (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ := ∑' vj, w365565 φ s vj` | the logarithmic Dirichlet series over `K`, summed over pairs (prime, index): reading name `artinLogSeries` |
| `w365565` | `P.M82919:30–32` | `def w365565 (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ := w008144 φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) / ((vj.2 : ℂ) + 1)` | one local term: Frobenius average at `(v, j+1)`, times the norm power, divided by `j+1` |
| `w008144` | `P.M82919:27–28` | `def w008144 (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ := (∑ᶠ x ∈ w856676 (L := L) v j, φ x.2) / ((w856676 (L := L) v j).ncard : ℂ)` | the average of `φ` over the Frobenius pairs at `(v, j)` |
| `w856676` | `P.M82919:23–25` | `{x \| x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧ ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}` | primes of `L` above `v` together with a Galois element acting as the `j`th Frobenius power modulo the prime |
| `w376962` | `P.M41277:20–21` | `noncomputable def w376962 (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ := (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0` | induction of a class function from a subgroup `H` to the ambient group |
| `w229611` | `P.M82919:42–43` | `def w229611 : Subgroup Gal(L/ℚ) where carrier := {σ \| ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}` | the subgroup fixing `K` pointwise inside `Gal(M/ℚ)` |
| `w303974` | `P.M82919:74–75` | `def w303974 (φ : Gal(L/K) → ℂ) (h : w229611 K L) : ℂ := φ (w648734 h)` | `φ` read on the subgroup fixing `K`, through the identification of that subgroup with `Gal(M/K)` |
| `w979190` | `P.M62316:55–56` | `private def w979190 (vj : HeightOneSpectrum (𝓞 K) × ℕ) : HeightOneSpectrum (𝓞 ℚ) × ℕ := (v746011 vj.1, w775276 vj.1 * (vj.2 + 1) - 1)` | the regrouping map: rational prime below `v`, and power index `f_v (j+1) − 1` |
| `v746011` | `P.M62316:35–37` | `private def v746011 (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 ℚ) := ⟨v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)), ..., w716101 v⟩` | the rational prime below a prime of `K`, by contraction of ideals |
| `w924382` | `P.M62316:39–45` | `∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm v.asIdeal = Ideal.absNorm (v746011 v).asIdeal ^ f` | the norm of `v` is a positive power of the norm of the prime below it |
| `w775276` | `P.M62316:52–53` | `private def w775276 (v : HeightOneSpectrum (𝓞 K)) : ℕ := (w924382 v).choose` | the residue degree `f_v` of `v` over `ℚ`, chosen once and for all |
| `w411646` | `P.M62316:58–61` | `w979190 (v, j) = (p, m) ↔ v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ j + 1 ∧ Ideal.absNorm v.asIdeal ^ (j + 1) = Ideal.absNorm p.asIdeal ^ (m + 1)` | the fibers of the regrouping map, in norm terms |
| `w425004` | `P.M40476:16–22` | `w008144 (K := ℚ) (w376962 (w229611 K M) (w303974 φ)) p n / n = ∑ᶠ vj ∈ {vj \| vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧ Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n}, w008144 φ vj.1 vj.2 / vj.2` | the local identity over `ℚ`: induced Frobenius average equals the sum over `K`-primes in the fiber |
| `w133070` | `P.M24581:171–172` | `theorem w133070 (φ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) : Summable (w365565 φ s)` | the local series converges absolutely for `Re s > 1` |
| `w628934` | `P.M62316:21–25` | `private lemma w628934 {a b k n : ℕ} (h : a ^ k = b ^ n) (s : ℂ) : (a : ℂ) ^ (-((k : ℂ) * s)) = (b : ℂ) ^ (-((n : ℂ) * s))` | equal norm powers give equal complex powers |
| `w411799` | `P.M62316:15–19` | `private lemma w411799 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm v.asIdeal` | every nonzero prime ideal has norm at least `2` |

### The regrouping map and its fibers (`P.M62316:29–78`)

Every prime `v` of `K` contracts to a nonzero prime of `ℚ`. The contraction is
not the zero ideal because a nonzero element of the ideal is integral over `ℤ`
(`w716101`, `P.M62316:29–33`), and `v746011` (`P.M62316:35–37`) packages the
contraction as a rational prime. Its norm divides in the cleanest possible way:
`w924382` (`P.M62316:39–45`) gives `f ≥ 1` with
`absNorm v = absNorm (rational prime below v) ^ f`, by Mathlib's
`Ideal.absNorm_pow_inertiaDeg` with `f` the inertia degree. The positivity is
proved by contradiction. If `f = 0` then `absNorm v = 1`, contradicting
`w411799`. The chosen exponent is `w775276 v`, the residue degree of `v` over
`ℚ` (`P.M62316:52–53`).

The regrouping map is then

```lean
w979190 (v, j) = (v746011 v, w775276 v * (j + 1) − 1)        -- P.M62316:55–56
```

An index shift to `1`-based exponents hides inside it. Lemma `w411646`
(`P.M62316:58–78`) characterizes the fibers: `(v, j)` maps to `(p, m)` if and
only if `v` lies over `p` and
`absNorm v ^ (j + 1) = absNorm p ^ (m + 1)`. The backward direction uses
`w924382` and injectivity of positive powers (`Nat.pow_right_injective` at the
norm of the prime below, which is at least `2` by `w411799`). Since
`absNorm v = absNorm p ^ (w775276 v)` for `v` over `p`, the fiber condition
says `(m + 1) = w775276 v * (j + 1)`. Read in the other direction: the fiber
over `(p, m)` consists of the pairs `(v, j)` with `v` over `p` and
`w775276 v` dividing `m + 1`, with `j + 1` the quotient.

### The fiber identity (`P.M62316:85–171`)

The proof is organized around one identity, `key` at `P.M62316:85–88`: for
every rational pair `c = (p, m)`,

```lean
∑' b : w979190 ⁻¹' {c}, w365565 φ s b = w365565 (w376962 (w229611 K M) (w303974 φ)) s c
```

with the series on the left over `K` and the term on the right over `ℚ`. Fix
`(p, m)`. Membership in the fiber is `hmem` (`P.M62316:89–94`), which is
`w411646` restated for the preimage of the singleton.

**The fiber is finite** (`P.M62316:95–115`). The norm equation bounds both
coordinates. The prime `v` ranges over ideals of norm at most
`absNorm p ^ (m + 1)`, a finite set (`Ideal.finite_setOfPred_absNorm_le`),
pulled back along the injective identification of height-one primes with prime
ideals (`HeightOneSpectrum.ext`). The index satisfies
`j ≤ j + 1 ≤ 2 ^ (j + 1) ≤ absNorm v ^ (j + 1) = absNorm p ^ (m + 1)`, using
`absNorm v ≥ 2`. A product of two finite sets contains the fiber.

**Every term in the fiber has a common factor** (`P.M62316:116–126`). For
`b = (v, j)` in the fiber, unfolding `w365565` gives the Frobenius average
`w008144 φ v (j + 1)`, divided by `j + 1`, times
`(absNorm v : ℂ) ^ (-((j + 1) * s))`. By the fiber equation and `w628934`, that
complex power equals `(absNorm p : ℂ) ^ (-((m + 1) * s))`, which does not
depend on `b`. The cast bookkeeping between `((j + 1 : ℕ) : ℂ)` and
`(j : ℂ) + 1` is closed by `push_cast` and `ring`.

**The shift to positive exponents** (`P.M62316:127–161`). The local lemma
`w425004` is stated with the second index at least `1`, while the fiber is
indexed from `0`. The set equality `hS` (`P.M62316:127–142`) identifies the
`w425004` index set at `n = m + 1` with the image of the fiber under
`(v, j) ↦ (v, j + 1)`. The forward direction uses `j − 1` and
`Nat.sub_add_cancel` at the hypothesis `1 ≤ j`. The map is injective
(`hinj`, `P.M62316:143–148`). Then `h1` (`P.M62316:149–155`) turns the fiber
tsum into a finsum over the fiber set, using finiteness through
`tsum_eq_finsum` and `Set.support_indicator_subset`. Finally `h2`
(`P.M62316:156–161`) reindexes that finsum along the shift by
`finsum_mem_image`, applied to the injective map.

**Apply the local identity** (`P.M62316:162–171`). At line 162,
`hloc := w425004 φ p (m + 1) (by omega)` says that the induced Frobenius
average at `(p, m + 1)`, divided by `m + 1`, equals the finsum produced above.
The rewrite at line 163 uses `tsum_congr` for the common factor,
`tsum_mul_right` to factor it out, then `h1`, `h2`, and `← hS`. Rewriting
backwards with `hloc` replaces the finsum by the induced average divided by
`m + 1`. Unfolding `w365565` on the right and closing the cast arithmetic
gives exactly the right side of `key`. In the reading edition the facing lemma
is `averageFrobeniusValue_over_rational_prime`
(`Edition/P/Zeta/F/FrobeniusAverageOverRationalPrimes.lean:21`).

### Regrouping the sum (`P.M62316:172–175`) and ramified primes

Summability `w133070` (`P.M24581:171–172`) gives a `HasSum` for the series over
`K`. The Mathlib lemma `HasSum.tsum_fiberwise` regroups it along `w979190`:
the sum over `K`-pairs equals the sum over `ℚ`-pairs of fiber sums. Rewriting
the fiber function by `funext key` replaces each fiber sum by the induced
local term over `ℚ` (`P.M62316:173–174`). The tsum equality of that `HasSum`
is the theorem (`P.M62316:175`). The reading edition is
`series_induction_eq` at
`Edition/P/Zeta/I/InductionOfLocalFactorSeries.lean:87`.

Ramification never needs a separate case, for a structural reason. The
regrouping map is defined on all pairs `(v, j)`. Every prime `v` of `K` has a
rational prime below it (`v746011`, no exceptions), and every such `v` has a
residue degree `w775276 v ≥ 1` (`w924382`). A prime with residue degree above
`1` contributes to fibers at power indices divisible by that degree, with the
index `j` adjusted by the quotient. That is the fiber condition
`(m + 1) = w775276 v * (j + 1)` from `w411646`. Splitting into ramified and
unramified primes would only partition each fiber. The local side matches
this: `w425004` (`P.M40476:16–22`) assumes only `1 ≤ n`. Its statement sums
over all pairs `(v, j)` over `p` satisfying the norm equation, with no
unramified restriction, so ramified primes are already inside the average it
compares.

### Upstream results used here

The regrouping argument uses the following results. We trace the summability
estimate here and unpack the local Frobenius identity in the next section.

- The local identity `w425004` (`P.M40476:16–22`, proof from line 23 to the end
  of that module). This is the one substantive arithmetic input: it compares
  Frobenius averages in `M` over `ℚ` with averages over `K`. Its statement is
  read and used exactly as quoted.
- Summability `w133070` (`P.M24581:171–174`), used at `P.M62316:172`, read as
  [`summable_artinLogTerm`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L177-L180).
  For $\Re s>1$, compare the norm of each term with
  $(\sum_g \|\varphi g\|) \cdot \mathrm{absNorm}(v)^{-\Re s} \cdot 2^{-j}$ at $(v, j)$.
  The comparison uses the following estimates.
  1. The term bound is [`norm_artinLogTerm_le`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L124-L152)
     (`P.M24581:118–146`). For $1 \le \tau \le \Re s$ it gives
     $\|\mathrm{artinLogTerm}\ \varphi\ s\ (v,j)\| \le (\sum_g \|\varphi g\|)(\mathrm{absNorm}(v)^{-\tau} 2^{-j})$.
     Unfolding the term and taking norms turns the complex power into
     $\mathrm{absNorm}(v)^{-(j+1)\Re s}$ by `norm_absNorm_cpow_eq` (`P.M24581:110–116`),
     and the denominator into $j+1$.
     The Frobenius average is at most $\sum_g \|\varphi g\|$ by
     [`norm_averageFrobeniusValue_le`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L30-L47)
     (`P.M24581:24–41`). Replacing $\Re s$ by $\tau$ only grows the power, and
     [`rpow_neg_succ_mul_le_geometric`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L73-L86)
     (`P.M24581:67–80`) gives $x^{-(j+1)\tau} \le x^{-\tau} 2^{-j}$ for $x \ge 2$ and $\tau \ge 1$.
     Here $x = \mathrm{absNorm}(v) \ge 2$ by
     [`two_le_place_absNorm`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L68-L71)
     (`P.M24581:62–65`). The last step absorbs the factor $1/(j+1) \le 1$.
  2. The majorant sums by
     [`summable_absNorm_rpow_geometric`](../Edition/P/Zeta/A/ArtinLogSeriesAnalyticBounds.lean#L105-L114)
     (`P.M24581:99–108`). For $\sigma > 1$ the majorant, apart from its constant factor, is a product of two nonnegative summable functions.
     Summability of $\mathrm{absNorm}(v)^{-\sigma}$ over the height-one primes comes from
     `ZeroEstimates.summable_abs_norm_neg_rpow`, restricted along the injective map to nonzero ideals.
     Summability of $2^{-j}$ is `summable_geometric_two`. `Summable.mul_of_nonneg` combines them.
  3. The comparison closes at $\tau = \sigma = \Re s$ (`P.M24581:173–174`).
     `Summable.of_norm_bounded` takes the majorant scaled by $\sum_g \|\varphi g\|$
     and the term bound at `hs.le` and `le_rfl`.

  The ideal-norm input is
  [`summable_abs_norm_neg_rpow`](../Edition/P/ZeroEstimates/I/IdealCountsAndDedekindZetaSeries.lean#L74-L90)
  (`w366413`, `P.M58920`). It regroups the nonzero ideals by their norm,
  using `Equiv.sigmaFiberEquiv`. Each fiber is finite
  ([`instFiniteNonzeroIdealsOfNorm`](../Edition/P/ZeroEstimates/I/IdealCountsAndDedekindZetaSeries.lean#L51-L56)),
  so each fiber sum is a finite sum.

  On the fiber over $n\ge1$ every term equals $n^{-\sigma}$. The fiber has
  the same count as all ideals of norm $n$
  ([`card_nonzero_ideals_eq`](../Edition/P/ZeroEstimates/I/IdealCountsAndDedekindZetaSeries.lean#L58-L65)).
  The fiber sum is therefore that count times $n^{-\sigma}$. The fiber over
  $0$ is empty, since a nonzero ideal has positive norm.

  Those fiber sums are the norms of the terms of the ideal-count L-series.
  That series is summable by
  [`lseriesSummable_ideal_count`](../Edition/P/ZeroEstimates/I/IdealCountsAndDedekindZetaSeries.lean#L35-L41).
  Its proof uses convergence of the averaged ideal count
  ([`tendsto_ideal_count_average`](../Edition/P/ZeroEstimates/I/IdealCountsAndDedekindZetaSeries.lean#L20-L33)),
  which rests on Mathlib's `Ideal.tendsto_norm_le_div_atTop₀`.
  `LSeriesSummable_of_sum_norm_bigO_and_nonneg` then gives summability for
  $\sigma>1$. Nonnegativity lets `summable_sigma_of_nonneg` reassemble the
  fibers into summability over all nonzero ideals.
- The contraction machinery inside `w924382` (`P.M62316:39–50`), read as
  [`absNorm_eq_pow_contraction`](../Edition/P/Zeta/I/InductionOfLocalFactorSeries.lean#L44-L55).
  It rests on two steps.
  1. The contraction is nonzero. [`comap_ring_of_integers_ne_bot`](../Edition/P/Zeta/I/InductionOfLocalFactorSeries.lean#L34-L38)
     (`w716101`, `P.M62316:29–33`) picks a nonzero $x$ in the prime ideal of $v$
     by `Submodule.exists_mem_ne_zero_of_ne_bot`. The element $x$ is integral over
     $\mathbb Z$ by `RingOfIntegers.isIntegral`, hence integral over
     $\mathcal O_{\mathbb Q}$ by `IsIntegral.tower_top`. Then
     `Ideal.comap_ne_bot_of_integral_mem` gives that the contraction of the ideal
     to $\mathcal O_{\mathbb Q}$ is not $\bot$. With primality from `v.isPrime`,
     [`rationalPrimeBelow`](../Edition/P/Zeta/I/InductionOfLocalFactorSeries.lean#L40-L42)
     (`v746011`, `P.M62316:35–37`) packages the contraction as a height-one prime
     of $\mathbb Q$.
  2. The norm is a power of the norm below. The proof first registers
     `Module.Finite (𝓞 ℚ) (𝓞 K)`, from finiteness over $\mathbb Z$ by
     `Module.Finite.of_restrictScalars_finite`, and the `LiesOver` instance for
     the prime of $v$ over its contraction, which holds by `rfl`. Mathlib's
     `Ideal.absNorm_pow_inertiaDeg` (`P.M62316:44`) then gives
     $\mathrm{absNorm}(\mathrm{rationalPrimeBelow}\ v)^{\mathrm{inertiaDeg}}=\mathrm{absNorm}(v)$,
     and the proof uses `e.symm` with $f$ equal to that inertia degree. It proves $f\ge1$ by
     contradiction. If $f=0$, the same equation gives $\mathrm{absNorm}(v)=1$.
     That contradicts `w411799` (`P.M62316:15–19`), read as
     [`two_le_abs_norm5`](../Edition/P/Zeta/I/InductionOfLocalFactorSeries.lean#L20-L24):
     the norm is not $0$, since the ideal is not $\bot$, and not $1$, since the
     ideal is not $\top$.
- The counting inside `w008144`: the average is over the Frobenius pairs
  `w856676` (`P.M82919:23–28`) in the extension `M/K`. How those pairs are
  counted is traced in the unpacking section below (`P.M21485`).
- The induced class function algebra `w376962` is used at its definition
  (`P.M41277:20–21`) in this passage. Its manipulation inside `w425004` is
  traced in the conjugation-averaging paragraph of the unpacking section below.
<!-- passage-translation:end -->

## Unpacking the local Frobenius-average identity (`w425004`, `P.M40476`)

This is the substantive arithmetic input left as a black box above.
[`averageFrobeniusValue_over_rational_prime`](../Edition/P/Zeta/F/FrobeniusAverageOverRationalPrimes.lean#L21-L27)
(`P.M40476 16–22`) states, for $[M:\mathbb Q]$ Galois, $[M:K]$ Galois, an arbitrary
$\varphi:\mathrm{Gal}(M/K)\to\mathbb C$, a rational prime $p$ and $1\le n$: $\mathrm{avg}_{\mathbb
Q}(\mathrm{Ind}_{H}^{G}\varphi,p,n)/n$ equals the finsum over pairs $(v,j)$ with $v\mid p$ in $K$, $1\le j$ and
$\mathrm{absNorm}(v)^j=\mathrm{absNorm}(p)^n$ of $\mathrm{avg}_K(\varphi,v,j)/j$. No $s$, summability, or unramified
hypothesis occurs; $1\le n$ legitimizes the division.

The proof (`P.M40476 23–211`) sets $X=\mathrm{pairs}_{\mathbb Q}(p,n)$ in $M$, $H=\mathrm{Fix}_K$ in
$\mathrm{Gal}(M/\mathbb Q)$, $g(\sigma)=\varphi(\sigma)$ if $\sigma\in H$ (read in $\mathrm{Gal}(M/K)$) and $0$
otherwise, and $S$ the index set on the right (`P.M40476 24–30`). Both $X$ and $S$ are finite: $X$ by finiteness of
Frobenius pairs ([`P.M75049 13–18`](../Edition/P/Zeta/R/RelativeRationalGaloisTransfer.lean#L19-L24)), and $S$ because
$v$ ranges over the finitely many primes above $p$ and $j\le\mathrm{absNorm}(p)^n$ via
$j\le2^j\le\mathrm{absNorm}(v)^j=\mathrm{absNorm}(p)^n$, using $2\le\mathrm{absNorm}(v)$ (`P.M40476 31–37`; the norm
bound is [`P.M75049 89–92`](../Edition/P/Zeta/R/RelativeRationalGaloisTransfer.lean#L95-L98)).

**Conjugation averaging (`hA`, `P.M40476 38–74`).** The induced value sums over all conjugating elements
$\tau\in\mathrm{Gal}(M/\mathbb Q)$ (the definition at `P.M41277 20–21`). The key point is that $X$ is invariant under
simultaneous conjugation $(Q,\sigma)\mapsto(Q^{\tau},\tau^{-1}\sigma\tau)$, by
[`conj_mem2`](../Edition/P/Zeta/R/RelativeRationalGaloisTransfer.lean#L36-L49) (`P.M75049 30–43`), so the inner sum
$\sum_{X}g(\tau^{-1}x_2\tau)$ is independent of $\tau$ (`key`, `P.M40476 41–65`, via `Finset.sum_nbij'` with the two
conjugating maps inverse to each other). The calculation at `P.M40476 66–74` — definitional unfolding of the
induction, then `Finset.sum_comm`, `key`, and `Finset.sum_const` — therefore extracts the factor
$(\#H)^{-1}\cdot\#\mathrm{Gal}(M/\mathbb Q)$. No double-coset quotient is ever formed: every $\tau$ is counted, and
invariance of $X$ is what makes the count collapse.

**Comparing the normalizations (`hC`, `P.M40476 75–128`).** For $(v,j)\in S$ the claim is
$(\#\mathrm{pairs}_M(v,j))^{-1}j^{-1} =(\#H)^{-1}\#\mathrm{Gal}(M/\mathbb Q)(\#X)^{-1}n^{-1}$ in $\mathbb C$. Choose
any prime $Q$ of $M$ over $v$ (`P.M40476 80–82`); then $Q$ lies over $p$ by contracting twice and using compatibility
of the ring-of-integers algebra maps (`P.M40476 83–84`). The upstream counting theorem
[`residue_card_pow_finrank_eq`](../Edition/P/Zeta/F/FrobeniusPairCounting.lean#L93-L107) (`P.M21485 88–102`), applied
at $(K,M,v,j,Q)$ and $(\mathbb Q,M,p,n,Q)$, gives $\mathrm{absNorm}(v)^{[M:K]}=c^{A}$ and
$\mathrm{absNorm}(p)^{[M:\mathbb Q]}=c^{x}$ for $c=\#(\mathcal O_M/Q)$, $A=\#\mathrm{pairs}_M(v,j)$, $x=\#X$ (after
`card_quot_eq_absNorm`). Eliminating $c$ with $\mathrm{absNorm}(v)^j=\mathrm{absNorm}(p)^n$ by
`Nat.pow_right_injective` at $\mathrm{absNorm}(p)\ge2$ yields the natural-number identity $n\cdot
x\cdot[M:K]=[M:\mathbb Q]\cdot A\cdot j$ (`P.M40476 106–112`). Nonvanishing of every cast factor is proved explicitly
— $x\ne0$ by an omega contradiction from $2\le2^{[M:\mathbb Q]} \le\mathrm{absNorm}(p)^{[M:\mathbb Q]}$ (`P.M40476
98–105`), $A\ne0$ and $j\ne0$ at `P.M40476 114–116`, $[M:K]>0$ as a finrank — and $\#H=[M:K]$ is
`card_fixingSubgroup_eq_finrank2` (`P.M75049 66–71`), cast to $\mathbb C$ and finished by `field_simp` and
`linear_combination` (`P.M40476 117–128`). Ramification enters only inside the cited counting theorem.
How that theorem counts the pairs is traced in the next paragraph.

**How the pairs are counted (`P.M21485`).** Fix a prime $Q$ of $M$ over $v$. Here $M$ plays the role of $L$ in the Lean lemma. Write $N(v)=\#(\mathcal O_K/v)$ and $N(Q)=\#(\mathcal O_M/Q)$.
An arithmetic Frobenius element $\sigma$ at $Q$ exists by `IsArithFrobAt.exists_of_isInvariant` (`P.M21485 49`).
Induction on $j$ shows that $\sigma^j$ satisfies $\sigma^j(y)\equiv y^{N(v)^j}\pmod Q$ for every $y\in\mathcal O_M$ ([`arithFrob_pow_congruence`](../Edition/P/Zeta/F/FrobeniusPairCounting.lean#L22-L32), `P.M21485 17–27`).

Two elements satisfying the same congruence differ by an inertia element.
If $g$ and $\tau$ both satisfy it, then $g\tau^{-1}$ lies in the inertia group at $Q$ ([`mul_inv_mem_inertia_of_congruence`](../Edition/P/Zeta/F/FrobeniusPairCounting.lean#L34-L38), `P.M21485 29–33`).
Multiplying a solution on the left by an inertia element gives another solution ([`inertia_mul_preserves_congruence`](../Edition/P/Zeta/F/FrobeniusPairCounting.lean#L40-L45), `P.M21485 35–40`).
So $g\mapsto g(\sigma^j)^{-1}$ is a bijection from the congruence set at $Q$ to the inertia group, with inverse $h\mapsto h\sigma^j$.
The two sets have the same cardinality ([`card_congruence_set_eq_card_inertia`](../Edition/P/Zeta/F/FrobeniusPairCounting.lean#L47-L63), `P.M21485 42–58`).
The proof uses maximality of $Q$, which follows from integrality of $\mathcal O_M$ over $\mathcal O_K$ and maximality of $v$ (`P.M21485 46–48`).

The pairs then split over the primes above $v$.
The pair set is equivalent to the disjoint union, over those primes $Q$, of the congruence set at $Q$.
The maps just regroup the prime, the automorphism and their witnesses. Both inverse identities hold by `rfl` (`P.M21485 67–73`).
Each fiber has cardinality equal to the ramification index of $v$ in $M$, by `Ideal.card_inertia_eq_ramificationIdxIn` (`P.M21485 74–81`).
If $g$ primes lie over $v$ and the ramification index is $e$, summing the fiber sizes gives $A=ge$ pairs ([`ncard_frobeniusPrimePairs_eq`](../Edition/P/Zeta/F/FrobeniusPairCounting.lean#L65-L89), `P.M21485 60–84`).

The cited counting theorem combines that count with two standard identities.
With $f$ the inertia degree, the degree formula gives $gef=[M:K]$.
The norm formula `Ideal.absNorm_pow_inertiaDeg` gives $N(v)^f=N(Q)$.
Consequently $N(v)^{[M:K]}=(N(v)^f)^{ge}=N(Q)^A$ (`P.M21485 94–102`).
For a ramified $Q$, the solutions form the full coset $I_Q\sigma^j$.
This accounts for the factor $e$ in the count.

**Regrouping $X$ by fibres over $K$ (`hD`, `P.M40476 129–202`).** The claim $\sum_X g=\sum_{(v,j)\in
S}\sum_{\mathrm{pairs}_M(v,j)}\varphi$ is proved by `Finset.sum_bij` sending
$((v,j),(Q,h))\mapsto(Q,\mathrm{toRationalGal}\,h)$ (`P.M40476 137`), after discarding summands with $x_2\notin H$
where $g=0$ (`P.M40476 132–135`). The maps `toRationalGal`/`toRelativeGal` identify $H$ with $\mathrm{Gal}(M/K)$ (`P.M75049
49–64`). In the forward direction, $Q$ over $v$ with the $K$-congruence maps to a pair over $\mathbb Q$ at $(p,n)$, the congruence
transported by equal action on $\mathcal O_M$, the quotient-card identity and the norm equation (`P.M40476 138–146`),
and $\mathrm{toRationalGal}\,h\in H$ keeps it in the filtered sum. For injectivity, $v=v'$ by `HeightOneSpectrum.ext` from
the contractions, $h=h'$ by `AlgEquiv.ext`, and $j=j'$ by `Nat.pow_right_injective` from the two norm equations
(`P.M40476 147–158`). For surjectivity, take $(Q,\sigma)\in X$ with $\sigma\in H$. The contraction $v=Q\cap\mathcal O_K$
is prime because $Q$ is prime, and nonzero because $p$ is nonzero (`P.M40476 162–172`). Thus $v\mid p$.
Since $\sigma$ fixes $\mathcal O_K$, the $\mathbb Q$-congruence at $(p,n)$ descends to
$z^{\#(\mathcal O_{\mathbb Q}/p)^n}-z\in v$ for all $z\in\mathcal O_K$ (`P.M40476
173–181`), and the upstream lemma
[`exists_residue_power_of_frobenius_fix`](../Edition/P/Zeta/R/ResidueFieldPowerMatching.lean#L21-L52) (`P.M24656
16–47`) produces $j$ with $\#(\mathcal O_K/v)^j=\#(\mathcal O_{\mathbb Q}/p)^n$. Its proof works in the residue
fields $k_p=\mathcal O_{\mathbb Q}/p$ and $k_v=\mathcal O_K/v$. With $q=\#k_p$ and $f=[k_v:k_p]$, a vector space count gives
$\#k_v=q^f$ (`P.M24656 29–32`). The congruence says that the $n$-th power of the $k_p$-Frobenius $x\mapsto x^q$
of $k_v$ fixes every residue class, so it is the identity (`P.M24656 33–42`). Frobenius has order exactly $f$, so
$f\mid n$ (`P.M24656 43–45`), and $j=n/f$ gives $(q^f)^{n/f}=q^n$ (`P.M24656 46–47`). Then $j\ge 1$ (excluding $j=0$) follows at `P.M40476
183–190` since $\mathrm{absNorm}(p)^n\ge2$. For the preimage $((v,j),(Q,\mathrm{toRelativeGal}\,\sigma))$, Lean checks the norm equation,
the $K$-congruence at $(v,j)$ and the identity `toRationalGal_toRelativeGal` (`P.M40476 191–198`).
The values agree by `dif_pos` and `toRelativeGal_toRationalGal` (`P.M40476
199–202`). Again no unramified condition appears: any $Q$ over $p$, ramified or not, contracts to some $v$ and lands
in exactly one fibre.

**Finiteness of the pairs (`P.M75049 13–18`).** The pair set sits inside a product of two finite sets.
The first factor is the set of primes of $\mathcal O_M$ lying over the given prime.
Finiteness of that set is `Algebra.QuasiFinite.finite_primesOver`.
The second factor is the whole Galois group, which is finite.
A pair maps to its prime, with the lying-over witness, and its automorphism.
So the pair set is a subset of a finite product, hence finite
([`finite_frobenius_pairs2`](../Edition/P/Zeta/R/RelativeRationalGaloisTransfer.lean#L19-L24)).

**Conjugation invariance (`P.M75049 30–43`).** Conjugating a pair sends the prime $P$ to $\tau(P)$ and the automorphism to $\tau\sigma\tau^{-1}$.
Lean realizes $\tau(P)$ as the comap of $P$ along $\tau^{-1}$. An element $y$ belongs to it exactly when $\tau^{-1}y\in P$, and the comap of a prime ideal is prime.
Its contraction to the base ring is unchanged.
Comaps compose, and $\tau$ fixes every element coming from the base field.
For the congruence, test at $\tau^{-1}y$ in the original prime.
Applying $\tau$ to that congruence gives the congruence at $y$ in the moved prime.
The power and the subtraction both commute with the action
([`conj_mem2`](../Edition/P/Zeta/R/RelativeRationalGaloisTransfer.lean#L36-L49)).

**The fixing subgroup count (`P.M75049 66–71`).** The fixing subgroup has the same size as $\mathrm{Gal}(M/K)$.
The map back sends a fixing element to the same automorphism read over $K$.
It is surjective because a $K$-automorphism, read over $\mathbb Q$, fixes $K$.
It is injective because both round trips are the identity on underlying maps.
So the two groups are in bijection.
Galois theory then gives $\#\mathrm{Gal}(M/K)=[M:K]$
([`card_fixingSubgroup_eq_finrank2`](../Edition/P/Zeta/R/RelativeRationalGaloisTransfer.lean#L72-L77)).

**Assembly (`P.M40476 203–211`).** Each term $\mathrm{avg}_K(\varphi,v,j)/j$ is rewritten by `hC` as the common
coefficient times the unnormalized pair sum (`hR`, `P.M40476 204–209`); factoring the coefficient out of the finsum,
applying `hD` backwards and `hA`, and unfolding the $\mathbb Q$-average gives the identity by `ring` (`P.M40476
210–211`). The proof of `w425004` in `P.M40476` uses the helpers traced above. They include residue-card
counting with its ramification-index count (`P.M21485`, under "How the pairs are counted") and residue-power matching
(`P.M24656 16–47`, in the regrouping step). Only library facts below them stay cited by statement.

## Follow the sources

All numbered modules here are in `Arithmetic_part12of14.tar.gz`. With the archive in the repository root, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-zeros P.M13345 | cat -n
```

The quotient passage `P.M15249 31–81` is translated in the section on fixed cosets above.
The regrouping in `P.M62316 82–175`, including ramified primes, is translated in the passage above.
