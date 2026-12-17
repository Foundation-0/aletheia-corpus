# Effective Subspace and the height of a hyperplane

The conclusion asks for a short equation through a given point $x$. The first step is to see whether a nonzero form in the list vanishes at $x$. If all selected values are nonzero, the proof uses their sizes to construct successive minima. A gap between consecutive minima determines a space containing $x$. Its minors then provide a short equation.

The [entry point](../EntryPoints/project-11/EffectiveSubspace.lean#L25-L42) identifies nine definitions and the final theorem by `rfl`. This guide follows the original Alpöge–Anonymous–Claude project 11 sources. The estimates below are statements and arguments from the text, without a new Lean build or independent verification of the imported results.

## Read the height definitions first

In `Statements.EffectiveSubspace 18–40, 61–68` take $d=[K:\mathbb Q]$, $r\ge2$ variables and a list of $R$ linear forms with coefficients in $K$. At every infinite place and every finite place in $T$, select $r$ linearly independent forms from the list. Call them $L_{v,i}$. Put $m_v=$ `w.mult` at an infinite place and $m_v=1$ at a finite place. For $x\ne0$, write

$$
\|x\|_v=\max_i |x_i|_v,\qquad
H_K(x)=\prod_v\|x\|_v^{m_v},\qquad h(x)=d^{-1}\log H_K(x).
$$

The Lean name `relativeLogHeight` denotes the **product** $H_K$. The logarithm and division occur in `affineHeight`. All finite places enter that product, even those outside $T$. Only the selected places enter the approximation inequality. The list height is $h_L=\max_j h(1,L_j)$, so the extra coordinate $1$ is present for forms.

Write $\ell(a)=\lfloor\log_2 a\rfloor$, $D=|\mathrm{discr}(K)|$ and $N_v$ for the absolute ideal norm at $v$. The explicit threshold is

$$
A=2^{[16(r+R+1)]^{3r+70}(d+1)^7(n+1)^6[\ell((d+1)(n+1))+1]^7}.
$$

`Statements.EffectiveSubspace 50–68` requires both

$$
\prod_{v\mid\infty\ \text{or}\ v\in T}\prod_{i=1}^r
\left(\frac{|L_{v,i}(x)|_v}{\|x\|_v}\right)^{m_v}
\le H_K(x)^{-r-1/(n+1)}
$$

and $h(x)>A(1+h_L+\log D+\sum_{v\in T}\log N_v)$. The conclusion is a nonzero $y\in K^r$ with

$$
y\cdot x=0,\qquad h(y)\le4^r(r+1)^2(1+h_L).
$$

The witness may depend on $x$. The height bound for $y$ involves only $r$ and $h_L$. The degree, discriminant, exceptional places and approximation exponent affect how large $x$ must be.

`P.M50883 16–35` rewrites the exponential in the published hypothesis as the power above and the logarithm of a product of norms as a finite sum. `P.M55144 5–8` and `P.M21481 84–86` give the comparison of the internal bound with $A$. In the internal argument, $n$ often denotes dimension and $t$ indexes the exponent. We retain the public notation here.

## Why a gap has to occur

**Normalize.** `P.M49589 16–46` handles a zero among the selected values by taking that form itself. Linear independence makes the row nonzero. Otherwise multiply each form by a positive integer to obtain integral coefficients, and rescale $x$ by $\mu\in K^\times$ to get an integral point $x'$. The proof tracks the cost of clearing denominators. Rescaling the point preserves its height and the normalized product (`P.M49589 65–105`).

**Use the point as a measuring stick.** For each infinite place take $b_{w,i}=\log|L'_{w,i}(x')|_w$. At the finite places in $T$ choose integer exponents $a_{v,i}$ from the values at $x'$. Consider integral $z$ satisfying the finite constraints $|L'_{v,i}(z)|_v\le N_v^{-a_{v,i}}$, and measure their size by

$$
B(z)=\max_{w\mid\infty,\,i} e^{-b_{w,i}} |L'_{w,i}(z)|_w.
$$

`P.M49589 106–115` shows that $x'$ is admissible with $B(x')=1$. In `P.M77914 29–46` the independent vectors $z_0,\ldots,z_{r-1}$ attain successive minima $\lambda_j=B(z_j)$ outside the span of the preceding vectors. Let $k_0$ be the least number of initial vectors spanning $x'$. Then $1\le k_0\le r$ and $\lambda_{k_0-1}\le1$, since $x'$ itself was eligible at that step (`P.M49589 158–177`).

**Suppose every later gap were small.** Put $\eta=h(x)/(n+1)$ and $\delta=\eta/r^2$. If $\log(\lambda_k/\lambda_{k-1})<\delta$ for every $k_0\le k<r$, summing from a minimum at most one gives

$$
\sum_j\log\lambda_j\le\frac{r(r-1)}{2}\delta\le\eta/2.
$$

This is the estimate in `P.M49589 288–315`. The comparison in `P.M30141 23–30` bounds the absolute value of

$$
d\sum_j\log\lambda_j+
\sum_{w\mid\infty}m_w\sum_i b_{w,i}-
\sum_{v\in T}\sum_i a_{v,i}\log N_v
$$

by a controlled error. The approximation inequality contributes $-rdh(x)-d\eta$ on taking logs. After restoring the local denominators, the $rdh(x)$ terms cancel. The upper bound on the sum of log minima leaves at least $d\eta/2$ to be absorbed by the errors. `P.M49589 316–391` shows that this would bound $h(x)$ by the very threshold it strictly exceeds.

## From a large gap to a short equation

Take a gap at $k\ge k_0$ and let $U$ be the span of the first $k$ vectors. It contains $x$ since $x'=\mu x$. Let $\omega$ be the vector of all $k$-row minors of a basis matrix of $U$, its Plücker coordinates. For a $k$-tuple $J$ of forms from the list, let $L_J$ denote their corresponding vector of minors.

The key condition `w833705` in `P.M77914 63–88` says that $U$ is nonzero and proper, and

$$
\{v:\ \forall J,\ L_J\cdot\omega=0\Rightarrow L_J\cdot v=0\}=K\omega.
$$

Thus the equations from the list that vanish on $\omega$ determine its line. To get this condition, the large-gap estimate in `P.M30141 79–91` is used at parameters giving $R^r h(\omega)\le\delta/2$. A separate error is strictly below $\delta/2$. `P.M49589 250–287` combines these with the gap and transfers the equations back from the scaled forms.

Two lemmas now remove the remaining dependence on $x$.

* `w070808` (`P.M25325 224–246` and `P.M25325 355–377`) bounds the height of the Plücker line by $4^r r(h_L+r)$. The coordinate count $\binom rk\le2^r$ enters near the start.
* `w919296` (`P.M63654 186–212`) obtains a nonzero normal vector $y$ to $U$. Each entry is zero or a signed minor. The resulting local suprema give $h(y)\le h(\omega)$.

`P.M16428 43–60` finishes with $r(h_L+r)\le(r+1)^2(1+h_L)$.

### Following the three steps in the source

**The gap gives the line condition.** Line 250 of `P.M49589` takes $k\ge k_0$ with $\delta\le\log(\lambda_k/\lambda_{k-1})$, writing $r^2(n+1)$ as $(r^2(n+1)-1)+1$. Lines 256–258 apply the large-gap bound with $s=r^2(n+1)-1$, $u=2R^r\,r^2(r+R+1)(n+1)-1$ and $h=h(x)$. Its threshold hypothesis is checked in lines 224–231. Here $\omega$ is the minor vector of the first $k$ minima $z_0,\dots,z_{k-1}$. The conclusion $h(\omega)\le(r+R+1)h(x)/(u+1)$ becomes (lines 261–268)

$$
R^r h(\omega)\le\frac{h(x)}{2r^2(n+1)}=\frac\delta2 .
$$

The scaled forms are $L'_j=m_jL_j$ with positive integers $m_j$. Their coefficient bound is $h_1=C_s(1+h_L)$ (lines 39–46). Lines 269–276 show that $C_7$ times the field error term at $h_1$ is below $\delta/2$. The sum is therefore below the gap, which is the hypothesis of `P.M30141 102–112`. Lines 277–278 obtain the line condition for $L'$ at $\omega$. Since $L'_J=\bigl(\prod_a m_{J(a)}\bigr)L_J$ with a nonzero factor, `w879615` (`P.M17469 34–43`) shows that the relation space is the same for $L$ and $L'$. `w907734` (`P.M17469 120–132`) passes from the minima to the basis of $U$ chosen in Lean. A change of basis $P$ multiplies the minor vector by $\det P\ne0$ (lines 53–76), and $1\le k<r$ makes $U$ nonzero and proper. Finally $x'$ lies in the span of the first $k_0\le k$ vectors and $x=\mu^{-1}x'$ (lines 284–287).

**Eliminating $x$.** From here on `w070808` (`P.M25325 224–377`) uses only the line condition. Put $k=\dim U$ and $N=\binom rk$. Line 234 records $N\le2^r$. Since the basis is independent, at least one minor is nonzero, so $\omega\ne0$. By rank–nullity, the rows $L_J$ with $L_J\cdot\omega=0$ span a space of dimension $N-1$ (`w895140`, lines 92–191). Choose $N-1$ independent rows of this kind and a unit vector $e_{j_0}$ outside their span. The resulting matrix $A$ is invertible, with row $i_0$ equal to $e_{j_0}$. Its Cramer vector $v$ satisfies $Av=\det(A)\,e_{i_0}$. Therefore $v$ is orthogonal to every relation row, and the line condition gives $v=c\,\omega$ with $c\ne0$. The coordinate $v_j$ is the determinant of $A$ with column $j$ replaced by $e_{i_0}$. In row $i\ne i_0$ the replacement entry is zero. Each remaining entry is a $k\times k$ minor, and `w069745` (lines 194–211) bounds it by

$$
|(L_J)_I|_w\le c_w\prod_{a=1}^k\|(1,L_{J(a)})\|_w,\qquad c_w=k!\ \text{for}\ w\mid\infty,\quad c_w=1\ \text{otherwise}.
$$

Entries of row $i_0$ are $0$ or $1$. Expanding the $N\times N$ determinant costs another $N!$ at infinite places. A comparison of local suprema (lines 40–75) then bounds $H_K(v)$ (lines 320–331). Each of the $Nk$ factors has height at most $h_L$, and the filler factors in row $i_0$ have height $0$. Lines 333–377 give

$$
h(\omega)=h(v)\le\log\bigl(N!\,(k!)^N\bigr)+Nk\,h_L .
$$

`w778729` (`P.M36955 107–148`) uses $\log N!\le N\log N\le Nr$, which comes from $N\le2^r$, and $\log k!+kh_L\le r^2+rh_L$. Together with $1+r+h_L\le2^r(h_L+r)$ these give

$$
\log\bigl(N!\,(k!)^N\bigr)+Nk\,h_L\le Nr(1+r+h_L)\le4^r\,r\,(h_L+r).
$$

The three helpers in this step are proved as follows. The determinant bounds they call, and the local suprema comparison behind the height bound, are traced after the factorial estimate.

**The Cramer matrix.** `w895140` (`P.M25325 92–191`), reading [exists_cramer_matrix_of_wedge_line](../Edition/P/ExplicitBounds/S/SubspaceHeightFromCramerMinors.lean#L97-L196), collects every $J$ with $L_J\cdot\omega=0$ into a matrix $F$ whose rows are those $L_J$. The kernel of $F$ is the relation space by definition.

The line condition makes that kernel one-dimensional. Rank and nullity then give $\dim\operatorname{span}(\text{rows of }F)+1=N$.

Take an independent subset $s$ of the rows that spans the same space. It has $N-1$ rows. Some unit vector $e_{j_0}$ lies outside their span, since otherwise the span would be everything and its dimension would be $N$. Adjoining $e_{j_0}$ gives $N$ independent rows. Reindexing them by $\mathrm{Fin}\,N$ gives the matrix $A$, and independence of the rows makes $\det A\ne0$.

The Cramer vector $v$ satisfies $Av=\det(A)e_{i_0}$, where row $i_0$ of $A$ is $e_{j_0}$. Every row in $s$ is therefore orthogonal to $v$.

The unit row gives $v_{j_0}=\det A$, so $v\ne0$. Span induction extends the orthogonality from $s$ to every relation row $L_J$. Hence $v$ lies in the relation space, which the line condition identifies with $K\omega$. So $v$ is a nonzero multiple of $\omega$, row $i_0$ is a unit vector, and every other row is a selected wedge $L_J$.

**The minor bound.** `w069745` (`P.M25325 194–211`), reading [abs_wedge_entry_le_prod_sup](../Edition/P/ExplicitBounds/S/SubspaceHeightFromCramerMinors.lean#L199-L216), writes the entry $(L_J)_I$ as the determinant of the $k\times k$ matrix with entries $L_{J(a)}$ at the coordinates of $I$. The transpose in the definition does not change the determinant.

Each entry in row $a$ is one coordinate of the form $L_{J(a)}$. It is therefore at most $\|(1,L_{J(a)})\|_w$, since the extra coordinate only enlarges the supremum.

Two determinant bounds finish the estimate. At an archimedean place, the factorial-weighted bound charges one factor of $k!$ for the $k!$ terms of the expansion. At a nonarchimedean place, the ultrametric bound charges nothing, because a sum is at most its largest term. Either way the bound is the product over $a$ of the suprema $\|(1,L_{J(a)})\|_w$, with the constant $k!$ or $1$ as displayed above.

**The factorial estimate.** `w778729` (`P.M36955 107–148`), reading [log_factorial_bound_le](../Edition/P/ExplicitBounds/R/RigidSubspaceHeightBound.lean#L113-L154), proves the packaged form
$\log\bigl(N!\,(k!\,e^{h_1 k})^N\bigr)\le4^r r(h_1+r)$ for $1\le k\le r$, $1\le N\le2^r$ and $h_1\ge0$. The bound $m!\le m^m$ gives $\log N!\le N\log N$ and $\log k!\le k\log k$. From $N\le2^r$ and $\log2<1$ comes $\log N\le r$. From $\log k\le k-1$ comes $\log k\le r$.

Expanding the logarithm gives $\log N!+N(\log k!+kh_1)$. The inner bracket is at most $r^2+rh_1$. The total is therefore at most $Nr(1+r+h_1)$. Using $N\le2^r$ once and $1+r+h_1\le2^r(h_1+r)$ once more gives $4^r r(h_1+r)$. At $h_1=h_L$ the left side is $\log(N!(k!)^N)+Nkh_L$, so this is the closing estimate above with no step left over.

**The factorial determinant bound.** The archimedean bound `det_le_factorial_weighted_bound` in `P.M46190`, reading [DeterminantBoundsForAbsoluteValues](../Edition/P/ExplicitBounds/D/DeterminantBoundsForAbsoluteValues.lean#L33-L62), expands the determinant over all permutations. The sign of a permutation has absolute value one, so each term contributes the product of its entry bounds.

Each entry bound has the form $E\,\alpha_{\sigma(i)}\min(a_{\sigma(i)},b_i)$. The factors $E$ collect into $E^s$. The factors $\alpha_{\sigma(i)}$ reorder into $\prod_i\alpha_i$. The minimum factors are at most $\prod_i a_i$ and at most $\prod_j b_j$, so they are at most the smaller of the two products.

Every one of the $s!$ terms therefore obeys the same bound. The triangle inequality adds them. That sum is where the factor $s!$ comes from. In the minor bound above, $E=1$ and the $a$ and $b$ weights are all $1$, which leaves $k!$ times the product of row suprema.

**The ultrametric determinant bound.** The nonarchimedean bound `det_le_prod_row_bounds_ultrametric` in `P.M46190`, reading [DeterminantBoundsForAbsoluteValues](../Edition/P/ExplicitBounds/D/DeterminantBoundsForAbsoluteValues.lean#L64-L72), uses the same permutation expansion. The sign again drops out.

Each term is at most $\prod_i\beta_{\sigma(i)}$, which reorders into $\prod_i\beta_i$. An ultrametric absolute value bounds a sum by its largest term, proved by induction on the index set in the same module. So the whole sum obeys the bound for one term. No factorial appears. In the minor bound, the row bounds $\beta_a$ are the suprema $\|(1,L_{J(a)})\|_w$, which gives the constant $1$.

**From local suprema to height.** The comparison `w342778` (`P.M25325`, lines 40–75 in the guide's earlier citation), reading [height_bound_of_sup](../Edition/P/ExplicitBounds/S/SubspaceHeightFromCramerMinors.lean#L45-L80), turns local bounds into a height bound. Suppose the suprema of $x$ are at most $c$ times the suprema of a nonzero $X$ at archimedean places, and at most the suprema of $X$ at nonarchimedean places, with $c\ge1$.

The zero case is separate, since heights are at least $1$. Otherwise the multiplicative height splits into an archimedean product and a nonarchimedean product. The archimedean factors each gain one $c$, and the total weight counts them, giving $c^{\mathrm{totalWeight}}$.

The nonarchimedean product only decreases, using finite support of the suprema away from $1$. Multiplying the two parts gives the height of $x$ at most $c^{\mathrm{totalWeight}}$ times the height of $X$.

Helpers below these three bounds, such as finite support of nonarchimedean suprema and the height splitting formulas, stay cited by statement.

**A normal vector from signed minors.** Let $u_1,\dots,u_k$ be the chosen basis of $U$, with $k<r$. `w054260` (`P.M63654 96–184`) finds a $k$-set $I$ of coordinates with nonzero minor (lines 57–94) and picks $j\notin I$. Order $I\cup\{j\}$ as $e_0<\dots<e_k$ and set

$$
y_{e_i}=(-1)^i\det\bigl(u_b(e_{i'})\bigr)_{i'\ne i,\ 1\le b\le k},\qquad y_m=0\ \ (m\notin I\cup\{j\}).
$$

For each $b_0$, $y\cdot u_{b_0}$ is the expansion along the first column of the $(k+1)\times(k+1)$ matrix with columns $u_{b_0},u_1,\dots,u_k$ restricted to the rows $e_0,\dots,e_k$. Two columns agree, so $y\cdot u_{b_0}=0$ (lines 152–168). At $j$ the entry is $\pm$ the nonzero minor on $I$ (lines 138–151). Every coordinate is $0$ or $\pm\omega_J$ for some $k$-set $J$ (lines 173–184). `w919296` (lines 186–212) extends orthogonality to $U$ by linearity. The supremum comparison $\|y\|_v\le\|\omega\|_v$ holds at every place, and the local comparison in lines 32–44 turns it into $H_K(y)\le H_K(\omega)$. Hence

$$
y\cdot x=0,\qquad h(y)\le h(\omega)\le4^r\,r\,(h_L+r).
$$

**Closing the arithmetic.** If the first branch supplies a nonzero form $L_j$ vanishing at $x$, lines 44–48 of `P.M16428` take $y=L_j$. Otherwise lines 49–60 chain the two lemmas and use $r(h_L+r)\le(r+1)^2(1+h_L)$ for $h_L\ge0$ (lines 53–54). The result is the constant $4^r(r+1)^2$ defined on line 30.

See the reading [gap step](../Edition/P/ExplicitBounds/S/ScaledFormSubspaceBoundAssembly.lean#L269-L310), [Cramer matrix](../Edition/P/ExplicitBounds/S/SubspaceHeightFromCramerMinors.lean#L97-L196) and [height bound](../Edition/P/ExplicitBounds/S/SubspaceHeightFromCramerMinors.lean#L229-L382), [factorial estimate](../Edition/P/ExplicitBounds/R/RigidSubspaceHeightBound.lean#L113-L154), [signed-minor normal](../Edition/P/ExplicitBounds/S/SmallHeightSubspaceAnnihilator.lean#L101-L217) and [final assembly](../Edition/P/ExplicitBounds/S/SubspaceTheoremFinalAssembly.lean#L49-L66).

## Where the Witt polynomials enter

The step bounding $h(\omega)$ **relative to the gap** uses substantial arithmetic. A useful point of entry is `P.M51821 20–35`. Under local bounds on $N-1$ independent integral vectors and a strict quantitative saving in their total log sizes, this intermediate theorem bounds the height of an annihilating vector by $J/(u+1)$. `P.M21481 30–62` builds the input using the following two results assembled in `P.M50883 12–14`.

See the line-anchored passage translation at the end of this guide for the entry-point statement read hypothesis by hypothesis.

1. **Produce a nonzero polynomial by counting.** For an exponent block $\alpha$, put $w(\alpha)=\sum_{j=0}^m p^j\alpha_j$. `P.M17711 44–77` factors the sum of $\exp(-cw(\alpha)/(\theta p^m))$ into geometric series. `P.M56745 334–464` uses the estimate to find a total weight $S$ for which the number of arrays of weight $S$ exceeds $q$ times the sum of the counts with an undersized block (`P.M42929 10–36`). Each of $q$ substitutions imposes linear conditions killing those unwanted coefficients. The strict count gives a nonzero kernel vector in `P.M44981 143–166`. Its polynomial is nonzero and satisfies the weight restrictions (`P.M44981 177–204`).
2. **Extract a common factor.** For a Witt vector $u$, write $a=[u_0]$ for its Teichmüller representative. The difference $u-a$ has zeroth coordinate zero, so $(u-a)^{m+1}$ vanishes after truncation to length $m+1$. In the binomial expansion of $u^s$, $s\ge m$, each surviving term has a factor $a^{s-m}$ (`P.M23324 30–48`). `P.M51462 224–282` uses this in a polynomial substitution. The conclusion in `P.M42929 38–49` extracts a common product of powers while keeping the remaining polynomial's weight at most $(s+1)\gamma$.

There is a concrete overlap with [Effective Roth](EffectiveRoth.md). `P.M21481 56–62` and `P.M00090 101–107` invoke the same uniform prime-selection theorem from `P.M51623 32–33`. The [uniform selection translation](../Integration/UniformSelection.lean#L44-L51) displays the two inputs. The two applications use different index sets and lead to different height inequalities.

## Unpacking the elimination and Witt-witness assembly behind $w155753$

The passage translation at the end of this guide reads the statement $w155753$ hypothesis by hypothesis.
It does not follow the two assemblies that prove an instance of it.
There are two different threshold functions and two different Witt assemblies, and conflating them loses the actual quantifiers.
This section traces both, in dependency order: first the counting polynomial and the common-factor extraction, then the binary elimination certificate, then the two certificate frameworks, and finally the prime-selection step that turns null membership into the height bound.

### The two instances of $w155753$

The first instance is in [P.M12257 60–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M12257.lean#L60-L64), reading [orthogonalHeightConstant and transferredHeightConstant](../Edition/P/ExplicitBounds/C/ComputableSubspaceConstantsAssembly.lean#L66-L70):

$$w401943=w761581\bigl(w135238\,(w893043\,w658245\,w693281.w713114)\;w854341\bigr),\qquad w772914=w298913\,w401943.$$

In reading names, $w401943$ is `importedKappa30 (productBound (importedKappa31 selectionBound transferBound) importedKappa28)`, and $w772914$ is its image under the finite-place transfer (`normalHeightTransferConstant`).
The second instance is in [P.M21481 37–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L37-L38):

$$w679185=w604560\Bigl(w761581\ \lambda N\,q\,d\,t\,u,\;\bigl(2^{w701091\,N q d t u}+1\bigr)\bigl(w854341\,N q d t u+1\bigr)\Bigr).$$

Here $w604560$ is `adjustedHeightThreshold`. It applies the same
`normalHeightTransferConstant` as the first route and adds
`substitutionScale N q (2 * t + 1)` (`P.M65151:51–52`). The shared transfer
evaluates its input at $2t+1$ and adds $2(t+1)$ (`P.M50334:73–74`).
The two instances therefore differ in the inner function fed to $w761581$ (`importedKappa30`): a product bound built from the selection bound and the integral transfer bound in `P.M12257`, against the explicit product $(2^{w701091}+1)(w854341+1)$ in `P.M21481`.
Neither assembly proves the other's instance.
`P.M12257` proves $w155753\,w772914$ outright at [P.M12257 101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M12257.lean#L101).
`P.M21481` proves $w155753\,w679185$ conditionally on an auxiliary null-membership hypothesis at [P.M21481 40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L40), and then discharges that hypothesis from the counting and factorization inputs.
The rest of this section traces the shared counting, extraction, elimination and closure inputs first, then the `P.M12257` route, and finally the `P.M21481` route, where the prime-selection argument appears in unpacked form inside the hole of $w083402$.

### The counting polynomial: $w340040\to w849243\to w722405$

All of the counting statements are defined in one place, [P.M42929 10–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M42929.lean#L10-L59), reading [WittWeightCountingAndFactorization](../Edition/P/ExplicitBounds/W/WittWeightCountingAndFactorization.lean#L15-L64).
For an exponent block $\alpha:\mathrm{Fin}(m+1)\to\mathbb N$ the weight is

$$w355209\ p\ \alpha=\sum_{j=0}^{m}p^{j}\alpha_j,\qquad w424600\ p\ m\ \theta\ c=\sum_{\alpha}\exp\!\Bigl(-\frac{c\,w355209\,p\,\alpha}{\theta p^{m}}\Bigr)\quad\text{in }\mathbb R_{\ge0}\cup\{\infty\}.$$

The partition-sum estimate $w340040$ asks, for $2\le p$ and $0<\theta$, $0<c$, that the sum at $c=1$ be finite and nonzero and that

$$w424600\ p\ m\ \theta\ c\le \frac{\exp(2c/\theta)}{c^{\,m+1}}\;w424600\ p\ m\ \theta\ 1.$$

The counting conclusion $w849243$ is the statement actually consumed downstream.
For parameters with $2\le p$, $1\le N$, $8(q+1)N\le2^{b}$, $16\le X$, $m+1=X^{2}(2b)$ and $8N\le\theta$ (the last inequality read in $\mathbb R$), it produces a single total weight $S$ with

$$(S:\mathbb R)\le N(m+1)\Bigl(1+\frac2X\Bigr)\theta p^{m}$$

and the strict slice inequality

$$q\sum_{i}\#\{a:\textstyle\sum_k w355209\,p\,(a_k)=S,\;w355209\,p\,(a_i)<(m+1)(1-\tfrac1X)\theta p^{m}\}\;<\;\#\{a:\textstyle\sum_k w355209\,p\,(a_k)=S\}.$$

Note the direction and the quantifiers: $S$ is existential, the right side counts all $N$-tuples of blocks of total weight $S$, the left side counts, for each coordinate $i$, those tuples whose $i$-th block is *undersized* by the factor $1-1/X$.
The factor $q$ is the number of matrix substitutions that will later be imposed as linear conditions.

The estimate $w340040$ is proved by $w518264$ in [P.M17711 44–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M17711.lean#L44-L101), reading [tuple_exp_sum_comparison](../Edition/P/ExplicitBounds/W/WittWeightExponentialSumComparison.lean#L49-L106).
For $d>0$ and $y_j=p^{j}/(\theta p^{m})$ the exponential of a sum factors as a product over coordinates, the sum over $\alpha$ factors via `w560068` (`tsum_prod_eq_prod_tsum2`, lines 67–77) and evaluates by the geometric-series identity (`ENNReal.tsum_geometric`, line 75) into $\prod_j(1-e^{-dy_j})^{-1}$, and $\sum_j c\,y_j\le2c/\theta$ (lines 79–87, the geometric sum $\sum_{j\le m}p^{j}\le2p^{m}$) gives the factor $\exp(2c/\theta)$ after rescaling each factor by $e^{cy_j}/c$.
At $d=1$ the product is positive, so its image under `ENNReal.ofReal` is
nonzero. Finiteness follows from `ENNReal.ofReal_ne_top` (lines 78 and 88–90).

The slice inequality $w849243$ is proved by $w148056$ in [P.M56745 334–464](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M56745.lean#L334-L464), reading [tuple_counting_of_exp_sum_bound](../Edition/P/ExplicitBounds/W/WeightedTupleCountingByExponentialTails.lean#L339-L469).
The proof assumes the negation, so every $S\le V:=\lfloor U\rfloor$ with

$$U=N(m+1)\Bigl(1+\frac2X\Bigr)\theta p^{m},\qquad L=(m+1)\Bigl(1-\frac1X\Bigr)\theta p^{m},$$

fails the strict inequality, and splits the total partition sum
$(w424600\,p\,m\,\theta\,1)^{N}$ into the part with total weight at most $V$ and the tail.
The undersized part is bounded, coordinate by coordinate, by applying $w340040$ at $c=1+1/X$; the tail is bounded by applying it at $c=1-1/X$ after extracting the factor $e^{-U/(X\theta p^{m})}$.
The hypothesis $m+1=X^{2}(2b)$ is used exactly to evaluate $((m+1)/X^{2})=2b$, which bounds the undersized factor (the product of the two explicit $K$ and $R$ terms in the proof) by $2/2^{b}$ (lines 424–426), and together with $8(q+1)N\le2^{b}$ and $3\le b$ (derived at lines 354–358) this makes the undersized contribution at most $1/4$ of the total and the tail contribution at most $1/4$ (lines 433–449).
Their sum is $<1$ times $(w424600\,p\,m\,\theta\,1)^{N}$, which is nonzero and finite,
contradicting the split (the closing computation at lines 450–464).
So the strict inequality is not an averaging heuristic: the constants $8(q+1)N\le2^{b}$, $16\le X$ and $8N\le\theta$ are exactly what make the two error terms each at most a quarter.

From a slice $S$, the polynomial $w722405$ is obtained by $w142011$ in [P.M44981 117–204](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M44981.lean#L117-L204), reading [aux_poly_of_tuple_counting](../Edition/P/ExplicitBounds/H/HomogeneousWittActionAndTupleCounting.lean#L123-L210).
One fixes finite index sets for the weight-$S$ monomials and for the undersized monomials in each coordinate, and the strict slice inequality becomes $q\sum_i(\text{undersized}_i)<(\text{total})$ at line 143.
The coefficient map $L$ sends a coefficient vector $c$ to the coefficients of the substituted polynomials $ev(\text{matrix}_f)(\Phi c)$ at undersized monomials, for all $f\in\mathrm{Fin}\,q$ and $i\in\mathrm{Fin}\,N$ (lines 151–156); its codomain has finrank $q\sum_i(\text{undersized}_i)$ and its domain finrank the total count, so the kernel is nonzero by rank (lines 157–166).
A nonzero kernel vector $c$ gives $P_0=\Phi c\ne0$ whose support lies in the weight-$S$ set (lines 177–188), hence $P_0$ is weighted homogeneous of weight $S$, i.e. exact weight $\gamma=S/p^{m}$, and $(S:\mathbb R)\le N(m+1)(1+2/X)\theta p^{m}$ divided by $p^{m}$ is the stated bound $\gamma\le N(m+1)(1+2/X)\theta$ at line 189.
That every substituted polynomial has no undersized monomial is the kernel condition evaluated at $(f,i)$ (lines 194–204): a monomial of $ev(\cdot)(P_0)$ outside the weight-at-least submodule would have $i$-th slot degree below $(m+1)(1-1/X)\theta$, would be one of the indices of $L$, and its coefficient would be $0$ because $c\in\ker L$; hence it is not in the support.
The output is precisely $w722405$ (`ExactWeightPolynomialExistence`): for every prime $p$, every field $K$ of characteristic $p$, every family of $q$ matrices over Witt vectors, and parameters satisfying
$1\le N$, $8(q+1)N\le 2^b$, $16\le X$, $m+1=2bX^2$ and $8N\le\theta$, there is a nonzero $P_0$ of exact weight $\gamma$ as displayed with all $q$ substitutions having the prescribed weight at least $(m+1)(1-1/X)\theta$ in each single coordinate.

### The common-factor extraction: $w551268\to w185718$

The second counting input is the factorization $w185718$ (`WittSubstitutionFactorization`), defined at [P.M42929 38–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M42929.lean#L38-L49).
Over a field of characteristic $p$, take natural numbers $m\le r$ and $c$,
a finite index type $\iota$, Witt variables indexed by $u:\mathrm{Fin}\,N\to\iota$, a coordinate family $W$ whose $l$-th coefficient has weight at most $p^{l+1}/p^{m+1}$ for $l<m+1$, and a polynomial $Q$ of weight at most $\gamma$ in which every monomial has $k$-th slot degree at least $p^{m}c$ in the weighted sense. The theorem produces $Q'$ of weight at most $(r+1)\gamma$ with

$$ev\Bigl(k\mapsto (\text{Witt variable }u_k)^{r}\cdot W_k\Bigr)(Q)=\Bigl(\prod_k \mathrm{Fr}_p X(u_k)\Bigr)^{(r-m)c}\cdot Q'.$$

The extracted factor is a pure power of the Frobenius lifts of the variables $X(u_k)$; everything else is absorbed into $Q'$, at the cost of the factor $r+1$ in the weight bound.
The hypothesis that makes this possible is the truncated power identity $w551268$ at [P.M42929 51–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M42929.lean#L51-L55): for every prime $p$, every commutative $S$ of characteristic $p$, $m\le r$ and every Witt vector $u$,

$$\forall j\le m,\qquad (u^{r}).\mathrm{coeff}\,j=\bigl([u_0]^{\,r-m}\cdot w988884\,p\,r\,m\,u\bigr).\mathrm{coeff}\,j,$$

where $[u_0]$ is the Teichmüller representative (`WittVector.teichmuller p (u.coeff 0)`) and $w988884$ (`truncatedBinomialPower`) is $\sum_{i\le m}\binom ri [u_0]^{m-i}(u-[u_0])^{i}$.

This identity is proved in two steps.
The algebraic step is $w583903$ in [P.M23324 8–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M23324.lean#L8-L28): in any commutative ring, if $V^{m+1}=0$ and $m\le r$, then

$$(T+V)^{r}=T^{\,r-m}\sum_{i=0}^{m}\binom ri T^{\,m-i}V^{i},$$

because in the full binomial expansion every term with $V$-degree at least $m+1$ vanishes and every surviving term has $T$-degree at least $r-m$ (lines 15–28).
The Witt step $w900008$ at [P.M23324 30–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M23324.lean#L30-L48) applies this with $T=[u_0]$ and $V=u-[u_0]$: $V$ has zeroth coefficient $0$, so $V^{m+1}$ vanishes after truncation to length $m+1$ (lines 32–37), the identity holds after truncation (lines 38–45), and equality of the $j$-th truncated coefficients for $j\le m$ is the conclusion (lines 46–48).
Read in the reading edition this is [add_pow_of_nilpotent and witt_power_teichmuller_expansion](../Edition/P/ExplicitBounds/N/NilpotentBinomialWittPowerExpansion.lean#L13-L53).

The polynomial step is $w899092$ in [P.M51462 224–282](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51462.lean#L224-L282), reading [polynomial_split_of_witt_expansion](../Edition/P/ExplicitBounds/W/WittPowerFactorExtractionAndWeights.lean#L230-L288).
Its witness $Q'$ is the sum over $a\in\mathrm{supp}\,Q$ of $Q_a\bigl(\prod_k ((\text{Witt variable }u_k).\mathrm{coeff}\,0)^{(r-m)(a_k-p^{m}c)}\bigr)\cdot ev(k\mapsto R_k W_k)(\text{monomial }a)$ (lines 234–237 in the original), where $a_k$ is the $k$-th weighted slot degree of $a$ and $R_k$ is
`truncatedBinomialPower` at the Witt variable indexed by $u_k$.
Two estimates make this work.
First, the private lemma $w387387$ at [P.M51462 208–221](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51462.lean#L208-L221) shows that $a\in\mathrm{supp}\,Q$ forces $p^{m}c\le a_k$ for every $k$, by reading the weight-at-least condition at the single coordinate $k$ and cancelling one factor of $p$; this is what makes every exponent $(r-m)(a_k-p^{m}c)$ a genuine natural number.
Second, write $w(a)$ for the total index weight of $a$. The remaining
zeroth-coordinate powers cost at most $(r-m)w(a)$. Substituting $R_kW_k$
costs at most $(m+1)w(a)$, so the sum is at most $(r+1)w(a)\le(r+1)\gamma$
(lines 228–233 and 238–266).

For the identity (lines 267–282), let $x_k$ be the zeroth coordinate of
the Witt variable at $u_k$. Teichmüller multiplication contributes
$x_k^{(r-m)p^j}$ at level $j$, hence $x_k^{(r-m)a_k}$ on a monomial
(lines 158–178). Since $a_k\ge p^m c$, we can extract
$(x_k^{p^m})^{(r-m)c}$ in each slot. This gives the displayed factor
because $x_k^{p^m}=\mathrm{Fr}_p X(u_k)$. The proof sums these identities
over the support of $Q$. Substitution itself can expand a single monomial
into many terms.

### The binary elimination certificate: `P.M71628`

The output of the counting polynomial still lives in $N$ Witt variables.
Elimination replaces it by a nonzero homogeneous polynomial in two variables — the two signed minors that will become the coordinates of the Plücker vector — at the cost of a degree bound and of derivative conditions.
The module [P.M71628 10–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M71628.lean#L10-L23) contains exactly this repackaging, reading [certificateDegreeBound and bounded_binary_minor_certificate](../Edition/P/ExplicitBounds/B/BinaryCertificatesFromWittMinors.lean#L15-L29).

The first theorem $w858573$ (`certificateDegreeBound`, of type
`FrobeniusHomogeneousInDerivIdeal`) is proved by applying the general binary elimination $w788935$ (`binary_witt_homogeneous_elimination`) at depth $m+1$, and transporting the prime bound along the identity, proved at lines 12–14,

$$w909624\,(2(m+1-1))\,N=(N+2m+4)^{4m+2}$$

by rewriting $4m+2=2(2m)+2$.
Here $N$ bounds the exact weight of the input binary polynomial. The equality
$e$ transports the prime hypothesis (line 16) and the degree bound (line 17).
The final `convert`, `push_cast` and `ring` identify the derivative cutoff
$4(m+1)-1$ with $4m+3$ (lines 18–20).

The second theorem $w116947$ (`bounded_binary_minor_certificate`) assembles the signed-minor reduction $w891440$ (`SignedMinorReductionStatement`) from five inputs in order:

$$w847371\;w858573\;w781575\;w918578\;w238976\;w875586.$$

Reading those in order, they are the binary derivative certificate just proved, the generic specialization filtration, the signed-minor properties, the minimal-weight coefficient evaluation for a pair of derivatives, and the pair coefficient weight/nonvanishing statement.
The statement $w891440$ itself, in reading form at [WittInverseAndMinorReductionDefs](../Edition/P/ExplicitBounds/W/WittInverseAndMinorReductionDefs.lean#L49-L62), says: over an infinite field $K$ of characteristic $p$, take $2\le N$ and a finite
index type $\iota$. The indexing $y$ must be injective on all pairs
$(b,j)\in\mathrm{Fin}(N-1)\times\mathrm{Fin}(N)$.
Given a prime $p$ exceeding $homogeneousDegreeBound\ m\ degreeParam=(degreeParam+2m+4)^{4m+2}+(m+1)\cdot degreeParam$, a nonzero $P_0$ of exact weight at most $degreeParam$, and a submodule $commonSpan$ containing every derivative $D_I P_0$ of index weight at most $4m+3$ after every linear Witt combination in the variables $y$, and $j_1\ne j_2$, there exists a nonzero homogeneous binary form $h$ of degree $\delta\le homogeneousDegreeBound\ m\ degreeParam$ such that the Frobenius lift of $h$ evaluated at the two signed-minor polynomials lies in $commonSpan\cdot weightAtMost\ 1\ (finalWeightBound\ N\ m\ degreeParam)$.
This is the point where the $N$ variables collapse to two minors; the $4m+3$ derivative weight cutoff and the $finalWeightBound=4N(m+1)(homogeneousDegreeBound+degreeParam+1)$ are the exact costs, and both are later absorbed into the $\kappa$ constants of the certificate framework.

### The certificate framework: `P.M92893`

The module [P.M92893 15–136](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M92893.lean#L15-L136) proves nothing; it defines the three main certificate statements ($w927473$, $w486887$, $w036075$), the auxiliary $w917626$, and three assembly/budget Props ($w243023$, $w516225$, $w779443$ — two implications and the budget) that the `P.M12257` route consumes, reading [WittRelationCertificateFramework](../Edition/P/ExplicitBounds/W/WittRelationCertificateFramework.lean#L21-L172).
The definitions are, in source order: the Witt relation family $w825996$ obtained by evaluating the specialized relations at the Witt variables, the row combination $w678172$ $\sum_b a_b\cdot(\text{variable }y_{b,j})$, the energy-scaled evaluation $w657268$ $(\mathrm{Fr}_p X(\mathrm{energy},i))^{\kappa_{12}}\cdot ev(\text{row combination})(P)$, the inverse mapped matrix $w784456$ $((B_f).\mathrm{map}\,\sigma_i)^{-1}$, the lifted products $w136646$ and $w275401$, the evaluation weight bound

$$
w973357=(w391680\,(w851471+1)+w376178+w710829+w823957+4)^{4},
\qquad w155098=w898457/2,
$$

at [P.M92893 52–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M92893.lean#L52-L55).

The first substantive statement is $w927473$ (`WeightedEvaluationReduction`) at [P.M92893 57–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M92893.lean#L57-L74).
For $2\le N$ and $1\le d$, a prime $p>w898457\,N q d t u$, maps $\sigma_i$ with $(\sigma_i\det B_f).\mathrm{coeff}\,0\ne0$ for all $i,f$, weights $-(2dN:\mathbb R)\le c_{\rho i}\le1$ and $0\le h'$, a fixed index $i$, any Witt row coefficients $a_b$, and
an exact-weight polynomial $P$ of weight $\gamma\le w376178\,N q d t$ whose inverse-matrix evaluations lie in $weightAtLeast\ (\mathrm{indicator}\{j\})\ (w852908\cdot w391680)$ for every $f,j$, it produces $R'$ with both a plain weight bound $(evaluationWeightBound)$ and a variable weight bound $(multiIndexStageWeightBound\ \dots\ 0)/d$, and with

$$
energyScaledEvaluation(P)-R'
\in relationSpace(w898457)\cdot weightAtMost\ 1\ (evaluationWeightBound).
$$

The second is $w486887$ (`ExactWeightEvaluationReduction`) at [P.M92893 76–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M92893.lean#L76-L95).
It is the same shape with three changes (while dropping the $c$ and $h'$ hypotheses of $w927473$): it assumes the derivative-vanishing statement $w909731$ as its first arrow, it additionally assumes $\neg(p:\mathbb Z)\mid M$, and its hypothesis on $P$ is the truncated-twist condition, for every matrix index $f$ and every nonzero exponent vector $e$ bounded by $w818331\,N t$ in each coordinate, the twice-evaluated polynomial lies in the vanishing-order submodule of level $(w852908((\sum_j e_j)-1)-w786239)w391680+(w907265+1)(w818331+1)$.
Its conclusion needs no correction term $R'$: the energy-scaled evaluation itself lies in $\bigl(\mathrm{span}\{\mathrm{Fr}_p X(\mathrm{squareInterp},i)^{w391680}\}\sqcup relationSpace\bigr)\cdot weightAtMost\ 1\ (evaluationWeightBound)$.
The span term is the only extra generator allowed beyond the relation space.

The conclusion of the framework is $w036075$ (`BinaryFormCertificateExistence`) at [P.M92893 97–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M92893.lean#L97-L111):
for $2\le N$, $1\le d$, $p>w898457$, $w403562\le d$, $j_1\ne j_2$, $\neg p\mid M$ and $\neg p\mid M_0$, $(\sigma_i\det B_f).\mathrm{coeff}\,0\ne0$, and weights as above, there are binary forms $h_i\ne0$, homogeneous of degree $\delta_i\le w457337\,N q d t$, with

$$
liftedEnergyGProduct2\cdot liftedBinaryFormProduct(h)
\in\bigl(specializedNullSpace(\dots,1)\sqcup relationSpace\bigr)
\cdot weightAtMost\ 1\ w155098.
$$

The auxiliary statement $w917626$ (`LiftedRelationsMembership`) at [P.M92893 113–123](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M92893.lean#L113-L123) says that every specialized relation, after the iterated Frobenius lift and renaming to slot $i$, lies in the relation space, under the single hypothesis $1\le w898457\,N q d t u$.
The three assembly Props then say exactly which inputs are sufficient: $w243023$ (`BinaryFormCertificateAssembly`) is the implication

$$
w951290\to w909731\to w484407\to w891440\to w917626\to w927473\to w486887\to w036075
$$

at [P.M92893 125–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M92893.lean#L125-L128); $w516225$ (`CertificateWeightBudget`) is the pair of numerical inequalities

$$
d\,(w391680+w457337)+4\bigl(w494067\,(d{+}1)+w970884\,(d{+}1)+w457337+2\bigr)\le w155098,
\qquad 2\,w155098\le w898457,
$$

at lines 130–134; and $w779443$ (`FinalNullMembershipAssembly`) is $w036075\to w294331\to w516225\to w917626\to w950044$ at line 136.
Here $w950044$ (`FinalNullMembership`) is the level-$(d+1)$ conclusion: there are exponents $ex_i$ with the lifted product $X(\mathrm{energy})^{\kappa_{12}}X(g)^{\kappa_{16}}X(\mathrm{fifthSingleton})^{ex}$ in the specialized null space at level $d+1$, for the same prime and weight hypotheses.
So the framework contributes no existence proof of its own: it isolates the exact list of seven inputs, the exact budget, and the exact closure statement that the two assemblies must supply.

### The iterated closure: `P.M88377`

That closure statement is $w294331$ (`ProductNullSpaceClosure`), defined in [P.M88377 9–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M88377.lean#L9-L41) together with the product null space and the exponent sequence, reading [IteratedWittNullSpaceClosure](../Edition/P/ExplicitBounds/I/IteratedWittNullSpaceClosure.lean#L14-L48).
The product null space $w945959$ at lines 9–14 is the null space for the factors $(\prod_i\mathrm{Fr}_p X(seqIndex\,j,i))^{g\,j}$, at levels indexed by a natural number.
The exponent sequence $w478309$ at lines 16–19 is defined by

$$
w478309\,d\,\kappa\,G\,0=0,\qquad
w478309\,d\,\kappa\,G\,1=d\kappa,\qquad
w478309\,d\,\kappa\,G\,(j{+}2)=w478309\,d\,\kappa\,G\,(j{+}1)+\kappa+(d-1)G(j{+}2).
$$

The statement quantifies over a prime $p$, finite index types $\iota,\kappa$ with decidable equality on $\iota$, parameters $d,m,k,halfK,integerShift,kY$, a relation family, a sequence $seqIndex$, weights $\tau,\gamma$, exponent functions $g,G$, slots $a\ne cc$, $s_0,t_0$, an integer $M_0$ prime to $p$, a polynomial $Y$, a real $yWeight$, and nonzero binary forms $h_i$ homogeneous of degree $\delta_i\le integerShift$.
Its hypotheses are: $1\le d$ and $\tau\ge0$; for $1\le j\le d$, $seqIndex\,j=cc$, $g\,j=G(j+1)$ and $yWeight+\max(\tau a,\tau cc)\cdot w478309\,d\,integerShift\,G\,(j+1)\le\gamma_j$; the budget $kY+4(w478309\,d\,integerShift\,G\,(d+1)+G(d+1)+integerShift+2)\le halfK$; $2\cdot halfK\le k$; every Frobenius lift of the bilinear relation $X(s_0,i)X(a,i)+X(t_0,i)X(cc,i)-M_0$ in the relation space; and $Y$ of plain weight at most $kY$ and of $\tau$-weight at most $yWeight$, with $Y\cdot\mathrm{Fr}_p(\prod_i h_i(X(a,i),X(cc,i)))$ in $\bigl(productNullSpace(1)\sqcup relationSpace\bigr)\cdot weightAtMost\ 1\ halfK$.
The conclusion is that the binary factor can be replaced by a monomial in the distinguished slot: for some exponents $e_i$,

$$
Y\cdot\mathrm{Fr}_p\Bigl(\prod_i X(cc,i)^{e_i}\Bigr)
\in productNullSpace(d+1).
$$

The statement permits a power of $X(cc,i)$ for each of the $d$ factors.
The transition from level $1$ to $d+1$ uses a budget whose exponent sequence
increases by $\kappa+(d-1)G(j+2)$ at step $j+2$. It places no equality
constraint on the resulting exponents $e_i$.
The budget in $w516225$ is the numerical input for this hypothesis: its second inequality is $2\cdot halfK\le k$ at $halfK=w155098$, $k=w898457$, and its first inequality has the budget shape $kY+4(\text{level cost at }d{+}1+G(d{+}1)+integerShift+2)\le halfK$ with $integerShift=w457337$ and with the $d(\dots)$ term in the energy-$g$ weight positions.
As with `P.M92893`, `P.M88377` is definition only: both assemblies take the closure as the argument $w451207$ (`product_null_space_closure`), they do not prove it here.

### The `P.M12257` route: from certificate to transferred bound

The `P.M92893` framework is consumed in `P.M12257` in three steps.
First, $w805172$ at [P.M12257 70–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M12257.lean#L70-L73) is $w036075$ (`BinaryFormCertificateExistence`), proved by $w350477$ (`auxiliary_conclusion_of_weight_bounds`, the $w243023$ assembly) applied to $w905132$ (`auxiliary_polynomial_exists`), $w083629$ (`power_substitution_derivative_bound`), $w891132$ (`matrix_derivative_slot_weight_bound`), $w116947$ (the signed-minor certificate of `P.M71628`), $w040499$ (`frobenius_lift_substitution_property`, i.e. $w917626$), $w798526$ ($w927473$) and $w819788$ ($w486887$), in exactly the order of the $w243023$ implication above.
Second, $w537819$ at [P.M12257 91–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M12257.lean#L91-L92) is $w950044$ (`FinalNullMembership`), obtained from $w805172$ by the assembly $w088079$ (`assemble_final_null_membership`): it feeds in $w805172$, the closure $w451207$, the budget proof $w811882$ (`recursive_parameter_half_kappa22_bounds`, of type $w516225$) and the lifted-relations proof $w040499$ again, which is precisely the input list of $w779443$.
Third, $w660335$ at [P.M12257 94–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M12257.lean#L94-L99) is $w065262\,w401943$ (`IntegralNormalHeightBound orthogonalHeightConstant`), proved by $w642624$ (`holds_productBound_of_vanishing`) from $w769608$ (`height_relation_bound`, the integral solution at $w854341$), from $w537819$ (`witt_relation_assembly` in reading names), and from the presentation, transfer, block-size prime-selection (`w530777`), five-times-square, discriminant, and subspace-height-step (`w284263`, `NormalHeightFromBoundedWeights`) inputs listed in the displayed application at [ComputableSubspaceConstantsAssembly](../Edition/P/ExplicitBounds/C/ComputableSubspaceConstantsAssembly.lean#L106-L111).
Finally $w353223$ at line 101 is $w155753\,w772914$, from $w660335$ by the single transfer $w210885$ (`finite_place_bound_of_initial_bound`), reading [transferred_height_bound](../Edition/P/ExplicitBounds/C/ComputableSubspaceConstantsAssembly.lean#L113-L114).
So the `P.M12257` instance is unconditional — its $w401943$ already contains the selection bound composed with the transfer bound — but the null-membership hypothesis has been internalized at the cost of the extra transfer wrapper $w298913$.

### The `P.M21481` route: prime selection in the hole of $w083402$

The `P.M21481` route makes the opposite trade: the Witt input is an explicit hypothesis. Its null-membership constructor is $w835963$ at [P.M21481 30–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L30-L35), reading [null_membership_of_aux_and_witt_split](../Edition/P/ExplicitBounds/S/SubspaceTheoremExplicitBoundAssembly.lean#L36-L43).
From $aux:w722405$ (`ExactWeightPolynomialExistence`, the counting output) and $hWitt:w185718$ (`WittSubstitutionFactorization`, the extraction output) it forms $w722422$ (`binary_form_reduction_assembly`) applied to $aux$, $hWitt$, $w891132$, $w116947$, $w855810$, $w948666$ and $w971573$, and then closes it with $w705753$ (`auxiliary_null_membership_of_bounds`) applied to $w451207$, $w811882$ and $w855810$ again.
This is the parallel framework, not the `P.M92893` one: in reading names its assembly implication is `ExactWeightPolynomialExistence → WittSubstitutionFactorization → DerivativePreservesLowerWeight → SignedMinorReductionStatement → LiftedRelationMembership → WeightedEvaluationReduction2 → EvaluationDivisibilityReduction → BinaryFormProductReduction`, and its closure assembly is `BinaryFormProductReduction → ProductNullSpaceClosure → HalfWeightBudgetBounds → LiftedRelationMembership → AuxiliaryNullMembership` ([WittAuxiliaryReductionStatements](../Edition/P/ExplicitBounds/W/WittAuxiliaryReductionStatements.lean#L132-L144)).
The parallel statements use presentation variables and equations and the complexity bound $w040448$ in place of multi-index variables and $w898457$.
The shared inputs are nevertheless the same objects in the relevant positions: $w891132$ (derivative lower weight), $w116947$ (the `P.M71628` certificate) and $w451207$ (the `P.M88377` closure), plus the lifted-relations proof $w855810$ used twice, once in each assembly.
The output type is $w095365$ (`AuxiliaryNullMembership`): for $N\ge2$, $d\ge1$, each prime above the complexity bound, and ring maps $\sigma$ with nonzero determinant constant terms, weights $c$ and $h'$ in the same ranges as before, and integers $M,M_0$ prime to $p$ with $j_1\ne j_2$ and $shiftCoeff2\le d$, there exist exponents $e_i$ such that the Frobenius lift of the product
of energy, $g$ and `fifthSingleton` factors, with `fifthSingleton` exponents
$e_i$, lies in the level-$(d+1)$ auxiliary null space.

With $alg:w095365$ in hand, $w083402$ at [P.M21481 40–62](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L40-L62) proves $w155753\,w679185$ by $w570099$ (`reduction_via_place_log_norms`) and $w510543$ (`reduction_via_row_and_exponent_cases`) around $w135334$ (`bounded_weight_height_of_prime_bounds`), whose arguments are a prime-selection hole, $w657409$ (`bound_of_prime_selection_five_mul_sq`), $w981804$ (`auxiliary_presentation_bounds`), $w506782$ (`log_discr_bounds`), the integral solution $w781435$, and $alg$.
Reading $w135334$ at [BoundedWeightHeightAssembly](../Edition/P/ExplicitBounds/B/BoundedWeightHeightAssembly.lean#L16-L22), the hole must supply, for all $N,q,d,t,u$ with $2\le N$ and $1\le d$, a `NumberFieldPrimeSelectionBound` for the presentation variable and equation types at block parameters $(wittOrder+1,\ d+1,\ 5\cdot complexity^{2})$ and with both numerical limits equal to $B\,N q d t u=2^{w701091\,N q d t u}$; with $c_F=w854341$ from $w781435$, the conclusion of $w135334$ is then the bounded-weight orthogonal height bound at $(B+1)(c_F+1)=(2^{w701091}+1)(w854341+1)$, the inner function of $w679185$, and the two reductions ($w510543$ by rows and exponents, then $w570099$ by place log norms, i.e. through `adjustedHeightThreshold`) turn it into the $w155753$ shape.

Lines 44–62 prove the uniform selection bound for this presentation. A
specific prime appears only when the bound is applied to admissible input data
(`P.M56484:104–119`).
It destructures $w981804$ as $\langle hL,hR,hs,hm,-\rangle$ (available to the subsequent `omega` calls), takes $bound:=w200403$ (`growth_mul_transfer_bound_le_two_pow`), which bounds $\bigl(\mathrm{enlargeGrowth}(\dots,\mathrm{transferBound}(5\cdot complexity^{2}))+1\bigr)\cdot\mathrm{transferBound}(5\cdot complexity^{2})$ by $2^{w701091}$, and proves $\mathrm{card}(\text{equations})<\mathrm{card}(\text{variables})$ by `simp only [Fintype.card_sum, Fintype.card_fin]` followed by `omega` (lines 46–48).
It then uses $complexity\le5\cdot complexity^{2}$ (lines 49–50, `Nat.le_self_pow` composed with `Nat.le_mul_of_pos_left`), generalizes $5\cdot complexity^{2}$ to a fresh $k$, and records $k\cdot k\le transferBound\,k$ from `IntegralCoordinateTransfer.code_size_satisfies_reduction.1`.
The strict inequality shows that the **variable** count is positive.
Thus $a=(\text{variable count})\cdot d>0$ by `Nat.mul_pos` (line 55).
This supplies both $|\mathrm{Unit}|\le a$ and $0<a$ in line 58.
The selection is then $prime\_selection\_bound\_mono\ (\text{code\_size}.2\ d\ \dots\ (\text{uniform\_selection}\ \dots\ Unit\ \dots\ pos\ pos\ \dots))$, where $w794403$ (`uniform_selection`) is the statement proved in `P.M51623` at [P.M51623 32–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51623.lean#L32-L33) — the same uniform selection already noted above as shared with Effective Roth, here instantiated at `Unit` with the product cardinality computed by `Fintype.card_prod` and `Fintype.card_fin` — and the remaining `?_` goal is closed after the `refine` by the same cardinality rewriting and `Nat.mul_le_mul_right d card.le` (lines 61–62).
Finally $prime\_selection\_bound\_mono$ (reading [PrimeSelectionBoundEnlargement](../Edition/P/ExplicitBounds/P/PrimeSelectionBoundEnlargement.lean#L14-L16)) enlarges both numerical limits to $2^{w701091}$: the $J$-limit by $\mathrm{enlarge}\le\mathrm{enlarge}+1\le(\mathrm{enlarge}+1)\cdot\mathrm{transferBound}\,k$ composed with $bound$, and the $Q$-limit by $bound$ itself, the last two arguments on line 60.
Note that monotonicity here is only in the two numerical limits $J_0\le J_1$ and $Q\le Q_1$ of the selection bound, with $d$, the index types, and the block parameters $n,s,k$ fixed; nothing is selected at this stage beyond what `uniform_selection` already provides for the presentation.

### From $w155753\,w679185$ to the single explicit bound

It remains to compare the assembled function $w679185$ with the closed form $A$ of the guide statement.
Two theorems in `P.M21481` do this.
The first, $w586875$ at [P.M21481 67–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L67-L82), bounds $w679185\,N q d t u$ in the tower notation $w098372\,0\,y\,14$ under $1\le N$, $20\le y$ and $w701091\,N q d\,(2t+1)\,u\le2^{y}$.
The shift comes from `normalHeightTransferConstant`. Both `small_logSizeBound`
($w003917$) and the product estimates $w104703$ use $2t+1$. In the notation
of `TowerBelow` (`P.M26213:27`), $w098372\,0\,y\,c\,a$ means $a\le 2^{2^{y+c}}$.
The second, $w069831$ at [P.M21481 84–151](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L84-L151), assumes $2\le n$ and concludes the assembled threshold at parameters $(n,R,d,t)$ is at most $w311950\,n R d t$.
In the following calculation $\ell(x)=\lfloor\log_2 x\rfloor$.
With $W=(d+1)^{7}(t+1)^{6}(\ell((d+1)(t+1))+1)^{7}$ and $G=(16(n+R+1))^{3n+38}W$ and $y=109+(\ell(G)+1)$ (lines 87–90), it applies $w586875$ at $N=\binom nk$ for $k<n$, at $t'=2(n+R+1)(n^{2}(t+1)-1+1)-1$ and at $u$ bounded by $2R^{n}n^{2}(n+R+1)(t+1)$, using $1\le\binom nk\le2^{n}$ and the two cancellations $n^{2}(t+1)-1+1=n^{2}(t+1)$ and $1\le2(n+R+1)(n^{2}(t+1))$ (lines 99–102 and 106–110), and sums over $k$ by `Finset.sum_le_card_nsmul` (lines 112–115).
For each of $n,R,t,d,R^{n},2^{n},4^{n},n!$, lines 117–127 give a bound
$2^a$ with $a\le 2^y$. Hence $w723694$ (lines 64–65) gives level zero,
or $2^{2^y}$. The Minkowski bound is placed at level $12$, a combined
wedge bound at level $30$, and the assembled bound at level $40$
(lines 130–146). This last level gives $2^{2^{y+40}}$.
The closing computation at lines 148–151,

$$
2^{y+40}=(2^{5})^{30}\cdot2^{\ell(G)}\le(16(n+R+1))^{32}G
=(16(n+R+1))^{3n+70}W,
$$

bounds the **exponent** of the outer power of two. Raising $2$ to both
sides (line 147) gives the threshold $w311950\,n R d t=2^{(16(n+R+1))^{3n+70}W}$
(`P.M55144:5–6`). This is $A$ above, with $n$ here denoting the number
of variables $r$ and $t$ denoting the approximation parameter called $n$
in the statement.

The final assembly $w230480$ at [P.M21481 153–162](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L153-L162), reading [subspace_statement_of_aux_and_split](../Edition/P/ExplicitBounds/S/SubspaceTheoremExplicitBoundAssembly.lean#L163-L176), takes $aux$ and $hWitt$ and concludes the split subspace statement directly: it applies $w083402\,(w835963\,aux\,hWitt)$ — the height bound just proved — together with the wedge height bound, the successive-minima family, the Minkowski and reduced-basis bounds, the exceptional-subspace (`w428890`), complementary-wedge (`w316363`), compound-matrix and determinant laws, the rigid wedge, denominator (`w182257`), subspace-height, annihilator, and scaling bounds, and replaces the assembled threshold by $w311950$ using $w069831$ through the nonnegativity of the height-and-frame factor (`w164605`, the `lt_of_le_of_lt` step at lines 160–162).
Discharging $aux$ and $hWitt$ by the counting and extraction theorems traced above gives the split formulation at [P.M50883 12–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M50883.lean#L12-L14): $w399254=w230480\,(w142011\,(w148056\,w518264))\,(w899092\,w900008)$.
In reading names this is the single line `explicit_split_subspace_bound` at [ExplicitSubspaceHeightConclusion](../Edition/P/ExplicitBounds/E/ExplicitSubspaceHeightConclusion.lean#L17-L19), and the conversion to the statement in the form printed at the start of this guide is the following theorem in the same file.

Two cautions close the trace.
First, `P.M88377` and `P.M92893` contain no proofs: the closure $w294331$ and the three certificate statements are Props, and every application above is an application of an imported proof term ($w451207$, $w798526$, $w819788$, $w948666$, $w971573$, and their counterparts in the parallel framework) whose own proof lives in other modules.
Second, both routes use the finite-place transfer $w298913$.
The `P.M12257` route supplies the null-membership proof internally.
In `P.M21481`, $w083402$ takes null membership as an input, $w835963$
supplies it, and the adjusted threshold includes an extra substitution term.
Only the second route is used in the comparison with $A$ above.
Directly shared inputs between the two assemblies include $w891132$, the binary certificate $w116947$, the closure $w451207$ (of $w294331$), $w657409$, and $w506782$ (alongside the parallel lifted-relations counterparts), whereas the counting polynomial $w722405$, extraction $w185718$, and uniform selection $w794403$ enter directly in `P.M21481` (while `P.M12257` consumes $w905132$ and the packaged block-size selection $w530777$).

To inspect the gap argument in part 10 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), follow the [inventory instructions](../CONTRIBUTING.md#trace-the-mathematics) and run

```sh
python3 scripts/inventory.py --read . project-11 P.M49589 | cat -n | sed -n '250,315p'
```

## Line-anchored passage translation: the gap-relative entry point

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-11, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-11 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

Fix a function `w939421` of five natural arguments. The proposition
`w155753 w939421` at `P.M51821:20–35` asks whether the function gives a
sufficient threshold for a height bound. It leaves the choice of function
to the application. Compare the [teaching definition](../EffectiveSubspace/Basic.lean#L171-L186)
with the [specific bound used in the proof](../EffectiveSubspace/Assembly.lean#L263-L268).

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w155753` | `P.M51821:20–35` | `def w155753 (w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N q d t u : ℕ), 2 ≤ N → ∀ (F) [NumberField F], finrank ℚ F = d → ∀ (B : Fin q → Matrix ...), (∀ f, (B f).det ≠ 0) → ... → ∀ ξ ≠ 0, (∀ b, ξ ⬝ᵥ ... = 0) → v818239 ξ ≤ J / ((u : ℝ) + 1)` | the intermediate orthogonal-height statement, parametric in the bound function: reading name `OrthogonalHeightBoundWith` |
| `w715702` | `P.M51821:11–12` | `def w715702 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ := max 1 (⨆ f, ⨆ i, ⨆ j, house ((B f i j : 𝓞 F) : F))` | house maximum of a matrix family, at least `1`: reading name `matrixFamilyHouse` |
| `w577833` | `P.M51821:13–15` | `def w577833 (B) (f) (i) (x) : F := ∑ j, ((B f i j : 𝓞 F) : F) * x j` | one row of matrix `B f` applied to a vector `x`: reading name `blockMatrixRow` |
| `w386711` | `P.M51821:17–18` | `def w386711 (T) (B) : ℝ := 1 + Real.log \|(discr F : ℝ)\| + Real.log (w285502 T) + Real.log (w715702 B)` | log-size budget of the field, the place set `T`, and the matrices: reading name `matrixLogBound` |
| `v818239` | `Edition/P/Roth/O/OrthogonalVectorHeightSpecifications.lean:40` | `absoluteLogProjectiveHeight ξ ≤ J / ((u : ℝ) + 1)` | absolute logarithmic projective height of the annihilating vector |

### The statement read in order (`P.M51821:20–35`)

Fix `N ≥ 2`, a number field `F` of degree `d = finrank ℚ F`, parameters
`q, t, u`, and for each place a choice of matrix index
(`w254510` at infinite places, `w461042` at finite places). The data are a
family of `q` matrices `B f` over `𝓞 F`, all nonsingular, and `N − 1` integral
vectors `y b` which are linearly independent over `F` when read in `F`. Fix
weights `c w i ≤ 1` at infinite places, exponents `a v i` at finite places in
`T`, and a scale `J`. The hypotheses are, in source order:

1. **Infinite-place bounds.** For every infinite place `w`, row `i`, and vector
   `b`: the `w`-absolute value of row `i` of the selected matrix `B (w254510 w)`
   applied to `y b` is at most `Real.exp (c w i * J)`. Each row of each `y b` is
   controlled at its own weight `c w i ≤ 1`.
2. **Finite-place bounds.** For every `v ∈ T`, row `i`, and vector `b`: row `i` of
   `B (w461042 v)` applied to `y b`, measured at `v`, is at most the inverse of `absNorm v ^ a v i`. So at the
   finitely many places in `T` the row values are small in the `v`-adic sense,
   with prescribed exponents.
3. **The saving.** The weighted total
   `(∑ w, ∑ i, (w.mult : ℝ) * c w i) * J − ∑ v ∈ T, ∑ i, (a v i) * log(absNorm v)`
   is at most `−(d * J / (t + 1))`. Equivalently, the finite-place sum must
   exceed or equal the weighted infinite-place sum times `J` plus
   `d * J / (t + 1)`. This is a positive margin when `J > 0`.
4. **The size hypothesis.** `(w939421 N q d t u : ℝ) * w386711 T B ≤ J`. The
   scale `J` dominates the bound function times the log-size budget of item
   `w386711`. The bound function is the only unspecified constant of the
   statement. Any proof of this shape must name it.

Every nonzero `ξ : Fin N → F` with `ξ ⬝ᵥ y b = 0` for every `b` satisfies
`v818239 ξ ≤ J / (u + 1)`. The independent vectors span a hyperplane, so
their annihilator is a line. Choosing a different nonzero normal rescales
`ξ` and preserves its projective height.

For fixed positive `J`, increasing `u` sharpens the conclusion. It also
changes the argument of the threshold in hypothesis 4. The definition
imposes no monotonicity condition on `w939421`.

### Upstream results used here

The [assembly](../EffectiveSubspace/Assembly.lean#L263-L268) uses elimination
and uniform selection to supply the required bound. The
[shared selection proof](../Notes/SharedSelection/Check.lean#L76-L77)
then proves the published statement. Here are the other inputs to follow.

- The two input constructions of the guide body: the counting polynomial
  (`P.M17711`, `P.M56745`, `P.M42929`, `P.M44981`) and the common-factor
  extraction (`P.M23324`, `P.M51462`, `P.M42929`), assembled as `w399254` at
  `P.M50883:12–14`. Already traced in the guide above.
- The house of an entry. For $a$ in a number field, `house a` is the largest
  modulus $|\sigma(a)|$ over the complex embeddings $\sigma$. The matrix size
  [`matrixFamilyHouse`](../Edition/P/Roth/O/OrthogonalVectorHeightSpecifications.lean#L16-L17)
  takes the supremum of the houses of all entries of all matrices in the
  family, then takes the maximum with $1$. The floor at $1$ keeps its
  logarithm nonnegative when the budget
  [`matrixLogBound`](../Edition/P/Roth/O/OrthogonalVectorHeightSpecifications.lean#L22-L23)
  adds that logarithm.
- The norm product over a finite set of places. The quantity `w285502 T`,
  reading name
  [`placesNormProduct`](../Edition/P/Roth/S/SubspaceTheoremEffectiveStatements.lean#L30-L31),
  is the product over $v\in T$ of the absolute norm of the maximal ideal at
  $v$. An empty $T$ gives the empty product $1$, so its logarithm contributes
  nothing. The same logarithm appears in `matrixLogBound` above and in
  [`subspaceHeightParameter`](../Edition/P/Roth/S/SubspaceTheoremEffectiveStatements.lean#L33-L34),
  beside the list height and the logarithm of the discriminant.
- The absolute logarithmic projective height. The quantity `v818239`,
  reading name
  [`absoluteLogProjectiveHeight`](../Edition/P/Roth/S/SubspaceTheoremEffectiveStatements.lean#L24),
  is the logarithm of
  [`relativeMultiplicativeHeight`](../Edition/P/Roth/S/SubspaceTheoremEffectiveStatements.lean#L21-L22)
  divided by the degree of the field. That product runs over every infinite
  place, with the largest coordinate modulus raised to the multiplicity of
  the place, and over every finite place, with the largest coordinate value
  there. A form is measured by first adding a coordinate $1$
  ([`formHeight2`](../Edition/P/Roth/S/SubspaceTheoremEffectiveStatements.lean#L26)).
  In the orthogonal vector statement this height of the annihilating vector
  is the quantity bounded by $J/(u+1)$
  ([line 40](../Edition/P/Roth/O/OrthogonalVectorHeightSpecifications.lean#L40)).
<!-- passage-translation:end -->
