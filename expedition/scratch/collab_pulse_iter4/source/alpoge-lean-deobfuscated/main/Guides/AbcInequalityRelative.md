# Relative abc and the two all-degree slopes

Why does one statement have proofs in two projects? The two wrappers supply **different conjuncts**. One controls the cost of passing from a base field to an extension. The other gives two estimates over arbitrary number fields, with a tradeoff between the coefficients of the radical and the discriminant.

This guide follows the original Alpöge–Anonymous–Claude sources. Line references in prose point into the original archive modules, recoverable byte-for-byte with `python3 scripts/edition.py --restore <project> <module>`. Inline links point into the reading edition under `Edition/` (and the two wrappers under `EntryPoints/`); `Statements.AbcInequalityRelative` has no opening header (zero offset), while every other linked `Edition/` module carries a 4- or 5-line `/- Reading edition ... -/` comment plus a blank line (shifting lines by 5 or 6), and several linked modules also carry wrapped continuation lines (for `project-13`, `P.M47699` [1]; for `project-02`, `P.M72587` [22], `P.M34108` [13 breaks across 12 archive lines], `P.M85510` [6], `P.M47063` [5], `P.M21881` [2], `P.M28987` [2], `P.M55066` [2], `P.M26741` [1], `P.M33428` [1], `P.M51186` [1], and `P.M59490` [1]). In the repository, `project-02` and `project-13` are separate namespaces, and ten linked module names denote different modules in the two projects (`P.M09223`, `P.M26075`, `P.M26213`, `P.M47063`, `P.M55066`, `P.M66040`, `P.M70210`, `P.M71358`, `P.M84298`, and `P.M95527`, whereas `Statements.AbcInequalityRelative` and `P.M13756` are identical in both); each Part A or Part B link below resolves within its own project. This is a source walkthrough without a fresh Lean build or an independent check of the imported estimates.

## Read the statement before combining the results

The copies of [`Statements.AbcInequalityRelative`](../Edition/Statements/AbcInequalityRelative.lean) in `project-13` and `project-02` have the same SHA-256 digest. [Lines 14–18](../Edition/Statements/AbcInequalityRelative.lean#L14-L18) define the height and radical. For a number field $F$ write

$$
d_F=[F:\mathbb Q],\qquad
D_F=\frac{\log|\operatorname{disc}F|}{d_F},\qquad
L_F=1+\log d_F.
$$

For $x\in F$ with $x\ne0,1$, put $h=\operatorname{logHeight}_1(x)/d_F$ and

$$
R=\frac1{d_F}\sum_{\substack{v\text{ finite}\\v(x)\ne1\ \text{or}\ v(x-1)\ne1}}\log N\mathfrak p_v.
$$

Here $v$ is multiplicative, so $1$ is the unit value. A place satisfying both tests contributes once. In the [rational abc statement](../RATIONAL_ABC.md), the variables are positive coprime integers satisfying an addition relation. Here the input is one field element. The degree and discriminant in $D_F$ are absolute, even in a relative extension.

Write $\varepsilon_j=1/(j+1)$, $T_1(z)=2^z$, $T_2(z)=2^{2^z}$ and $U(r,n)=((r+3)!)^{160}(n+2)^2$. All indices are natural numbers. The public statement at [lines 61–68](../Edition/Statements/AbcInequalityRelative.lean#L61-L68) has the form $A\land(B_2\land B_1)$.

| Part | Public lines | Inequality |
| --- | --- | --- |
| $A$ | [25–36](../Edition/Statements/AbcInequalityRelative.lean#L25-L36) | For $[F:k]=r$, $h\le(1+\varepsilon_n)(R+D_F)+T_2(U(r,n))(D_k+L_k^{T_1(U(r,n))})$. |
| $B_2$ | [43–46](../Edition/Statements/AbcInequalityRelative.lean#L43-L46), [54](../Edition/Statements/AbcInequalityRelative.lean#L54) | $h\le(2+\varepsilon_t)(R+D_F)+2^{(4096(t+1))^{864}}L_F^{2^{60}}$. |
| $B_1$ | [43–48](../Edition/Statements/AbcInequalityRelative.lean#L43-L48), [56–57](../Edition/Statements/AbcInequalityRelative.lean#L56-L57) | $h\le(1+\varepsilon_t)R+B_tD_F+C_tL_F^{B_t}$, where $B_t=2^{2^{13}(t+2)}$ and $C_t=T_2(2^{16}(t+2))$. |

The smaller slope on $R$ in $B_1$ comes with a much larger coefficient on $D_F$. The exponents in Lean associate to the right.

* [Relative adapter](../EntryPoints/project-13/AbcInequalityRelativeA.lean#L22-L29) · [`project-13 Statements.AbcInequalityRelativeProvedA 10–17`](../Edition/Statements/AbcInequalityRelativeProvedA.lean#L15-L22) identifies $A$ with `w439130.w078010.w968224` by `rfl`. The proof travels back along that equality by `Eq.mpr`.
* [All-degrees adapter](../EntryPoints/project-02/AbcInequalityRelativeB.lean#L22-L32) · [`project-02 Statements.AbcInequalityRelativeProvedB 10–20`](../Edition/Statements/AbcInequalityRelativeProvedB.lean#L15-L25) first pairs `w371920` and `w166037`, then uses `Eq.mpr` to obtain $B_2\land B_1$. Each wrapper concludes just its named part. Even identical source text in the two projects does not put both imported proofs in a single Lean environment.

The [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and [inventory instructions](../CONTRIBUTING.md#trace-the-mathematics) let you read any cited range. The modules below span parts 11 and 12 for `project-13` and parts 3 and 4 for `project-02`. With those archives in the current directory, try

```sh
python3 scripts/inventory.py --read . project-13 P.M12149 | cat -n | sed -n '91,106p'
python3 scripts/inventory.py --read . project-02 P.M33494 | cat -n | sed -n '122,177p'
```

## Project 13 · why the relative degree counts descent steps

[`P.M23062 25–54`](../Edition/P/Arithmetic/F/FixedDegreeAbcProofAssembly.lean#L30-L59) assembles a record of inputs and applies `w179407`. Follow [`P.M71211 70–82`](../Edition/P/Arithmetic/R/RelativeAbcProofInterfaces.lean#L75-L87) to its last field `w691511`, supplied by `w113920` in [`P.M12149 133–154`](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L139-L160). The zero-degree case contradicts positivity of the rank. In positive degree the argument first proves the bound with recursive constants, then enlarges them to the displayed powers of two.

### The point being constrained

Let $a_i$ be the coefficient of $X^i$ in the characteristic polynomial of multiplication by $x$ on $F$ as a $k$-vector space, $0\le i<r$. This gives a point $a\in k^r$ even if $x$ generates a proper subfield of $F$. Using its minimal polynomial instead would change the number of coordinates. See `P.M04379` [`164–166`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L170-L172), [`365–369`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L371-L375). One input is

$$
h\le \sum_{i<r}h_k(a_i)+r.
$$

The proof builds polynomial equations through $a$, allowing $s$ of its coordinates to be free. In [`P.M25510 13–27`](../Edition/P/Vojta/R/RationalTangentSystemsAndScaledEmbeddings.lean#L18-L32) the map `𝓛.e` selects the free indices. A tuple $c$ supplies parameters for the equations, with cost $H(c)=1+\sum_i h_k(c_i)$ ([`P.M04379 34`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L40)). The condition `w960950` at [`P.M04379 315–320`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L321-L326) specializes the equations using $c$. Read its underlying test in [`P.M83604 33–37`](../Edition/P/Vojta/E/EffectivePolynomialSizePredicates.lean#L38-L42). Every equation indexed outside the free set vanishes, and a tangent vector satisfying the linearized equations and zero on the free coordinates must be zero.

### How a large height removes one free coordinate

Write $Y_E(k)=D_k+L_k^E\ge1$ (`P.M35784` [`17–18`](../Edition/P/NumberFields/P/PeriodBoundStatementInterfaces.lean#L23-L24), [`52–54`](../Edition/P/NumberFields/P/PeriodBoundStatementInterfaces.lean#L58-L60)). The internal estimate starts with $s=r$, $L=r+n+2$ and constants $2D_{s,L}$ and $E_{s,L}$ from [`P.M83655 242–249`](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L248-L255). Suppose this estimate fails. Then [`P.M44300 401–414`](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L406-L419) gives

$$
h-R-D_F\ge \frac{h}{n+2},\qquad
2D_{r,L}Y_{E_{r,L}}(k)<h.
$$

The first inequality follows by inverting $1+1/(n+1)=(n+2)/(n+1)$. The second pays for the initial system with no constrained coordinates and $H(c)=1$, since $1+Y\le2Y$. This is exactly the initialization in [`P.M12149 91–106`](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L97-L112) using [`P.M79257 474–475`](../Edition/P/Arithmetic/F/FiltrationPowersAndTrivialSystem.lean#L480-L481).

The induction at [`P.M12149 32–89`](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L38-L95) rules out a system of size at most $2^{2^L}$ through $a$ with $s$ free coordinates and

$$
D_{s,L}\big(H(c)+Y_{E_{s,L}}(k)\big)\le h.
$$

1. **Produce a relation.** At positive $s$, [`P.M70845 466–475`](../Edition/P/Arithmetic/P/PolynomialSizeAndWittSpanEstimates.lean#L472-L481) obtains a nonzero polynomial over $k$ vanishing on the free coordinates. Its degree is at most $g$ and each coefficient has height at most $gH(c)$, with $g$ defined by `w903182` in [`P.M83655 237`](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L243). See [`P.M47699 20–21`](../Edition/P/Vojta/P/PeriodRepresentationModelData.lean#L26-L27) for the exact meaning of this relation.
2. **Use the relation.** The input `w634614` in [`P.M04379 333–338`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L339-L344) reduces $s$ by one, preserving the point and tangent condition. The new size is bounded by $(g+2)^{r+3}$, and the increase in $H(c)$ is at most $(g+1)^r gH(c)$. Hence $H(c')\le(g+1)^{r+1}H(c)$.
3. **Pay for the next step.** Increase $L$ by $8(r+3)+1460(r+11)$. In `P.M83655` [`235–249`](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L241-L255), [`262–280`](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L268-L286) the coefficient recurrence multiplies the next coefficient by $(g+1)^{r+1}$ and a separate double power of two needed to obtain the relation. The exponent recurrence takes a maximum. Thus both the current relation and the remaining induction fit the original inequality.
4. **Stop at zero.** With no free coordinates, [`P.M04379 342–344`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L348-L350) gives a strict upper bound on $\sum_i h_k(a_i)+r$ by the base coefficient times $H(c)$. This contradicts the displayed induction hypothesis and the lower bound from the characteristic polynomial.

Where does the relation in step 1 come from? In [`P.M44300 260–288`](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L265-L293) a zero free coordinate gives one immediately. Otherwise a dichotomy gives either the desired relation or a family of formal curves (`P.M04379` [`182–186`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L188-L192), [`346–351`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L352-L357)). In the latter branch the proof obtains a nonzero vector $u$ and combines tangent rows with coefficients $u_j$ ([`P.M44300 329–353`](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L334-L358)). The resulting row is nonzero because its entries on the selected coordinates recover $u$. The imported estimate at [lines 357–365](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L362-L370) yields, with $\Delta=h-R-D_F$,

$$
\Delta-S\le\frac{h}{2(n+2)}+1.
$$

Compare this with $\Delta\ge h/(n+2)$. Together they force $h\le2(n+2)(S+1)$. [Lines 305–315](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L310-L320) and [366–367](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L371-L372) instead give $h\ge M+1$ and $M\ge2(n+2)(S+1)$. The final contradiction is isolated at [lines 246–255](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L251-L260). Obtaining the estimate for that tangent row is a substantial input.

Finally `P.M12149` [`113–128`](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L119-L134), [`141–154`](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L147-L160) proves $2D_{r,L}\le T_2(U(r,n))$ and $E_{r,L}\le T_1(U(r,n))$ and uses $L_k\ge1$. [The number-field guide](AbcInequalityFields.md) explains the specialization $k=\mathbb Q$.

See the line-anchored passage translation below for the combined row, the imported estimate, and the closing arithmetic.

## Line-anchored passage translation: the tangent row and its estimate

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-13, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-13 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

The branch is the second alternative of the dichotomy above: no free coordinate
vanishes, a family of formal curves is available, and the proof must manufacture
one nonzero tangent row whose height can be bounded. Three pieces do the work.
A combined row is built from a nonzero coefficient vector and shown nonzero.
A single-row estimate controls the directional derivatives of a family of
polynomials. The resulting upper bound on `ht x₀` contradicts `M + 1 ≤ ht x₀`
once line 366 gives `2 * (n + 2) * (S + 1) ≤ M`.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w465302` | `P.M44300:246–255` | `theorem w465302 {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E) (hg : ((1 : ℕ) : ℝ) * E − S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M) (hH : (M : ℝ) + 1 ≤ H) : False` | the isolated closing arithmetic: reading name `contradiction_of_height_gap` |
| `w152924` | `P.M44300:108–111` | `theorem w152924 {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F) {G X : ℝ} (hX : 0 ≤ X) (hG : w360535 x V G) (hfin : ∀ w, w868657 w x (V 0)) (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1` | the imported estimate for one row: reading name `tangent_height_le_of_single_row` |
| `w939350` | `P.M44300:329–330` | `obtain ⟨u, hu0, w942800, w573938⟩ := w939350 k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r w172253 c' x V A (ht x₀) ...` | supplies the nonzero coefficient vector `u` and the two transport packages |
| `w360535` | `P.M44300:108–112` | `hG : w360535 x V G` with `obtain ⟨S, o, o', -, hsum, hC⟩ := hG` in the proof | height data at finite and infinite places for the gap `G` |

### The combined row (`P.M44300:329–353`)

Line 329 obtains `u` from `w939350`, applied to the formal-curve data
`c', x, V, A`, the size `ht x₀`, and the bounds already proved
(`w529567`, `hsum`, and the size conditions). The components are: `u` itself,
`hu0 : u ≠ 0`, the finite-place transport `w942800`, and the infinite-place
transport `w573938`. The combined row is the single row

```lean
v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l
```

(`P.M44300:331`), where `v` is the family of tangent rows from the dichotomy.
So `v₁ 0 l` is the `u`-combination of the `l`th entries of those rows.

Nonvanishing is `hli` (`P.M44300:332–341`). The row `v₁.row` is linearly
independent as a map from `Fin 1`, which for a single row means the row is
nonzero. The proof picks `j₀` with `u j₀ ≠ 0` (possible by `hu0`), assumes
`v₁.row 0 = 0` and evaluates this equality at `𝓛.e j₀`, and simplifies with
`w573381.1`, the statement that the selected coordinates of the rows `v j`
recover the basis vectors. The result is `u j₀ = 0`, a contradiction. In the
guide's words: the entries on the selected coordinates recover `u`.

Membership in the tangent data is `w646888` (`P.M44300:342–347`). For any
coefficient row `c₀`, the vector `fun j => c₀ 0 * u j` is fed to the dichotomy
alternative `w833760`, which returns a formal-curve witness whose derivative
identity, after `Finset.mul_sum` and `mul_assoc`, is the same identity for the
combined row. The key computational identity is `w908846`
(`P.M44300:348–353`):

```lean
∀ i, Matrix.vecMul u V (f i) = ∑ l, aeval (w913974 k d x₀) (pderiv l (ξ i)) * v₁ 0 l
```

Both sides are expanded by `simp only` against `(hf i).2` (the derivative
identity for `f i` in the formal-curve data) and the definition of `v₁`. Then
`Finset.sum_comm` swaps the two finite sums, and `ring` closes each summand.
Thus `Matrix.vecMul u V (f i)` is the derivative of the polynomial
`ξ i` along `v₁` at the coefficient vector of the characteristic polynomial of `x₀`.

### The imported estimate at the call site (`P.M44300:354–365`)

Set `X = ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)`. Nonnegativity `hX` is
`P.M44300:354–356`. The estimate `w152924` is then applied with three inputs:

1. **The height data.** Let `a = w913974 k d x₀`. Index by those `i` for
   which `xξ i = aeval a (ξ i)` is nonzero. Write `Vξ 0 i` for the sum of
   partial derivatives times the entries of `v₁` in `w908846`. These are
   the coordinates and the row that `w152924` receives. The term
   `w169087 k F x₀ 1 v₁ hd hx0 hx1 hli w646888` supplies
   `w360535 xξ Vξ G`. See the [type of this construction](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L198-L208).
2. **A correction at each finite place.** For `w`, unpack `w942800 w` as
   `⟨c₀, hc₀, hl⟩`. The same `c₀` works for all `i`. Apply `hl` to `f i`,
   then rewrite using `(hf i).1` and `w908846 i`. This gives the
   [corrected ratio bound](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L28-L29).
3. **The infinite-place bound.** For any infinite place `w`, apply
   `w573938 w` to `f i`. The same two rewrites give
   `w (Vξ 0 i / xξ i) ≤ Real.exp X`.

The conclusion `w510611` is `G ≤ X + 1` for the `G` supplied in item 1. At this
call site `G` is the quantity `E − S` in the normalization of `w465302`: with
`H = ht x₀` and `E` the normalized height from `w647923`, the conclusion is
`E − S ≤ H / (2 * (n + 2)) + 1`, the hypothesis `hg` of `w465302`. The statement
of `w152924` itself (`P.M44300:108–111`) is a one-row product formula estimate:
the finite places contribute at most `0` (`w539228` in its proof), each infinite
place contributes at most `log N` for `N = ⌈exp X⌉`, and summing with the
multiplicities gives `G ≤ log N ≤ X + 1`. The proof of this bound occupies `P.M44300:112–151`.

### Closing the branch (`P.M44300:246–255, 366–367`)

The bound
`(M : ℝ) + 1 ≤ ht x₀` is `w513829` (`P.M44300:305–315`), proved from
`M + 1 ≤ 2 ^ 2 ^ M` and the size hypothesis `w619423`. The bound
`2 * (n + 2) * (S + 1) ≤ M` is `w433931` at line 366, by `hM` and the scale
comparison `w376118`. Line 367 applies `w465302` to `w647923` (the hypothesis
`H / (n + 2) ≤ E`), `w510611`, `w433931` and `w513829`.

Combine `hE : H / (n + 2) ≤ E` with `hg` after `push_cast`. Since
`H / (n + 2) = 2 * (H / (2 * (n + 2)))`, linear arithmetic gives `H / (2 * (n + 2)) ≤ S + 1`, hence
`H ≤ 2 * (n + 2) * (S + 1)`. But `2 * (n + 2) * (S + 1) ≤ M` and `M + 1 ≤ H`
give `H ≥ M + 1 > 2 * (n + 2) * (S + 1) ≥ H`, a contradiction, closed by
`nlinarith`. In the guide's notation with `Δ = h − R − D_F`, this is the step
`Δ − S ≤ h / (2(n + 2)) + 1` against `Δ ≥ h / (n + 2)`, forcing
`h ≤ 2(n + 2)(S + 1) ≤ M`, against `h ≥ M + 1`. The reading edition is
`contradiction_of_height_gap` at
`Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean:251`.

### Upstream results used here

The following inputs enter at the indicated lines.

**The supply of the coefficient vector.** The term `w939350` is the
`SmallTangentRelationExists` hypothesis of the step theorem
([lines 415–417](../Edition/P/Arithmetic/W/WittSubstitutionFiltrationLemmas.lean#L415-L417)).
Its statement
([lines 386–393](../Edition/P/Arithmetic/W/WittSubstitutionFiltrationLemmas.lean#L386-L393))
takes a field, scale parameters `K k L s r`, a system with parameters
`c`, extended coordinates `x`, and matrices `V` and `A`. It asks for
`0 < k`, `k ≤ 2 ^ L`, positive `s` and `r`, `s + r ≤ K`, a size bound
on the system, the field conditions at `x`, a scale bound with
`J` on the right, and `∑ l, ht (x l) ≤ K * J`. It returns
`hasSmallTangentRelation x V (J / k)`
([lines 360–363](../Edition/P/Arithmetic/W/WittSubstitutionFiltrationLemmas.lean#L360-L363)):
a nonzero coefficient vector `a` such that the combined row
`Matrix.vecMul a V` has a correction at every finite place and
`w (Matrix.vecMul a V l / x l) ≤ Real.exp (J / k)` at every infinite
place. At this call site `K = S ^ 3`, `k = 2 * (n + 2)`,
`L = L + 8 * (d + 3)`, `s = 𝓛.s`, and `J = ht x₀`. The hypotheses fed
in are the scale comparison `w529567`, the height sum `hsum`, and the
field conditions `w552858`, with the size bound weakened to match.
The returned vector is `u`. Its finite-place part is `w942800` and
its infinite-place part is `w573938`, and the exponent is
`ht x₀ / (2 * (n + 2))`, which is the `X` of the estimate below. The
proof that supplies this hypothesis sits upstream. The reduction
that produces it from filtration and stage-chain inputs is
`SmallParameterEstimate`
([lines 412–414](../Edition/P/Arithmetic/W/WittSubstitutionFiltrationLemmas.lean#L412-L414)),
used here at its statement.

Three further inputs unfold as follows. Each one is a hypothesis of
the step theorem, so the trace states what the hypothesis gives at the
call site. The proof that supplies the hypothesis sits upstream.

**The dichotomy alternative and the recovery.** The alternative is the
second disjunct of `SmallAuxPolynomialOrFormalTangentLifts2`
([lines 352–357](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L352-L357)).
Given a regular point, a compatible tangent matrix `v`, and bounded
polynomials `ξ`, it returns either a bounded relation or
`IsHeightRelation ξ a v`. This branch uses the second outcome.
`IsHeightRelation`
([lines 188–192](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L188-L192))
says that for every coefficient vector `c` there is a formal curve `γ`
with constant term `a`, linear term `∑ b, c b * v b l` in coordinate
`l`, and `ξ i` vanishing on `γ` whenever it vanishes at `a`. The call
feeds in `c` scaled by `u`, which is how the combined row `v₁` inherits
the relation. The recovery `w573381.1` is the first component of
`IsCompatible4`
([lines 324–326](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L324-L326)):
`v i (𝓛.e j)` is `1` when `i = j` and `0` otherwise. Evaluating the
combined row at a selected coordinate therefore returns the matching
entry of `u`, which is the nonvanishing argument above.

**The formal-curve components.** The pair `(hf i).1`, `(hf i).2` is one
conjunct of the conclusion of `BoundedTangentCoordinateExtension2`
([lines 359–370](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L359-L370)).
That statement extends the `𝓛.s` selected coordinates `a ∘ 𝓛.e` by `r` new coordinates and
returns an index map `f` for the polynomials with nonzero value at `a`.
For each such `i`, `(hf i).1` is the evaluation identity
`x (f i) = aeval a (ξ i)`. The second component `(hf i).2` is the row
identity `V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l` for every
row `j`. The two rewrites at the call site replace the extended
coordinates and rows by these evaluated forms. The same conclusion
carries the tangent frame conditions
([lines 47–57](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L47-L57)):
no coordinate vanishes, the defining equations vanish at `x`, the
Jacobian determinant is nonzero, and the rows of `V` are tangent vectors
that read off the selected coordinates.

**The height data.** The term `w169087` is the last component of
`InvariantTangentHeightBound`
([lines 198–208](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L198-L208)).
It first supplies `N ≤ factorialBound d` bounded polynomials `ξ`. Then,
for any degree-`d` extension `F/k`, take `x₀ : F` with `x₀ ≠ 0, 1` and set
`a = lmulCharpolyCoeffs k d x₀`. For an `s × d` matrix `v` over `k` with linearly independent rows satisfying `IsHeightRelation ξ a v`, the theorem gives
`HasHeightGap` for the nonzero values `aeval a (ξ i)`, the derivative
row `∑ l, aeval a (pderiv l (ξ i)) * v b l`, and the gap
`s * symmetricTowerExcess x₀ - factorialBound d`. Here `s` is the number
of rows, so `s = 1` at this call site, and `symmetricTowerExcess x₀`
is `ht x₀` minus the logarithmic radical and the log root discriminant
([line 172](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L172)).
`HasHeightGap`
([lines 31–38](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L31-L38))
expresses the gap using local weights over `k`. There is a finite set `S` of finite places with
weights `o` vanishing off `S`, infinite-place weights `o'`, the bound
`finrank ℚ k * G ≤ ∑ w ∈ S, o w + ∑ w, w.mult * o' w`, and a
determinant estimate for each invertible `C`. At a finite place `w`, the bound `o w ≤ -Real.log (w C.det)` holds when each row of `C * V` admits `HasPadicCorrection`.
At an infinite place the same bound holds for `o' w` when `w ((C * V) a l / x l) ≤ 1` for every `a,l`. Here `x` and `V` are the nonzero values and derivative matrix above. This gives the hypothesis `hG` that the
single-row bound consumes.

**The single-row bound.** The estimate `w152924` is proved in the
same module as the call site, as `tangent_height_le_of_single_row`
([lines 113–157](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L113-L157)).
It takes coordinates `x`, one row `V`, height data for a gap `G`, a
correction at every finite place, and
`w (V 0 l / x l) ≤ Real.exp X` at every infinite place, with
`0 ≤ X`. It returns `G ≤ X + 1`. The proof unpacks the height data
into local weights `o` and `o'`. At a finite place in the support,
the correction hypothesis is the case of the determinant bound with
the identity matrix, so `o w ≤ 0`. At an infinite place, the same
bound is applied to the one-by-one matrix with entry `(N : F)⁻¹`,
where `N = ⌈Real.exp X⌉₊`. The row ratios scale by `N⁻¹`, so each
one is at most `1`, and the bound gives `o' w ≤ Real.log N`. The
weights then sum to `finrank ℚ F * G ≤ finrank ℚ F * Real.log N`,
using that the infinite-place multiplicities sum to the degree.
Cancelling the degree gives `G ≤ Real.log N`. The last step is
`Real.log N ≤ X + 1`, from `N < Real.exp X + 1` and `2 ≤ Real.exp 1`.
<!-- passage-translation:end -->

## Project 02 · two routes from small radical to contradiction

Both arguments use the family of estimates `w482458` (`UniformProjectiveBound`) assembled in [`P.M21881 9–10`](../Edition/P/Arithmetic/F/FlatSlopeTwoSourceBounds.lean#L14-L16) and target the parametric predicates `sourceAllFieldsAt`, `sourceSlopeTwoWith`, and `sourceSlopeOneWith` (`P.M51186` [`6–7`](../Edition/P/Arithmetic/P/ParametricAbcHeightBounds.lean#L11-L13), [`9`](../Edition/P/Arithmetic/P/ParametricAbcHeightBounds.lean#L15), [`11`](../Edition/P/Arithmetic/P/ParametricAbcHeightBounds.lean#L17)). They use different integral coordinates and draw different conclusions from reduction at a prime. Below, the natural-number index parameter $r$ is unrelated to the relative degree $[F:k]$ in `project-13`, and we write $\mu_v=\log N\mathfrak p_v$ for `mass2 v` ([`P.M85510 24`](../Edition/P/Arithmetic/W/WittPeriodVanishingSetup.lean#L34)). For a number field $F$, note also `taylorJetHeightBound n F` $=40n^3(L_F^2+D_F)$ and `differentTimesRadical F` $=\mathfrak D_{F/\mathbb Q}\cdot\sqrt{\mathfrak D_{F/\mathbb Q}}$ (`P.M28987` [`13–14`](../Edition/P/NumberFields/C/ConstantTaylorJetsAndDifferent.lean#L18-L19), [`16–17`](../Edition/P/NumberFields/C/ConstantTaylorJetsAndDifferent.lean#L21-L22)).

### Slope near two

Follow [`P.M21881 15`](../Edition/P/Arithmetic/F/FlatSlopeTwoSourceBounds.lean#L21-L22) through [`P.M97438 17–21`](../Edition/P/Arithmetic/P/ProjectiveBoundsToSlopeTwoAbc.lean#L22-L26) (which verifies $2\le\texttt{projectiveExponent 2}$ by `decide`) and [`P.M75159 47–55`](../Edition/P/Arithmetic/E/ExplicitAbcAssembly.lean#L53-L61). In the record `w652370` ([`P.M41233 22–38`](../Edition/P/Arithmetic/E/ExplicitAbcAuxiliaryIngredients.lean#L27-L43), renamed `slope_one_ingredients` in the reading edition despite belonging to the slope-two namespace `ExplicitAbc`), the field `slope` at [line 38](../Edition/P/Arithmetic/E/ExplicitAbcAuxiliaryIngredients.lean#L43) is filled by `w560253` (`slope_two_of_arithmetic_inputs`) in [`P.M33494 122–177`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L127-L182).

#### Integral coordinates and local place bounds (`P.M34108`)

[`P.M34108 12`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L17) defines `differentOrder` (`w563511`) as the multiplicity of $v$ in $\mathfrak D_{F/\mathbb Q}$. For $a,b\in\mathcal O_F$, `BoundedIntegralRepresentation x θ a b` (`v696127`, [`13–17`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L18-L22)) requires:

* $x(a+b)=a$ in $F$ and $ab(a+b)\ne0$ in $\mathcal O_F$ (so $x=a/(a+b)$);
* $a,b\in\texttt{differentTimesRadical F}$;
* $\operatorname{logHouse}a,\ \operatorname{logHouse}b,\ \operatorname{logHouse}(a+b)\le\theta$ and $\texttt{taylorJetHeightBound 2 F}\le\theta$;
* $e^{\theta-3}\le\max(v(a),v(b))$ for every infinite place $v$ of $F$.

`BasePairExistence` (`v304901`, [`32–33`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L38-L39)) produces such $a,b$ for every $x\ne0,1$ with $\theta=h+\texttt{taylorJetHeightBound 2 F}$. On the index types `RelationIndex3 r` $=(\operatorname{Fin}3\times\mathrm{Bool}\times\operatorname{Fin}(r^2)\times\operatorname{Fin}(r^3+1))\oplus\operatorname{Fin}3$ and `Constraint r` $=\operatorname{Fin}2\oplus(\texttt{RelationIndex3 r}\times\operatorname{Fin}5)$ ([`P.M80082 27–28`](../Edition/P/Arithmetic/E/ExplicitAbcWittFormDefinitions.lean#L33-L34)), `localAssignment` (`w420708`, [`P.M34108 18`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L23)) pairs $(a,b)$ with $t:\operatorname{Fin}5\to\mathcal O_F$, and `AdmissibleTriple` (`w813601`, [`19–22`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L24-L28)) records $t_3=1$, constant 2-jets and `logHouse` bounds on $t_i$, vanishing of `f.constraintPolynomial`, and nonvanishing plus `logHouse` bounds on the six auxiliary forms `f.tripleForm s`.

`LocalPlaceBounds` (`w043450`, [`P.M34108 52–63`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L61-L72)) assumes `BoundedIntegralRepresentation x θ a b`. Write $v_{\mathrm{ord}}$ for `primeMultiplicity2 v`. Let $S$ be the exact finite set of places with $ab(a+b)\in\mathfrak p_v$, pick $j(v)\in\operatorname{Fin}3$ maximizing $v_{\mathrm{ord}}$ on $![a,b,a+b]$ with excess $m_v\in\mathbb N$ defined by $v_{\mathrm{ord}}(![a,b,a+b]_{j(v)})=v_{\mathrm{ord}}(![b,a,a]_{j(v)})+m_v$, and pick $j'(v)\in\operatorname{Fin}3$ minimizing $v(![a,b,a+b]_i)$ at each infinite place $v$. Setting $P_\infty=\sum_{v\mid\infty}v.\mathrm{mult}\,(\theta-\log v(![a,b,a+b]_{j'(v)}))$ (named `P` in the source), it states five inequalities ([`59–63`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L68-L72)):

$$
\begin{aligned}
d_F(\theta-h-4)&\le\sum_{v\in S}v_{\mathrm{ord}}\!\left(![b,a,a]_{j(v)}\right)\mu_v, &
d_F(3h-8)&\le\sum_{v\in S}m_v\mu_v+P_\infty,\\
\sum_{v\in S}v_{\mathrm{ord}}(ab(a+b))\mu_v+P_\infty&\le 3d_F\theta, &
\sum_{v\in S}\min(m_v,1)\mu_v&\le d_F R,
\end{aligned}
$$

and $\sum_{v\in S}\texttt{differentOrder}(v)\mu_v\le d_F D_F$. Thus excess multiplicity enters $R$ via $\min(m_v,1)$ while different-ideal multiplicities are charged to $D_F$. An independent pointwise choice uses `AdmissibleScale` (`w077896`) and `transferCost` (`w630835`, [`28–30`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L34-L36)) in `AuxiliaryPlaceSumBound` (`w915604`, [`34–35`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L40-L42)), which for all $r,m,\delta\in\mathbb N$ with $2\le r$ and every $j\in\operatorname{Fin}3$ picks $f\in\texttt{RelationIndex3 r}$ and $y\in\mathbb N$ satisfying `f.eventual_base_mem = j`, `AdmissibleScale f m δ y`, and $r\cdot\texttt{transferCost}\,f\,m\,\delta\,y\le r\min(m,1)+(r+2)\delta+m$. The [reduction](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L96-L98) (`P.M34108 81–82`) uses this choice together with `LocalPlaceBounds`.

Put `power2 r` $=10^5 r$ (`v440608`, [`P.M34108 65`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L74)) and `representationSize r` $=(\texttt{power2 r}\cdot\texttt{degreeBound14 r}+1)^6$ (`w696125`, [`66`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L75)), where `degreeBound14 r` $=8(r+1)^3$ ([`P.M80082 55`](../Edition/P/Arithmetic/E/ExplicitAbcWittFormDefinitions.lean#L61)). The Witt-form definitions ([`P.M80082 14–18`](../Edition/P/Arithmetic/E/ExplicitAbcWittFormDefinitions.lean#L20-L24)) give

$$
\texttt{wittForm}\,B\,A\,x\,y = B(x_0,y_0)\cdot(x_0^p y_1-y_0^p x_1)+x_0^p y_0^p A(x_0,y_0),
$$

where $x_0,x_1,y_0,y_1$ are the zeroth and first Witt coordinates (for Witt vectors $x,y$, distinct from the field element $x$), and `IsBalancedHomogeneousPair B A` asserts there exists $\delta\in\mathbb N$ with $B,A$ homogeneous of degree $\delta$, $p\le 2\delta+1$, and $2\delta\le p+1$. The cover interface `w041309` ([`P.M34108 67–73`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L76-L85), misleadingly renamed `SlopeOnePeriodCover` in the reading edition) assumes five hypotheses: $10\le r$, `BoundedIntegralRepresentation x θ a b`, $\theta\le 500h$, $40r^2\le h$, and $R+(1+2/r)D_F\le(1/2-4/r)h$. It returns `c : WeightedPolynomialPlaceData` with level $n=2$, size bound `representationSize r`, $\iota=\texttt{Constraint r}$, $\kappa=\Phi=\texttt{RelationIndex3 r}$, and $\Psi=\operatorname{Fin}6\to\operatorname{Fin}(\texttt{power2 r}\cdot\texttt{degreeBound14 r}+1)$, satisfying `c.θ = θ`, `c.z (.inl i) = ![a, b] i`, and `c.w (.inl i) = 1`. Moreover, for every prime $p>\texttt{representationSize r}$, balanced homogeneous pairs $(B_v,A_v)_{v\in\operatorname{Fin}3}$ with $B_v,A_v\in\overline{\mathbb F}_p[X_0,X_1]$, and $P\in\texttt{CombinationSystem }p\ 2\ (\texttt{Constraint r})$, whenever every $f\in\texttt{RelationIndex3 r}$ (writing $j$ for `f.eventual_base_mem`) satisfies $\texttt{wittForm}\,B_j\,A_j\,(\texttt{symbol }p\ 2\ f.\texttt{selectedLinearForm})\,(\texttt{symbol }p\ 2\ f.\texttt{snd})=P$, we get `c.admitsExpansions p (P ^ power2 r)`.

Setting `clippedFloor t` $=30(t+1)$ (`w484530`, [`P.M34108 74`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L86)) and writing $u=\texttt{clippedFloor t}$ and $k=\texttt{representationSize u}$, [line 75](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L87-L88) defines `slopeTwoConstant C t` $=C(k)(k)+40u^2$ (`w185777`, for $C:\mathbb N\to\mathbb N\to\mathbb N$). `SlopeTwoFromArithmeticInputs` (`w072243`, [`83–84`](../Edition/P/Arithmetic/E/ExplicitAbcArithmeticStatements.lean#L100-L102)) takes `EvaluationCompatibility`, `BasePairExistence`, `w041309`, `NonvanishingInvariantWittForms`, $E\ge2$, and $\forall a_0\ge3,\ \texttt{vanishingModPrimeStatement }E\ 2\ a_0\ (C\,a_0)$ (Lean parameter `a`), and concludes `sourceSlopeTwoWith (slopeTwoConstant C) E`. Along the assembly chain `P.M21881 15` through `P.M41233 22–38` above, `E`, `C`, and every proposition parameter are discharged by proved Lean definitions and theorems rather than left as free hypotheses.

#### Violation algebra and contradiction (`P.M33494`)

Six short helpers prepare the inputs in `ExplicitAbcSlopeTwoAssembly`:

* `card_classes_le_card_constraints` (`w740957`, [`14–16`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L19-L21)): $\#\texttt{RelationIndex3 r}\le\#\texttt{Constraint r}$.
* `combined_span_mono` (`w405602`, [`18–23`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L23-L28)): for $r\ge1$, $8(r+1)^3\le 10^5 r\cdot 8(r+1)^3+1$.
* `card_constraint_le` (`w831523`, [`25–34`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L30-L39)): for $r\ge1$, $\#\texttt{Constraint r}=30r^5+30r^2+17\le(8(r+1)^3)^2\le\texttt{representationSize r}$.
* `three_le_representation_size` (`w489969`, [`36–42`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L41-L47)): for $r\ge1$, $3\le\texttt{representationSize r}$.
* `log_norm_triple_product_le` (`w325835`, [`44–50`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L49-L55)): assuming `BoundedIntegralRepresentation x θ a b`, $\texttt{logNorm2}(ab(a+b))\le 3\theta$ via [`P.M89165 52`](../Edition/P/NumberFields/L/LogHouseProductAndNormBoundsPart2.lean#L57).
* `base_height_parameter_nonneg` (`v734543`, [`52–54`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L57-L59)): assuming `BoundedIntegralRepresentation x θ a b`, $0\le\log 1\le\operatorname{logHouse}a\le\theta$.

Next, `terminal_bounds_of_height_violation` (`w066411`, [`P.M33494 60–88`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L65-L93), statement at [`60–63`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L65-L68)) takes $t\in\mathbb N$ and reals $h,N,L,\ell,X,c$ (Lean `l` for $\ell$) with $0\le N$, $0\le L$, $1\le\ell$, $\ell^2\le X$, $0\le c$, and strict violation $(2+\varepsilon_t)N+(2+\varepsilon_t)L+(c+40u^2)X<h$ for $u=30(t+1)$ (cast by `cast_clipped_floor`, [`57–58`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L62-L63)). Setting $s=\varepsilon_t\in(0,1]$ gives $2/u=s/15$, $4/u=2s/15$, $36000\le 40u^2$, and $1\le\ell^2\le X$ (so $36000\ell^2\le 40u^2 X<h$ and $(2+s)L<h$), yielding **four** non-strict inequalities:

$$
h+320(\ell^2+L)\le 500h,\qquad
40u^2\le h,\qquad
N+\left(1+\frac{2}{u}\right)L\le\left(\frac{1}{2}-\frac{4}{u}\right)h,\qquad
cX\le h.
$$

The first three feed `w041309`; the fourth feeds `vanishingModPrimeStatement`. The third follows in `nlinarith` from nonnegativity of $(1/2-2s/15)(h-(2+s)(N+L))$, $s(7-4s)N$, and $s(5-4s)L$. Two algebraic lemmas complete the toolkit: writing $s_0=\texttt{symbol }p\ 2\,(X(\mathrm{inl}\ 0))$ and $s_1=\texttt{symbol }p\ 2\,(X(\mathrm{inl}\ 1))$, `symbol_first_and_second` (`w322082`, [`90–97`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L95-L102)) identifies `symbol p 2 f.selectedLinearForm` and `symbol p 2 f.snd` with the `f.eventual_base_mem` entries of $![s_0,s_1,s_0+s_1]$ and $![s_1,s_0,s_0]$ by `fin_cases`. Then `eval_witt_form_of_symbols` (`w682133`, [`99–117`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L104-L122)) invokes `EvaluationCompatibility` at $n=2$, $k=0$, $\kappa=\mathrm{Empty}$ (matching `coeff 0` and `coeff 1` of `symbol p 2 (X l)` with those of `z l`) and `MvPolynomial.comp_aeval`, so that evaluating `wittForm B A` via the $\overline{\mathbb F}_p$-algebra homomorphism `ev` commutes with substituting Witt coordinates $z$.

The main proof `w560253` ([`P.M33494 122–177`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L127-L182)) proceeds by contradiction on $x\ne0,1$:

1. **Setup ([`124–138`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L129-L143)).** Set $u=\texttt{clippedFloor t}=30(t+1)\ge10$ and $k=\texttt{representationSize u}\ge3$. `BasePairExistence` gives $a,b$ with $\theta=h+\texttt{taylorJetHeightBound 2 F}$. Proved bounds yield $R\ge0$, $D_F\ge0$, $L_F\ge1$ (from `Module.finrank_pos`), and $L_F^2\le L_F^E$ (from $2\le E$).
2. **Cover call ([`139–144`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L144-L149)).** The proof supplies $0\le(C(k)(k):\mathbb R)$ by `Nat.cast_nonneg` at line 140. Then `w066411` with $(N,L,\ell,X,c)=(R,D_F,L_F,L_F^E,C(k)(k))$ supplies the four bounds; rewriting $\texttt{taylorJetHeightBound 2 F}=320(L_F^2+D_F)\ge0$ gives $\theta\le 500h$, and `w041309` returns the cover data `c` with `c.θ = θ`.
3. **Prime selection ([`145–156`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L150-L161)).** Apply `w516178` (`vanishingModPrimeStatement`, [`P.M85510 63–68`](../Edition/P/Arithmetic/W/WittPeriodVanishingSetup.lean#L74-L80)) at cardinality parameter $a_0=k$ with $M=ab(a+b)\ne0$. Its cardinality bounds hold by `w831523`, `w740957`, and $\#\Psi=k$; $a_0\le k$ is `le_rfl`; $\texttt{logNorm2}(M)\le 3\theta\le k\theta$ uses $3\le k$ and `v734543` ($0\le\theta$); and $C(k)(k)L_F^E\le h\le\theta$ uses the fourth bound of `w066411` and $\texttt{taylorJetHeightBound 2 F}\ge0$. This returns a prime $p$ with $k<p$ (hence $p\ne2$ since $k\ge3$), a ring homomorphism $\sigma:\mathcal O_F\to W_p(\overline{\mathbb F}_p)$ ([`project-02 P.M47063 11`](../Edition/P/NumberFields/W/WittVanishingReductionChain.lean#L17), [`P.M13756 20`](../Edition/P/PrimeCoordinates/W/WeightedFamilyTransportAndLineNorms.lean#L26)), a unit $u_0\in W_p(\overline{\mathbb F}_p)$ with $\sigma(ab(a+b))$ a unit, and vanishing `hEval` of `ev` (into $\overline{\mathbb F}_p$) at the scaled tuple $l\mapsto u_0^{c.w(l)}\sigma(c.z(l))$ on every $P$ satisfying `c.admitsExpansions p P`.
4. **Nonvanishing contradiction ([`157–177`](../Edition/P/Arithmetic/E/ExplicitAbcSlopeTwoAssembly.lean#L162-L182)).** At $p\ne2$, `NonvanishingInvariantWittForms` (`w838412`, [`P.M80082 64–67`](../Edition/P/Arithmetic/E/ExplicitAbcWittFormDefinitions.lean#L70-L73)) supplies balanced pairs $(B_{i,v},A_{i,v})$ ($i\in\operatorname{Fin}2$, $v\in\operatorname{Fin}3$). Since `c.w (.inl j) = 1` and `c.z (.inl j) = ![a, b] j`, the first two scaled coordinates are $u_0\sigma(a)$ and $u_0\sigma(b)$, whose product times sum equals $u_0^3\sigma(ab(a+b))$, still a unit. Choose $i\in\operatorname{Fin}2$ with $\texttt{wittForm}\,(B_{i,0})\,(A_{i,0})\,(u_0\sigma(a))\,(u_0\sigma(b))\ne0$. Combining `w322082` with frame invariance verifies that $P=\texttt{wittForm}\,(B_{i,0})\,(A_{i,0})\,s_0\,s_1$ matches every $f\in\texttt{RelationIndex3 u}$. Then `hEval` and `hadm` give $\texttt{ev}\,(P^{10^5 u})=0$ in the field $\overline{\mathbb F}_p$; applying `map_pow`, `w682133`, and `pow_eq_zero_iff` (since $10^5 u\ne0$ as $u\ge10$) contradicts nonvanishing.

#### Explicit growth bound (`P.M59490`)

[`P.M59490 9`](../Edition/P/Arithmetic/E/ExplicitSlopeTwoGrowthBound.lean#L14) defines `slopeTwoGrowth` (`w192304`) as `slopeTwoConstant` applied to $a_0\mapsto\texttt{constantFromBound}\,(\texttt{projectiveBound 2}\,(5a_0^2))$, where `degreeScale2 k` $=1000k^4$ and `constantFromBound B k` $=(100\cdot\texttt{degreeScale2 k}\cdot(B(\texttt{degreeScale2 k})+1))^2$ ([`P.M85510 60–61`](../Edition/P/Arithmetic/W/WittPeriodVanishingSetup.lean#L71-L72)).

In `slope_two_growth_le_explicit` (`w240689`, [`P.M59490 11–43`](../Edition/P/Arithmetic/E/ExplicitSlopeTwoGrowthBound.lean#L16-L48)), put $y=\lfloor\log_2(t+1)\rfloor$ (`Nat.log 2 (t + 1)`), so $2^y\le t+1\le 2^{y+1}$ (using $t+1\ne0$) and $u+1=30(t+1)+1\le 2^{y+6}$ ([`12–17`](../Edition/P/Arithmetic/E/ExplicitSlopeTwoGrowthBound.lean#L17-L22)). Then ([`18–24`](../Edition/P/Arithmetic/E/ExplicitSlopeTwoGrowthBound.lean#L23-L29))

$$
k=\texttt{representationSize u}\le\bigl(2^{20}(u+1)^4\bigr)^6\le\bigl(2^{20}\cdot 2^{4(y+6)}\bigr)^6=2^{24y+264}.
$$

Writing $\xi=24y+264$ (named `x` in Lean, and $k$ named `a`), the proof works with `ImportedBelow 0 z c v`, meaning $v\le 2^{2^{z+c}}$ ([`P.M26213 26`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L31), since `expTower 0 n = n` at [`P.M26075 8–10`](../Edition/P/AdditionalResults/E/ExplicitAbcTowerBounds.lean#L13-L15)). It verifies `ImportedBelow 0 (2ξ + 100) 16 (degreeScale2 k)`, $5k^2\le 2^{2\xi+6}$, $20\le\xi$, and $0<2\le 2^\xi$, invokes `projective_growth_imported_below` (`w809170`, [`P.M26741 16–51`](../Edition/P/Arithmetic/P/ProjectiveGrowthBoundTransfer.lean#L21-L57)) to obtain `ImportedBelow 0 (36ξ + 430) 0 (projectiveBound 2 (5k^2) (degreeScale2 k))`, lifts $u\le u+1\le 2^{y+6}$ into `ImportedBelow 0 (36ξ + 430) 0 u`, and absorbs `constantFromBound` and $40u^2$ into `ImportedBelow 0 (36ξ + 430) 20 (slopeTwoGrowth t)` ([`27–39`](../Edition/P/Arithmetic/E/ExplicitSlopeTwoGrowthBound.lean#L32-L44)). Since $36(24y+264)+450=864y+9954\le(12+y)\cdot 864$ and $2^{12}=4096$, [lines 40–43](../Edition/P/Arithmetic/E/ExplicitSlopeTwoGrowthBound.lean#L45-L48) conclude `slopeTwoGrowth t` $\le 2^{(4096\cdot 2^y)^{864}}\le 2^{(4096(t+1))^{864}}$.

Finally, `source_slope_two_explicit_of_growth` (`w085681`, [`45–48`](../Edition/P/Arithmetic/E/ExplicitSlopeTwoGrowthBound.lean#L50-L54)) leaves the $R$ and $D_F$ terms unchanged (`add_le_add le_rfl`) and uses $1\le L_F$ (`Real.log_natCast_nonneg`), `w240689 t`, and $\texttt{projectiveExponent 2}\le 2^{60}$ by `decide` (`projectiveExponent` is at [`P.M55066 7`](../Edition/P/NumberFields/P/ProjectiveLevelExponentRecovery.lean#L12)) to yield `sourceSlopeTwoExplicit` ([`P.M90145 5`](../Edition/P/Arithmetic/E/ExplicitAbcGrowthStatements.lean#L10)).

### Slope near one

[`P.M25374 6–7`](../Edition/P/Arithmetic/F/FlatSlopeOneFixedDegree.lean#L11-L12) calls [`P.M41463 39–43`](../Edition/P/Arithmetic/F/FlatSlopeOneSourceAssembly.lean#L44-L48), which combines the construction at [`P.M41414 22–38`](../Edition/P/Arithmetic/S/SlopeOneAbcInputAssembly.lean#L27-L43) with explicit estimates; in the record `One.slope_one_ingredients` (`w652370`, [`P.M41463 24–37`](../Edition/P/Arithmetic/F/FlatSlopeOneSourceAssembly.lean#L29-L42), sharing original ID `w652370` with `ExplicitAbc.slope_one_ingredients` above), the field `slope` at [line 37](../Edition/P/Arithmetic/F/FlatSlopeOneSourceAssembly.lean#L42) is filled by `w403513` (`slope_one_reduction`) in [`P.M76768 91–125`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L96-L130).

#### Coordinates, forms, and parameters (`P.M21367`)

[`P.M21367 13–14`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L18-L19) set `RelationIndex3 r` $=\operatorname{Fin}3\times\mathrm{Option}(\operatorname{Fin}(r^2))$ (`v943885`) and `Constraint r` $=\operatorname{Fin}2\oplus(\texttt{RelationIndex3 r}\times\operatorname{Fin}3)$ (`w667447`). [Line 15](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L20) defines `v485831` $=![0,1,-1]$ (oddly renamed `exists_root_of_pow_eq` in the reading edition), and `joinedRays j a b` $=b-\texttt{v485831}_j\cdot a$ (`v532100`, [`16`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L21)) yields the three forms $b,b-a,b+a$. For $f\in\texttt{RelationIndex3 r}$, `f.e` is $r$ on `none` and $q+1$ on `some q`; `lossWeight` is $![1,2,r+1]$ on `none`, $![4,8f.e+9,12f.e+8]$ on `some _`, and $1$ on base $\operatorname{Fin}2$; and `constraintPolynomial` is $X(\mathrm{inr}(f,2))\cdot\texttt{joinedRays}\,f.1\,(X(\mathrm{inl}\ 0))\,(X(\mathrm{inl}\ 1))-X(\mathrm{inr}(f,0))^{f.e}\cdot X(\mathrm{inr}(f,1))$ ([`19–22`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L24-L27), [`25`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L30)).

For $a,b,\Delta\in\mathcal O_F$, `BoundedIntegralRepresentation x Δ θ a b` (`v696127`, [`P.M21367 26–30`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L31-L35)) requires:

* $2xb=b-a$ in $F$ and all three `joinedRays j a b ≠ 0` (so, since $b=\texttt{joinedRays 0 }a\ b\ne0$ and $\operatorname{char}F=0$, $x\ne0,1$ corresponds to $b-a,b+a\ne0$);
* a nonzero $\Delta\in\mathcal O_F$ dividing both $a$ and $b$, with $32(\operatorname{logHouse}\Delta+\log(3\cdot\texttt{idealApproximationConstant F}))\le\theta$;
* $\operatorname{logHouse}a\le\theta$ and $\operatorname{logHouse}(\texttt{joinedRays j a b})\le\theta$ for all $j\in\operatorname{Fin}3$;
* $e^{\theta-5}\le\max(v(a),v(b))$ for every infinite place $v$ of $F$.

`AdmissibleTriple` (`w813601`, [`31–32`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L36-L37)) requires nonzero $t_i\in\mathcal O_F$ ($i\in\operatorname{Fin}3$) with $\Delta\mid t_i$, $\operatorname{logHouse}t_i\le f.\texttt{lossWeight}_i\cdot\theta$, and $t_2\cdot\texttt{joinedRays}\,f.1\,a\,b=t_0^{f.e}t_1$. Given `BoundedIntegralRepresentation x Δ θ a b`, `LocalPlaceBounds` (`w043450`, [`50–55`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L55-L60)) supplies a finite set $S$ and selectors $j,j'$ such that $G=\sum_{v\in S}v_{\mathrm{ord}}(\texttt{joinedRays}\,(j(v))\,a\,b)\mu_v+\sum_{v\mid\infty}v.\mathrm{mult}\,(\theta-\log v(\texttt{joinedRays}\,(j'(v))\,a\,b))$ satisfies $d_F(3h-20)\le G\le 3d_F\theta$, $\sum_{v\in S}\mu_v\le d_F R$, and $\sum_{v\in S}v_{\mathrm{ord}}(\Delta)\mu_v\le d_F\operatorname{logHouse}\Delta$.

[`P.M21367 57–63`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L62-L68) define the parameter sequences for $t\in\mathbb N$:

* $r_t=\texttt{clippedFloor t}=\texttt{exponentR2 3 t}=18(t+1)$ (`w484530`, distinct from slope two's $30(t+1)$; [`P.M70210 11`](../Edition/P/Arithmetic/S/SquarefreeFormHeightAssemblyInputs.lean#L17));
* $l_t=\texttt{certificateLevel t}=\texttt{auxiliaryLength}\,(\texttt{rootAuxiliaryOffset 3})\,3\,t$ (`v563674`; [`P.M70210 12`](../Edition/P/Arithmetic/S/SquarefreeFormHeightAssemblyInputs.lean#L18), [`P.M84298 33`](../Edition/P/Arithmetic/W/WittAuxiliaryGrowthParameters.lean#L39), with `rootAuxiliaryOffset 3 = 61`);
* $\texttt{order t}=d_t+1$, where $d_t=\texttt{certificateDepth 3}\,l_t$ ([`P.M84298 35`](../Edition/P/Arithmetic/W/WittAuxiliaryGrowthParameters.lean#L41));
* $\texttt{count2 t}=\max(10r_t^2,\texttt{order t})$ (`v655071`);
* $k_t=\texttt{certificateWeightBound t}=20r_t^2\cdot\texttt{depthScaledWeightBound}\,(\texttt{rootAuxiliaryOffset 3})\,l_t\,d_t+\texttt{certificateSizeBound 3}\,l_t$ (`v838020`);
* $\texttt{v455516 t}=r_t(r_t^2+\texttt{order t})$ (oddly renamed `ratio_const_of_sq_eq`).

`SlopeOnePeriodCover` (`w041309`, [`P.M21367 64–70`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L69-L75)) assumes $x\ne0,1$, $\texttt{v455516}(t)\cdot\texttt{taylorJetHeightBound}\,(\texttt{order t})\,F\le h$, and $R\le(1-\varepsilon_t)h$. It returns `c : WeightedPolynomialPlaceData` of level `order t` and size bound $k_t$, with $\iota=\texttt{Constraint r}_t$, $\kappa=\Phi=\texttt{RelationIndex3 r}_t$, and $\Psi=\mathrm{Unit}$, satisfying $h\le c.\theta$ and `c.AdmissiblePair .inl` ([`P.M72587 9–12`](../Edition/P/Arithmetic/B/BinaryPeriodReductionStatements.lean#L15-L19): `c.w (.inl i) = 1`, $8\cdot\texttt{taylorJetHeightBound}\,(\texttt{order t})\,F\le c.\theta$, $e^{c.\theta-5}\le\max(v(c.z(\mathrm{inl}\ 0)),v(c.z(\mathrm{inl}\ 1)))$ for every infinite place $v$, and $4\log N\langle c.z(\mathrm{inl}\ 0),c.z(\mathrm{inl}\ 1)\rangle\le d_F\,c.\theta$). Moreover, for every prime $p>k_t$, it gives a nonzero homogeneous binary form $h_p\in\overline{\mathbb F}_p[X_0,X_1]$ (named `h` in Lean) of degree $\delta\le k_t$ whose `wittFrobeniusSubstitution` after `rename .inl` lies in $\operatorname{span}_{\overline{\mathbb F}_p}\{P\mid c.\texttt{admitsExpansions }p\ P\}\cdot\texttt{weightAtMost 1 }k_t$.

Write $m=\texttt{order}(t+1)$ and $D=\texttt{discriminantCoefficient t}=40m^3\,\texttt{v455516}(t+1)$ (`w070576`, [`P.M21367 71`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L76)). `SlopeOneReduction` (`w476934`, [`78–80`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L83-L85)) takes `SlopeOnePeriodCover`, a family of exponents $E:\mathbb N\to\mathbb N$ with $\forall t,\ 2\le E(t)$, and $C:\mathbb N\to\mathbb N\to\mathbb N$ with $\forall t,\ \texttt{BinaryPeriodBound}\,(E(t))\,(\texttt{order}(t+1))\,(\texttt{count2}(t+1))\,(C(t))$, and concludes `sourceSlopeOneWith discriminantCoefficient` $(t\mapsto C(t)(k_{t+1})+\texttt{discriminantCoefficient }t)\ E$. Likewise, `P.M25374 6–7` through `P.M41463 24–37` and `39–43` discharge `E`, `C`, and every proposition parameter with proved Lean definitions and theorems rather than leaving them as free hypotheses.

#### Cardinality bounds and the $t+1$ shift (`P.M76768`)

`BinaryPeriodBound` $E'\,n\,a_0\,C'$ (`w953520`, [`P.M72587 13–19`](../Edition/P/Arithmetic/B/BinaryPeriodReductionStatements.lean#L20-L27)) requires, for a map `x : Fin 2 → ι` (distinct from the field element $x$), four cardinality and size inequalities—$\#\iota\le a_0$, $\#\kappa\le a_0$, $\#\Phi\cdot(\#\Psi+1)\le a_0$, and $a_0\le k$—together with `c.AdmissiblePair x` and the prime-wise binary-form hypothesis (for all primes $p>k$, giving a nonzero homogeneous binary form `h` over $\overline{\mathbb F}_p$ of degree $\delta\le k$ whose `wittFrobeniusSubstitution` after `rename x` lies in the analogous $\overline{\mathbb F}_p$-span-times-weight product at level $n$ and weight bound $k$), to conclude strict $c.\theta<C'(k)L_F^{E'}$. Eight helper lemmas in `BinaryPeriodBoundsToSlopeOne` establish those bounds:

* `card_relation_index` (`w800450`, [`12–13`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L17-L18)): $\#\texttt{RelationIndex3 r}=3(r^2+1)$.
* `card_constraint` (`w406081`, [`15–17`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L20-L22)): $\#\texttt{Constraint r}=2+9(r^2+1)$.
* `exponent_r_succ_eq` (`w216023`, [`19–21`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L24-L26)): $r_{t+1}=18(t+2)$.
* `order_le_depth_scaled_weight` (`w432125`, [`23–30`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L28-L35)): $\texttt{order t}\le\texttt{depthScaledWeightBound}\,(\texttt{rootAuxiliaryOffset 3})\,l_t\,d_t$, since `rootAuxiliaryOffset 3 > 0` and $\texttt{baseMultiplicity}\,d_t>0$ force `auxiliaryDegreeAllowance s l d = 2 * baseMultiplicity d * (l + s) ≥ 1`, and `depthScaledWeightBound s l d = (d + 1) * auxiliaryDegreeAllowance s l d` (`P.M66040` [`69`](../Edition/P/Arithmetic/S/SquarefreeFormWittConstraints.lean#L75), [`72`](../Edition/P/Arithmetic/S/SquarefreeFormWittConstraints.lean#L78)).
* `count_le_degree` (`w093130`, [`32–41`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L37-L46)): $\texttt{count2 t}\le k_t$, combining `w432125` with $1\le\texttt{order t}$ and $1\le r_t$ (hence $1\le r_t^2$ and $1\le\texttt{depthScaledWeightBound}\dots$).
* Because $36\le r_{t+1}$ implies $11\le r_{t+1}^2$, three lemmas bound the index cardinalities by $10r_{t+1}^2\le\texttt{count2}(t+1)$: `card_constraint_le_count` (`w831523`, [`43–50`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L48-L55): $9r_{t+1}^2+11$), `card_relation_index_le_count` (`w620492`, [`52–59`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L57-L64): $3r_{t+1}^2+3$), and `card_relation_index_mul_le_count` (`w088670`, [`61–69`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L66-L74): $3(r_{t+1}^2+1)(\#\mathrm{Unit}+1)=6r_{t+1}^2+6$).

Two numerical lemmas finish the preparation: `jet_threshold_eq_discriminant_term` (`w281758`, [`71–76`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L76-L81)) rewrites $\texttt{v455516}(t+1)\cdot\texttt{taylorJetHeightBound }m\ F=D(L_F^2+D_F)$, and `radical_le_of_slope_bound` (`w983477`, [`78–86`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L83-L91)) deduces $N\le(1-1/(w+1))h$ from $(1+1/w)N\le h$ for any real $w>0$ (Lean parameter `u`, distinct from slope two's $30(t+1)$) via $(1-1/(w+1))(1+1/w)=1$ and $0\le 1-1/(w+1)$.

In `w403513` ([`P.M76768 91–125`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L96-L130)), write $K=C(t)(k_{t+1})\in\mathbb N$ and $E_t=E(t)\ge2$, and assume the strict violation

$$
(1+\varepsilon_t)R+D D_F+(K+D)L_F^{E_t}<h.
$$

Because $D,K\in\mathbb N$, their nonnegativity $0\le D$ and $0\le K$ is proved by `Nat.cast_nonneg` rather than assumed, alongside $R\ge0$, $D_F\ge0$, $L_F\ge1$ (hence $L_F^2\le L_F^{E_t}$), and $t+1>0$. Dropping nonnegative terms gives $(1+\varepsilon_t)R\le h$, hence $R\le(1-1/(t+2))h$ by `w983477` at $w=t+1$ ([`116–118`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L121-L123)), and $\texttt{v455516}(t+1)\cdot\texttt{taylorJetHeightBound }m\ F=D(L_F^2+D_F)\le D L_F^{E_t}+D D_F\le h$ ([`119–121`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L124-L126)). Calling `SlopeOnePeriodCover` at the shifted index **$t+1$** ([`122`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L127)) produces `c` with $h\le c.\theta$, `c.AdmissiblePair .inl`, and the prime-wise binary forms for all primes $p>k_{t+1}$. Applying `hC t` (`BinaryPeriodBound`, [`P.M72587 13–19`](../Edition/P/Arithmetic/B/BinaryPeriodReductionStatements.lean#L20-L27)) with `x = Sum.inl`, $k=k_{t+1}$, $\Psi=\mathrm{Unit}$, and the four bounds `w831523`, `w620492`, `w088670`, `w093130` yields strict $c.\theta<K L_F^{E_t}$, contradicting $K L_F^{E_t}<h\le c.\theta$ ([`123–125`](../Edition/P/Arithmetic/B/BinaryPeriodBoundsToSlopeOne.lean#L128-L130)).

#### Explicit growth transfer (`P.M83202`)

[`P.M83202 11–12`](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L16-L17) defines `slopeOneAdditiveConstant t` (`w299161`) as the value of $K+D$ produced by [`P.M41414 22–38`](../Edition/P/Arithmetic/S/SlopeOneAbcInputAssembly.lean#L27-L43) from `projectiveBound` $m\ (7\cdot\texttt{count2}(t+1))$. Given `DiscriminantCoefficientBound` ($D\le B_t$, `w874900`, [`P.M21367 81`](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L86)) and $l=1488(t+2)$ (matching `certificateLevel (t + 1)` since `rootAuxiliaryOffset 3 = 61`, [lines 16–17](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L21-L22)), `slope_one_parameter_bounds` (`w015160`, [`P.M83202 14–62`](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L19-L67), statement at [`14–15`](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L19-L20)) proves $\texttt{projectiveExponent}(m)\le 2^{3l+83}$ and `ImportedBelow 0 (36l + 754) 10 (slopeOneAdditiveConstant t)`. `explicit_slope_one_of_growth_bounds` (`w125906`, [`64–75`](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L69-L80)) uses $0\le D_F$, $1\le L_F$, $3l+83\le 2^{13}(t+2)$, and $36l+764\le 2^{16}(t+2)$ to enlarge $D$ and $\texttt{projectiveExponent}(m)$ to $B_t$ and `slopeOneAdditiveConstant t` to $C_t$, obtaining `sourceSlopeOneExplicit` ([`P.M90145 7–8`](../Edition/P/Arithmetic/E/ExplicitAbcGrowthStatements.lean#L12-L13)). `all_degrees_of_explicit_slope_one` (`w301214`, [`77–83`](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L82-L88)) is a separate consequence weakening the discriminant coefficient from $B_t$ to $C_t$ (via $B_t\le C_t$ and $0\le D_F$); the public relative wrapper retains $B_t$.

## Three further proof chains

The three subsections below unpack chains that the guide above either
summarizes or cites only at their call sites. Each one follows its main module,
cites definitions and inputs where they are stated, and marks which inputs are
proved there and which are hypotheses of the statement being proved.

### Project-13: the recursive factor, its induction step, and the double-exponential enlargement (`P.M12149`, `P.M83655`)

The constants of the descent are defined in `P.M83655`
([reading edition](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L241-L255);
original lines 235–249). Write $\iota(d)=8(d+3)+1460(d+11)$ for
`descentLevelIncrement`, $g(d,L)$ for `descentProjectiveBound`, and
$\theta(d,n,L)$ for `recursiveHeightThreshold`. Then

$$
\begin{aligned}
g(d,L)&=\texttt{importedProjectiveLevelBound}\ d\ 3\ (2^{2^{L+8(d+3)}}),\\
D_{0,L}&=\texttt{importedProjectiveLevelBound}\ d\ 3\ (2^{2^L}),\\
D_{s+1,L}&=2^{2^{\theta(d,n,L)}}\,(g(d,L)+1)^{d+1}\,D_{s,L+\iota(d)},\\
E_{0,L}&=0,\qquad E_{s+1,L}=\max\big(2^{\theta(d,n,L)},\,E_{s,L+\iota(d)}\big).
\end{aligned}
$$

So one descent step multiplies the coefficient by a double power of two and by
$(g+1)^{d+1}$, and takes a maximum on the scale exponent. The induction
statement `TangentSystemDescentContradiction`
([lines 275–280 in the original](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L281-L286))
rules out $D_{s,L}(H(c)+Y_{E_{s,L}}(k))\le h$ for a regular system of the prescribed size, with $[F:k]=d$, $x_0\ne 0,1$,
$d+n+2\le L$ and $h/(n+2)\le h-R-D_F$. The proposition `ExtensionReductionStatement`
([original lines 264–273](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L270-L279))
is the one-step input that produces the next system.

`one_le_towerBound` ([`P.M12149` original lines 22–30](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L28-L36))
shows $1\le D_{s,L}$ for all $s,L$, assuming the named hypothesis
`ProjectiveBoundDominatesInput` ($b\le\texttt{importedProjectiveLevelBound}\ d\ 3\ b$,
[`P.M83655` original line 258](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L264)).
At $s=0$ this is $1\le2^{2^L}\le D_{0,L}$ by that hypothesis; at $s+1$ it is the
product of three factors each $\ge1$. The hypothesis is a parameter of the
theorem, not proved in this module.

In `tower_bound_of_hypotheses` the zero case
([original lines 37–47](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L43-L53))
combines three named inputs. The zero-dimensional bound `hDataZ` at
$g=2^{2^L}$ gives
$\sum_i h_k(a_i)+d<D_{0,L}\cdot H(c)$
([`P.M04379` original lines 342–344](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L348-L350)),
where $a$ is the characteristic-polynomial coefficient tuple. The comparison
`hC` gives $h\le\sum_i h_k(a_i)+d$
([original lines 365–369](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L371-L375)),
with a **non-strict** inequality, against the strict one above. Hence
$h<D_{0,L}H(c)$. Since $1\le Y_{0}(k)$ (`hS`) and $0\le H(c)$
([original lines 14–20](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L20-L26)),
$H(c)\le H(c)+Y_0(k)$, so
$D_{0,L}H(c)\le D_{0,L}(H(c)+Y_{E_{0,L}}(k))\le h$ by the assumed $s=0$
inequality introduced for contradiction (`hIndexJ`) — a contradiction, closed
by `linarith`. Note $E_{0,L}=0$ by
definition, so no maximum is involved at this stage.

The successor case
([original lines 48–89](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L54-L95))
is where the factorization is spent. Put
$A=2^{2^{\theta(d,n,L)}}$, $B=(g(d,L)+1)^{d+1}$, $F_s=D_{s,L+\iota(d)}$ and
$X=H(c)+Y_{E_{s+1,L}}(k)$. Rewriting $D_{s+1,L}$ in the hypothesis gives
$A\cdot B\cdot F_s\cdot X\le h$ in $\mathbb R$. Two monotonicity facts for
$Y_\bullet(k)$ (`hS`) give $Y_{2^{\theta}}(k)\le Y_{E_{s+1,L}}(k)$ and
$Y_{E_{s,L+\iota(d)}}(k)\le Y_{E_{s+1,L}}(k)$, both from the definition of
$E_{s+1,L}$ as a maximum (`le_max_left`/`le_max_right`). Since $B\ge1$ and
$F_s\ge1$ (`one_le_towerBound`), `nlinarith` gives $1\le B F_s$, and therefore

$$
A\big(H(c)+Y_{2^{\theta}}(k)\big)\le A X\le A X(BF_s)=ABF_sX\le h.
$$

The full comparison from the first term to $h$ is `step` in the proof. It supplies the
last hypothesis of `ExtensionReductionStatement`. Applying that hypothesis
`hO` yields a system with $s$ free coordinates, size $2^{2^{L+\iota(d)}}$, the
same point $a$, and $H(c')\le B\cdot H(c)$ as a real inequality. The size bound
$(g+2)^{d+3}$ from step 2 above (where $d=r$) comes from `w634614` in `P.M04379:333–338`. The construction of `hO` uses it
in [`height_iteration_component`](../Edition/P/Arithmetic/P/PolynomialSizeAndWittSpanEstimates.lean#L472-L481). `P.M12149` receives the enlarged size $2^{2^{L+\iota(d)}}$ as
the conclusion of `hO` and does not prove it.

It remains to feed the induction hypothesis at $s$, $L+\iota(d)$. The proof
shows $H(c')+Y_{E_{s,L+\iota(d)}}(k)\le B X$: indeed
$H(c')\le B H(c)$ and $Y_{E_{s,L+\iota(d)}}(k)\le Y_{E_{s+1,L}}(k)\le
B\,Y_{E_{s+1,L}}(k)$ since $B\ge1$, so
$BX=BH(c)+BY_{E_{s+1,L}}(k)$ dominates the sum. Multiplying by $F_s\ge0$ and
using $1\le A$ gives
$F_s\big(H(c')+Y_{E_{s,L+\iota(d)}}(k)\big)\le F_s(BX)=BF_sX\le ABF_sX\le h$,
which is the `ih` hypothesis; the level condition
$d+n+2\le L+\iota(d)$ is discharged by `omega` from $d+n+2\le L$.

`height_bound_of_tower`
([original lines 91–106](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L97-L112))
turns the induction into the recursive relative inequality. By contradiction
from a failure at $D=D_{r,r+n+2}$, $E=E_{r,r+n+2}$: the named input
`radical_discriminant_estimate` (the `ExcessOfHeightInequalityFailure`
statement, [`P.M83655` original lines 282–285](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L288-L291))
applied with the nonnegativity $0\le 2D\,Y_E(k)$ gives both
$h/(n+2)\le\texttt{symmetricTowerExcess}$ and the strict $2D\,Y_E(k)<h$.
The trivial system (`TrivialSystemExists`, with $\mathcal L.s=r$,
$\mathcal L.\texttt{Size2}\ 0$, $H(c)=1$ and regularity everywhere) is enlarged
to size $2^{2^{r+n+2}}$ by size monotonicity. The remaining goal
$D(1+Y_E(k))\le h$ follows from $2DY_E(k)<h$, $1\le Y_E(k)$ and $0\le D$ by
`nlinarith` after `push_cast`; note the factor $2D$ is already in the recursive
statement, so no further enlargement happens here.

The enlargement to displayed constants is `towerBound_le_double_exp`
([original lines 113–128](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L119-L134))
under `hr : 0 < r` (supplying `1 ≤ r` for the factorial bound).
It takes `RecursiveHeightFactorBound` as a hypothesis
([`P.M83655` original lines 290–291](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L296-L297))
and the proved theorem `descent_exponent_factorial_bound`
($\theta(d,n,d+n+2+(d+1)\iota(d))+d+3\le U(d,n)$;
[`P.M79487` lines 391ff.](../Edition/P/Arithmetic/R/RectangleCodesAndGrowthBounds.lean#L391-L399);
original lines 385ff.). With
$A_\theta=\theta(r,n,r+n+2+(r+1)\iota(r))$ the first conjunct is the chain

$$
2D_{r,r+n+2}\le 2\cdot2^{2^{A_\theta+r+2}}
=2^{\,2^{A_\theta+r+2}+1}\le 2^{\,2^{A_\theta+r+3}}\le 2^{\,2^{U(r,n)}},
$$

where the first step is `gcongr` with the hypothesis, the equality is `ring`
($2\cdot2^N=2^{N+1}$ with $N=2^{A_\theta+r+2}$). For the third step `Nat.pow_lt_pow_right` gives
$2^{A_\theta+r+2}<2^{A_\theta+r+3}$, i.e. $2^{A_\theta+r+2}+1\le2^{A_\theta+r+3}$ in $\mathbb N$. Then `Nat.pow_le_pow_right` compares the outer powers. The
last is the factorial bound. For the second conjunct the proved theorem
`iterated_bound_holds` (the `RecursiveScaleExponentBound` statement,
[`P.M83655` original lines 293–294](../Edition/P/Arithmetic/R/RelativeHeightInequalityAndDescent.lean#L299-L300);
proved by induction on $s$ in `P.M26124`,
[`lines 472ff.`](../Edition/P/Arithmetic/S/ShiftedWittWeightsAndRowInterpolation.lean#L472-L482))
gives $E_{r,r+n+2}\le2^{\theta(r,n,r+n+2+r\iota(r))}\le2^{A_\theta}$ by
monotonicity of $\theta$ in $L$ (a `gcongr` after unfolding, original lines
108–111), and $A_\theta\le U(r,n)$ by `omega` from the factorial bound.

Finally `tower_height_bound4`
([original lines 133–154](../Edition/P/Arithmetic/I/IteratedTowerHeightAssembly.lean#L139-L160))
wires the hypotheses: the degree-zero case is `Module.finrank_pos`
contradicting $r=0$; `hFProp` and `sizes` are `iterate_growth_bound` and
`iteration_size_upper_bound` applied to `GrowthIterationProperties`
(the former at [`P.M44300` lines 381ff.](../Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean#L381-L388));
the one-step input is `height_iteration_component (hS) (hN) (hD) (hFProp)
(sizes) (size monotonicity)`; and the two displayed bounds come from
`towerBound_le_double_exp` with `RecursiveHeightFactorBound` supplied by
`descent_level_double_exp_bound`
([`P.M79487` line 321](../Edition/P/Arithmetic/R/RectangleCodesAndGrowthBounds.lean#L321-L332);
original lines 315ff., an induction on $s$ using the triple-product estimate
at reading-edition lines 308–319). The last step rewrites
$Y_{2^{U(r,n)}}(k)=D_k+L_k^{2^{U(r,n)}}$ by unfolding
`logDegreeDiscScale`/`logRootDiscriminant`, then `gcongr` enlarges both
$2D_{r,r+n+2}$ and $E_{r,r+n+2}$ simultaneously. The inputs
`hS, hN, hD, hDataZ, hC, hF` themselves are hypotheses of
`TowerHeightBound` and are discharged upstream; nothing in `P.M12149` proves
them.

### Project-02: inside `projective_growth_imported_below` (`P.M26741`)

The slope-two growth section above invokes this lemma at one point. Its proof
([original lines 16–51](../Edition/P/Arithmetic/P/ProjectiveGrowthBoundTransfer.lean#L21-L57))
shows that if $20\le x$, $0<n$, $n\le2^x$, $b\le2^{2x+6}$ and
$\texttt{ImportedBelow}\ 0\ (2x+100)\ 16\ k$, then
$\texttt{ImportedBelow}\ 0\ (36x+430)\ 0\ (\texttt{projectiveBound}\ n\ b\ k)$,
where `ImportedBelow h y c a` means $a\le2^{2^{\texttt{expTower}\ h\ (y+c)}}$
([`P.M26213` line 26](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L31);
original lines 8–10 of [`P.M26075`](../Edition/P/AdditionalResults/E/ExplicitAbcTowerBounds.lean#L13-L15)
define `expTower 0 y = y`, so at $h=0$ it is $a\le2^{2^{y+c}}$). All five
displayed hypotheses are parameters of the lemma;
what is proved is the implication, using `ImportedBelow` arithmetic
(`.add/.mul/.pow/.mono`, proved in `P.M26213`) and three named inputs
(`imported_below_pow_of_le_two_pow`, `below_absorb_offset`,
`comparison_constant_below`) discussed below.

Unfolding first ([`P.M33428` line 7](../Edition/P/Arithmetic/P/ProjectiveBoundFromSlopeGrowth.lean#L12);
[`P.M55066` lines 7–11](../Edition/P/NumberFields/P/ProjectiveLevelExponentRecovery.lean#L12-L17)):
$\texttt{projectiveBound}\ n\ b\ k=
(\texttt{comparisonCoefficient}\ n\ (5b^2)\ R+1)\cdot R$ with
$R=\texttt{amplificationFactor}\ b\ b\ n\ k$, and
$\texttt{comparisonCoefficient}\ n\ a\ k=
\big(200\,(2k\cdot\texttt{importedComparisonConstant}\ (a^2)\ a\ (20k^4))^3\big)^{\texttt{projectiveExponent}\ n}$.
The amplification factor is
$(2k+2)^{(4s+14)((2s+3)an)+10(s+2)}$
([`P.M09223` line 7](../Edition/P/PolynomialCriteria/E/ExplicitPrimeSelectionRadicalCutoffs.lean#L13)),
so at $a=s=b$ its exponent is exactly the left side of the estimate `e` below.
The proof therefore bounds, in order: the comparison constant's first argument,
the amplification exponent, the amplification factor itself, and finally
$(200m^3)^{\texttt{projectiveExponent}\ n}$ for the resulting $m$.

1. **The squared argument (`a₂`, original lines 21–24).**
$(5b^2)^2=25b^4\le2^6\cdot(2^{2x+6})^4=2^{8x+30}$, by `ring`, then
`Nat.pow_le_pow_left a₁ 4`, then `ring` again. This is used three times: in
`h2`’s `omega`, as `a^2≤2^i` for `comparison_constant_below` at `a=5b^2`,
`i=8x+30`, and as `(5b^2)^2≤2^(8x+30)` fed to
`imported_below_pow_of_le_two_pow` applied to `h2`.
2. **The amplification exponent (`e`, original lines 25–33).**
$(4b+14)((2b+3)bn)+10(b+2)\le2^{7x+25}$. The middle product is at most
$18\cdot2^{2x+6}\cdot\big(5\cdot2^{2x+6}\cdot2^{2x+6}\cdot2^x\big)
=90\cdot2^{7x+18}$: the factors $4b+14\le18\cdot2^{2x+6}$ and
$2b+3\le5\cdot2^{2x+6}$ are `omega` from $b\le2^{2x+6}$ (using
$1\le2^{2x+6}$). For the remaining factors use `a₁` for $b$ and `hn` for $n\le2^x$. The
remaining $10(b+2)$ is absorbed because the target is rewritten as
$128\cdot2^{7x+18}$ and `omega` closes $90\cdot2^{7x+18}+10(b+2)\le
128\cdot2^{7x+18}$ from $b\le2^{2x+6}\le2^{7x+18}$.
3. **The amplification factor (`T`, original lines 34–36).** The constant
`c := tower_bound_of_le_two_pow_twenty` at $y=2x+100$ (any $a\le2^{20}$ is
`ImportedBelow 0 y 0 a` when $20\le y$;
[`P.M26213` lines 35–36](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L40-L41))
gives `ImportedBelow 0 (2x+100) 20 (2k+2)` via
`(((c 2).mul hk).add (c 2)).mono (c' := 20)`: `.mul` adds offsets by
$\max+2$, `.add` likewise, `.mono` raises the offset to $20$.
`imported_below_pow_of_le_two_pow`
([`ImportedBelow` power rule](../Edition/P/Arithmetic/S/ScaledLogSizeAndTowerGrowth.lean#L14-L19):
`ImportedBelow 0 y c a → b ≤ 2^j → ImportedBelow 0 (y+j) c (a^b)`) with `e`
as $b\le2^j$ at $j=7x+25$ gives $R=(2k+2)^{\text{exponent}}$ below
$0\ (9x+125)\ 20$, and `below_absorb_offset` (offset folded into the level;
[`CoordinateApproximationTowerCutoff` lines 13–14](../Edition/P/Arithmetic/C/CoordinateApproximationTowerCutoff.lean#L13-L14))
absorbs it to `ImportedBelow 0 (9x+145) 0 R`, since
$(9x+125)+20=9x+145$. The proof then generalizes $R$.
4. **The comparison constant (`D`, original lines 38–46).** First
`ImportedBelow 0 (x+4) 0 (2*(5b^2)^2)`: by `a₂` and `pow_succ` this is
$\le2^{8x+31}$, and $8x+31\le2^{x+4}$ by `pow_add` and `x<2^x` (`omega`).
`imported_below_pow_of_le_two_pow` applied to that and `a₂` bounds
$(2a^2)^{a^2}$ at level $9x+34$, absorbed to $y=9x+151$. The other input is
$K=20R^4$ at level $9x+145$ with offset $6$, shifted by `.absorb_shift` to
level $9x+151$, offset $0$. These are exactly the hypotheses of
`comparison_constant_below`
([lines 19–20](../Edition/P/Arithmetic/C/CoordinateApproximationTowerCutoff.lean#L19-L20)), together with the numerical conditions
$20\le y$, $a^2\le2^i$ and $i\le y$.
Its conclusion at $y=9x+151$, $i=8x+30$ is
`ImportedBelow 0 (33x+341) 0 (importedComparisonConstant ((5b^2)^2) (5b^2) (20*R^4))`,
since $(9x+151)+3(8x+30)+100=33x+341$. This comparison-constant theorem is a
proved upstream input, invoked here, not reproved.
5. **Assembly (original lines 47–51).** With $m=2R\cdot
\texttt{importedComparisonConstant}\ldots$ from step 4 (`m`, by `.mul` and
`.mono (c' := 2)`), $Q$ bounds $200m^3$ (multiplying by the `c₁ 200` constant),
and `M` bounds $(200m^3)^{\texttt{projectiveExponent}\ n}$: the exponent bound
is the same-file lemma `cubic_bound_le_two_pow_of_le_two_pow`
([original lines 10–14](../Edition/P/Arithmetic/P/ProjectiveGrowthBoundTransfer.lean#L15-L19)):
$\texttt{projectiveExponent}\ n\le2^{14}\cdot2^x\cdot(2^{21}\cdot2^x)^2
=2^{3x+56}$ by `ring`, using `growthExponent_le_linear` for the inner factor.
`imported_below_pow_of_le_two_pow Q` at that exponent, absorbed to level
$36x+420$, bounds the lattice factor. Adding the constant $1$ (`u`), multiplying
by the absorbed $R$, raising the offset to $10$ (`.mono`) and absorbing once
more ($(36x+420)+10=36x+430$) gives
`ImportedBelow 0 (36x+430) 0 (((200*m^3)^(projectiveExponent n) + 1) * R)`,
which is the unfolded goal. The final absorb is numerically tight
(`(36x+420)+10=36x+430`), discharged as `≤` by `omega`; the preceding mono
is `4≤10` by `decide`. The offset $10$ is chosen so that the absorbed level
is exactly $36x+430$.

### Project-02: inside `slope_one_parameter_bounds` (`P.M83202`)

This is the slope-one analogue of the previous subsection, and it reuses its lemma at exactly one point. The statement ([original lines 14–15](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L19-L20)) is $\texttt{projectiveExponent}(\texttt{order}(t+1))\le2^{3l+83}\ \land\ \texttt{ImportedBelow}\ 0\ (36l+754)\ 10\ (\texttt{slopeOneAdditiveConstant}\ t)$ under $l=1488(t+2)$ and the hypothesis `coeff : DiscriminantCoefficientBound`, i.e. $\texttt{discriminantCoefficient}\ t\le2^{2^{13}(t+2)}$ for all $t$ ([`P.M21367` original line 81](../Edition/P/Arithmetic/S/SlopeOnePeriodConstructionStatements.lean#L86)). `coeff` is **not** proved in this module; it is an input, discharged in the assembly chain above. The discriminant summand is disposed of first: `tower_bound_of_le_two_pow` applied to `coeff t` weakened by $2^{13}(t+2)\le36l+754$ (`omega` from $l=1488(t+2)$) gives `ImportedBelow 0 (36l+754) 0 (discriminantCoefficient t)`, the term named `D` in the proof, saved for the final `.add`.

The goal is then unfolded ([original line 22](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L27)): `slopeOneAdditiveConstant` is $\texttt{constantFromBound}(\texttt{projectiveBound}\ (\texttt{order}(t+1))\ (7\cdot\texttt{count2}(t+1)))\ (\texttt{certificateWeightBound}(t+1)) +\texttt{discriminantCoefficient}\ t$ ([original lines 11–12](../Edition/P/Arithmetic/E/ExplicitSlopeOneGrowthTransfer.lean#L16-L17)), with $\texttt{constantFromBound}\ B\ k=(100\cdot\texttt{degreeScale2}\ k\cdot (B(\texttt{degreeScale2}\ k)+1))^2$ and $\texttt{degreeScale2}\ k=1000k^4$ ([`P.M85510` lines 60–61](../Edition/P/Arithmetic/W/WittPeriodVanishingSetup.lean#L71-L72)). Unfolding `count2`, `certificateWeightBound`, `order`, `certificateLevel` and `clippedFloor`, and rewriting `rootAuxiliaryOffset 3 = 61` (by `rfl`) and `auxiliaryLength 61 3 (t+1) = l` (by `rw [auxiliaryLength]` then `ring`: $6(t+2)\cdot4\cdot62=1488(t+2)$; definitions at [`P.M70210` lines 11–12](../Edition/P/Arithmetic/S/SquarefreeFormHeightAssemblyInputs.lean#L17-L18)), the goal becomes a bound on $(100\cdot\texttt{degreeScale2}\ k_{t+1}\cdot (\texttt{projectiveBound}\ (\texttt{certificateDepth}\ 3\ l+1)\ (7\max(10r^2,\texttt{certificateDepth}\ 3\ l+1))\ (\texttt{degreeScale2}\ k_{t+1})+1))^2+\texttt{discriminantCoefficient}\ t$, where $r=\texttt{exponentR2}\ 3\ (t+1)$ is generalized (`generalize ... at hr₂`) with the retained fact $2r\le l$, hence $r\le l$, and $k_{t+1}=20r^2\cdot\texttt{depthScaledWeightBound}\ 61\ l\ (\texttt{certificateDepth}\ 3\ l)+\texttt{certificateSizeBound}\ 3\ l$.

The certificate depth is bounded first. By definition $\texttt{certificateDepth}\ q\ l=4^{\lfloor(l+\texttt{firstPowerExponent}\ q+1)/2\rfloor}-1$ ([`P.M84298` line 35](../Edition/P/Arithmetic/W/WittAuxiliaryGrowthParameters.lean#L41)) with $\texttt{firstPowerExponent}\ 3=7$. The proof shows $4^{\lfloor(l+8)/2\rfloor}\le2^{l+8}$ by rewriting $4$ as $2^2$, using `← pow_mul`, and `Nat.pow_le_pow_right` with $2\lfloor(l+8)/2\rfloor\le l+8$; unfolding `certificateDepth`/`firstPowerExponent` and `pow_succ` then gives $2\cdot\texttt{certificateDepth}\ 3\ l\le2^{l+9}$ by `omega` (call it `m0`). From `m0`: `M : ImportedBelow 0 l 11 (certificateDepth 3 l + 1)` is `(tower_bound_of_le_two_pow (c := 9) (by omega)).add (n₀ 1)` — the first summand is the depth bounded (by that same `omega`) by $2^{l+9}$, and `.add` raises the offset to $\max(9,0)+2=11$; and $S:\ 4\cdot\texttt{certificateDepth}\ 3\ l+2\le2^{l+11}$ by `pow_add`/`omega`. `T := (n₀ 8).mul (M.pow 2)` is the tower bound for the value $8(\texttt{certificateDepth}\ 3\ l+1)^2$.

`κ` bounds $\texttt{certificateSizeBound}\ 3\ l= \big(2\big(8(\text{depth}+1)^2(l+(\texttt{matrixAuxiliaryOffset}\ 3+2))\big)+1 \big)^{4\cdot\text{depth}+2}$ ([`P.M84298` lines 37–38](../Edition/P/Arithmetic/W/WittAuxiliaryGrowthParameters.lean#L43-L44); $\texttt{matrixAuxiliaryOffset}\ 3=58$, so the offset constant is $60\le2^{20}$ by `decide`). The base is assembled from `T`, `L` (the bound $\texttt{ImportedBelow}\ 0\ l\ 0\ l$) and constants, raised to offset $30$ by `.mono`; `imported_below_pow_of_le_two_pow` with exponent bound `S` at $j=l+11$ then gives the size bound at level $l+(l+11)$, absorbed by `below_absorb_offset` to `ImportedBelow 0 (2l+60) 0 (certificateSizeBound 3 l)` since $l+(l+11)+30=2l+41\le2l+60$. `C` bounds $\texttt{depthScaledWeightBound}\ 61\ l\ \text{depth} =(\text{depth}+1)\cdot\texttt{auxiliaryDegreeAllowance}\ 61\ l\ \text{depth}$ ([`P.M66040` lines 69, 72](../Edition/P/Arithmetic/S/SquarefreeFormWittConstraints.lean#L75-L78)), whose allowance is $2\cdot\texttt{baseMultiplicity}(\text{depth})\cdot(l+61)$ with $\texttt{baseMultiplicity}\ m=8(m+1)^2$ ([`P.M95527` line 47](../Edition/P/Arithmetic/H/HeightConductorEliminationFramework.lean#L53)): the factors in `C` are exactly $(\text{depth}+1)$, $2$, $8(\text{depth}+1)^2$ (the value of `T`), and $(l+61)$, raised to offset $22$ at level $l$.

`Z` is the bound for $\texttt{degreeScale2}\ k_{t+1}=1000\,k_{t+1}^4$ at level $2l+60$, offset $20$: the inner $20r^2\cdot\text{(depthScaledWeightBound)}$ is built at level $l$ from `R` ($r\le l$, via `ImportedBelow.of_le2`) and `C`, lifted to level $2l+60$, offset $0$ by the local helper `up` (any offset $c\le60$ at level $l$ absorbs, since $l+c\le2l+60$), added to `κ`, raised to the fourth power (`.pow 4`), and multiplied by $1000$ (`n₁ 1000`), then `.mono` to offset $20$ by `decide`. Two numeric inputs remain for the projective-bound lemma: `depth : certificateDepth 3 l + 1 ≤ 2^(l+9)` (from `m0` by `pow_add`/`omega`), and `shape : 7 * max (10 * r^2) (certificateDepth 3 l + 1) ≤ 2^(2*(l+9)+6)`, whose proof uses $r^2\le(2^r)^2=2^{2r}\le2^l$ by `Nat.pow_le_pow_left` and `← pow_mul`, bounds $7\le2^3$ by `norm_num`, takes `max_le` of $10r^2$ (by `pow_add`/`omega` from $r^2\le2^l$) and `depth`, and finishes by `← pow_add` and `Nat.pow_le_pow_right`.

The application is now `projective_growth_imported_below (x := l + 9)` with $0<\text{depth}+1$ by `Nat.succ_pos`, `hn := depth`, $a_1 :=$ `shape`, and $k$ supplied by `Z` absorbed to level $2(l+9)+100=2l+118$ and mono'd to offset $16$ — precisely the $\texttt{ImportedBelow}\ 0\ (2x+100)\ 16\ k$ hypothesis of the previous subsection at $x=l+9$. Its conclusion $\texttt{ImportedBelow}\ 0\ (36(l+9)+430)\ 0\ (\texttt{projectiveBound}\ldots)$ is absorbed to level $36l+754$ by the equality $36(l+9)+430=36l+754$; this is `B`. The first conjunct needs no such lemma: `cubic_bound_le_two_pow_of_le_two_pow (Nat.succ_pos _) depth` gives $\texttt{projectiveExponent}(\text{depth}+1)\le2^{3(l+9)+56}$, and $3(l+9)+56=3l+83$ by `omega`. The second conjunct is $((((n_2\ 100)\cdot Z)\cdot(B+1))^2+D)$ mono'd to offset $10$ at level $36l+754$: the factors are $100$, $\texttt{degreeScale2}\ k_{t+1}$ (below by `Z` absorbed from $2l+60$), $\texttt{projectiveBound}\ldots+1$ (below by $B$ plus the constant $1$), squared by `.pow 2` — exactly the unfolded `constantFromBound` — plus the saved discriminant term `D`. From here the guide's `explicit_slope_one_of_growth_bounds` paragraph applies unchanged: $36l+754+10\le2^{16}(t+2)$ and $3l+83\le2^{13}(t+2)$ at $l=1488(t+2)$ are the two `omega` goals that enlarge the offsets to $C_t$ and $B_t$.
