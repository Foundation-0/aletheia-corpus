# Uniform Mordell Count Sharp and the model threshold

The statement combines two different uses of “many points.” One conclusion rules out more than a specified number of rational points. The other says that **if** the number of points exceeds a threshold depending only on genus, then the function field has a model of bounded degree and coefficient height. The field degree enters these conclusions in different places.

The Alpöge–Anonymous–Claude projects 03 and 08 contain byte-identical copies of `Statements.UniformMordellCountSharp`. The final lines `Statements.UniformMordellCountSharp 107–114` pair `Count` and `Model`. This guide traces the two proofs in their respective projects without a new Lean build or an independent check of the mathematical inputs.

Let $F$ be a number field of degree $d$, let $L=\log|\operatorname{disc} F|$, and let $C/F$ be smooth, proper and geometrically integral of genus $g\ge2$. Points are sections over $F$. The genus is the dimension of the space of regular differentials (`Statements.UniformMordellCountSharp 55–70` and `Statements.UniformMordellCountSharp 82–91`). Write $A_m(b)$ for Lean's `ack m b`.

| Quantity | Published bound or hypothesis |
|---|---|
| Point count for every such curve | $\#C(F)\le A_{11}(g+d+5)$ |
| Hypothesis for the model conclusion | $\#C(F)>A_{18}(g+5)$ |
| Degree in each variable of the resulting model | At most $A_{18}(g+5)$ |
| Sum of coefficient heights of that model | At most $A_{18}(g+d+5)(1+L)$ |

These are explicit one-sided bounds. “Sharp” is part of the statement name. It does not assert matching lower bounds. For example, genus two over $\mathbb Q$ gives the point bound $A_{11}(8)$ and the model threshold $A_{18}(7)$. The point bound depends on $d$ and can grow as $d$ varies, while the threshold for that genus stays fixed. The statement asserts no existence of curves exceeding the threshold.

## Project 03 · Count

The [count entry point](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L52-L69) preserves genus and points. In `P.M64130 7–17` an equivalence identifies $C(F)$ with the valuation rings of $F(C)$ containing $F$ whose residues all come from $F$. The function-field genus uses the intersection of spaces of regular forms over valuation rings (`P.M52362 13–23`). The count is the `degree` projection in `P.M92690 42–46`. The nearby indices 7 and 12 belong to other conclusions in `P.M92690 16–23`.

### How a tower becomes index 11

Put $T_0(x)=x$ and $T_{h+1}(x)=2^{T_h(x)}$. The initial function is

$$
D(b)=T_5\bigl(10^8(b+1)^3\bigr).
$$

See `P.M26075 8–10` and `P.M51621 31–33`. The first projection of `P.M18308 46` supplies the input in `P.M54094 10–17`. At complexity $b$ and field degree at most $b$, the input gives a dichotomy for a point satisfying a polynomial system equipped with normalized tangent vectors.

* The free coordinates satisfy a nonzero integer polynomial of degree at most $D(b)$ and sum of absolute coefficients at most $2^{D(b)}$ (`P.M51105 19–20` and `P.M51105 25–26`).
* Otherwise, for all allowed choices of nonzero logarithmic derivative determinants at the places, a sum of local terms is bounded above by $\sum_i\mathrm{logHeight}_1(x_i)/(b+1)+L+D(b)$. A determinant is $\det(v_s(I_j)/x_{I_j})_{s,j}$ (`P.M82343 17–18`).

Define $J(f)(b)=f^{[f^{[99]}(b)]}(b)$, where the superscript counts iterates. For the first jump, `P.M02883 13–15` passes to a family with parameters held fixed. Provided the free coordinates of the candidate set escape every nonzero polynomial of degree at most $J(D)(b)$, one candidate satisfies the estimate in `P.M19707 32–42` with error $L/(b+1)+J(D)(b)$. This smaller coefficient on $L$ is what the counting argument needs.

The conversion in `P.M78596 30–31` uses an output dominating five additional jumps. It is applied in `P.M92690 33–39`. To follow why this part gives a count independent of $L$, read [Uniform Mordell Count](UniformMordellCount.md). The projects share the same proof in `P.M20793`. It groups points by intermediate field degree (`P.M20793 317–344`), controls the discriminant of each field by the generating heights (`P.M20793 244–261`), and counts the fibers of a parameter of degree at most $12g^3$ (`P.M25834 65` and `P.M20793 458–499`).

The changed growth estimate is explicit. The order comparison is pointwise.

1. `P.M03846 103–109` gives $D\le A_4^{[5]}$.
2. If $f\le A_m^{[5]}$ for $m\ge4$, then $J(f)\le A_{m+1}^{[5]}$. The proof first bounds $f^{[n]}(b)$ by $A_{m+1}(5n+b)$ and uses this even when $n=f^{[99]}(b)$ (`P.M03846 20–42`).
3. One jump to pass to fibers and five more for counting give $J^{[6]}(D)\le A_{10}^{[5]}$. Finally $A_m^{[n]}(b)\le A_{m+1}(n+b)$ (`P.M03846 7–12`). Thus $A_{11}(b+5)$ suffices. The specialization $k=5,i=1$ is visible in `P.M03846 111–116` and `P.M92690 42–44`.

The final input is $b=g+d$. The index stays fixed at eleven for every genus and degree.

## Project 08 · Model

The [model entry point](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L73-L105) transfers a polynomial and two generators. The conclusion in `Statements.UniformMordellCountSharp 101–103`, with `strongBound` from `Statements.UniformMordellCountSharp 47`, is conditional on the **strict** inequality in the table. It asks for $P\in F[T][Y]$ and $t,y\in K=F(C)$ such that

$$
t\text{ is transcendental over }F,\quad F(t,y)=K,\quad
P(t,y)=0,\quad 0<\deg_Y P=[K:F(t)].
$$

The degree condition bounds $\deg_Y P$ and every $\deg_T P_i$ for $P=\sum P_i(T)Y^i$. It allows a monomial with total degree larger than the bound on a single variable. Write $h(z)=\mathrm{logHeight}_1(z)/d$. The height $h_P$ is the sum over scalar coefficients of $\mathrm{logHeight}_1(c)/d$ (`Statements.UniformMordellCountSharp 15` and `Statements.UniformMordellCountSharp 28–39`). This describes a function-field model. Smoothness is assumed for $C$ and is not a required property of this plane equation.

The transfer in `P.M25770 9` uses `P.M46015 21–24`. To find the actual height estimate, follow `P.M33361 35–41` to the first implication in `P.M78596 30–31`. That implication uses `w831048` at `P.M84528 189–191`. Its proof in `P.M69241` explains why the threshold need not depend on the field degree.

### Many points force a model of controlled height

The underlying arithmetic estimate here permits any field degree and uses error $G(r+d)(1+L)$ at complexity $r$ (`P.M19707 32–40`). The following calculation uses the intermediate function $G$ at the stage of `P.M69241 132–146`. Write $G'$ for the output at this stage, with $G^{[99]}\le G'$. Set

$$
n=12g^3,\qquad a=G(n),\qquad b=G(n+2a).
$$

Choose a model of degrees at most $n$ within one height unit of any other such model. The proof takes the least natural number bounding the height of some model (`P.M69241 19–39`). Write $h=h_P$, $e_1=G(a+d)(1+L)$ and $\Lambda=a(1+h+e_1)$.

1. **Find many small values of $t$.** At most $G(n+G(a))$ rational places have $h(t_O)+h(y_O)>\Lambda$, by the first estimate in `P.M25834 164–168`. Here $t_O,y_O$ are the evaluations at a place, with value zero at a pole (`P.M25834 17`). The proof checks
   $G(n+G(a))+G(n+2a+G(b))\le G'(g)$.
   Thus more than $G'(g)$ points force more than $G(n+2a+G(b))$ places with $h(t_O)\le\Lambda$ (`P.M69241 143–175`). The count thresholds here depend on $g$ alone. The *height cutoff* $\Lambda$ can depend on $F$.
2. **Construct a second model.** Use `P.M25834 170–176` with $H=\Lambda$, $k=2a$ and complexity $b$. The new model still has degrees at most $n$. Its height $h'$ satisfies
   $h'\le\Lambda/(2a+1)+aG(b+d)(1+L)+b$.
   See `P.M69241 179–186`. The arithmetic lemma supplies both a new model and a place of controlled height. Only the model is needed here.
3. **Eliminate the original height.** Since $h\le h'+1$ and $\Lambda/(2a+1)\le(1+h+e_1)/2$, rearrangement yields

$$
h'\le 2+G(a+d)(1+L)+2aG(b+d)(1+L)+2b.
$$

The comparison in `P.M69241 187–214` bounds this by $G'(g+d)(1+L)$ and the degrees by $G'(g)$. This separation explains the two arguments of the final growth function.

### Where index 18 comes from

Start with $A_4$. Seven jumps give the arithmetic input, one more fixes its parameters,
and five more control the model. A final estimate converts five iterates of $A_{17}$ to
one application of $A_{18}$. The point count uses a separate growth estimate.

The base function `w347205` is `importedBaseBound B importedBlockSize` (`P.M51912 92–93`). Its formula is

$$k\mapsto (k+2)^{k+2}+\sum_{j<k+1}(B(\mathrm{importedBlockSize}\ j)+1)(\mathrm{importedBlockSize}\ j+1).$$

Its seven-jump output is `importedVojtaBound B importedBlockSize` $=\mathrm{jump2}^{[7]}(\mathrm{importedBaseBound}\ B\ \mathrm{importedBlockSize})$ (`P.M51912 95`).

Why does a $6$ in `imported_base_tower_bound` turn into an $8$ on the next line?
Unfold `ImportedBelow` in `P.M26213 26`. It adds two outer powers of two.
For the chosen parameters the upper bound in `P.M12325 62–75` is

$$
2^{2^{\mathrm{expTower}\ 6\ (k+20+170)}}
= \mathrm{expTower}\ 8\ (k+190) \le A_4(k+198).
$$

The last inequality uses `tower_le_ack_four` (`P.M12325 51–60`).
To reach $A_4^{[5]}(k)$ it remains to show $k+198\le A_4^{[4]}(k)$.
The proof combines $k+5\le A_4(k)$ with $8\cdot 2^x\le A_4(x)+3$
(`P.M12325 14–18`, `P.M12325 77–89`).

**One jump.** Assume $G(x)\le A_m^{[5]}(x)$ for every $x$, with $m\ge4$.
By monotonicity, $G^{[n]}(b)\le A_m^{[5n]}(b)\le A_{m+1}(5n+b)$.
The second step is `iterate_ack_le_ack_succ` (`P.M12325 7–12`, `P.M12325 20–25`).
The key is to use this estimate twice, since `P.M51105 11` defines

$$
\mathrm{jump2}\ G\ b=G^{[G^{[99]}(b)]}(b).
$$

First take $n=99$. The bound $5\cdot99+b\le A_{m+1}^{[2]}(b)$ puts $G^{[99]}(b)$
below $M=A_{m+1}^{[3]}(b)$. Now take $n=G^{[99]}(b)$. Since $b\le M$,
$5n+b\le 6M\le A_{m+1}(M)$ by the exponential lower bound. The last application of
$A_{m+1}$ gives $\mathrm{jump2}\ G\ b\le A_{m+1}^{[5]}(b)$ (`P.M12325 26–42`).

Induction on the number of jumps gives $\mathrm{jump2}^{[i]}G\ b\le A_{4+i}^{[5]}(b)$ from a base bounded by $A_4^{[5]}$ (`P.M12325 44–49`).
At $i=7$ the arithmetic input is bounded by $A_{11}^{[5]}(g)$. The stand-alone arithmetic
estimate collapses these iterates to $A_{12}(g+5)$ (`P.M12325 91–93`). The model argument
keeps the iterates and continues counting jumps.

**The model comparison.** The step in `P.M69241` assumes $G^{[99]}(x)\le G'(x)$ for every
$x$ (`P.M51105 13`). The two estimates below use that same assumption. They each need
far fewer than 99 iterates, so they can share one bound.

`twelve_mul_cube_le_growth` gives $12g^3\le G(g)$ for $g\ge2$ (`P.M69241 81–86`).
For $n\le G(b)$, `nested_growth_sum_le_iterate` bounds

$$G(n+G(G(n)))+G(n+2G(n)+G(G(n+2G(n)))) \le G^{[99]}(b).$$

The two summands fit under iterates $5$ and $8$. Adding them takes the bound to iterate $9$,
then the proof relaxes it to $99$ (`P.M69241 62–67`, `P.M69241 88–102`).
With $d\le b$ and $2\le b$, `nested_growth_bound_le_iterate` gives

$$2+G(G(n)+d)+2\,G(n)G(G(n+2G(n))+d)+2G(n+2G(n))\le G^{[99]}(b).$$

The doubled product fits under iterate $9$. Two additions take the estimate to iterate $11$
before the final relaxation (`P.M69241 104–127`).

Domination by $G'$ turns these into bounds by $G'(g)$ and $G'(g+d)$ (`P.M69241 147–148`, `P.M69241 190–193`).

The height comparison has the same shape. With $a=G(n)$, $b=G(n+2a)$, $e_1=G(a+d)(1+L)$ and $\Lambda=a(1+h+e_1)$,
`exists_model_height_near_inf` supplies $h\le h'+1$ for a second model (`P.M69241 19–39`, `P.M69241 185–186`), and
$\Lambda/(2a+1)\le(1+h+e_1)/2$ (`P.M69241 202–205`).
Rearrangement gives the displayed bound for $h'$ (`P.M69241 206–210`).
The last comparison gives $G'(g+d)(1+L)$ for the height and $G'(g)$ for the degrees
(`P.M69241 211–214`, `P.M69241 187–189`).

**Putting the jumps together.** The seven arithmetic jumps and one jump to fixed parameters
give eight (`P.M83583 8–28`, `P.M51103 39–43`). The model comparison takes five more
(`P.M51103 31–37`, `P.M51103 47–49`, `P.M33361 35–41`).
That gives $4+8+5=17$. Applying `iterate_ack_le_ack_succ` once to the five remaining iterates
gives $A_{17}^{[5]}(b)\le A_{18}(b+5)$. This last step accounts for both the index $18$
and the shift by $5$.

## Proof chain 1 · Project-03 count: public points to the `degree` projection at index 11

Line convention for the three insertions below. A bare `P.Mxxxxx a–b` is an archive range in the project named in the sentence (project-03 in this section). Clickable ranges are reading-edition ranges in `Edition/` for library modules and `EntryPoints/` for adapters, with archive ranges stated beside the main `P.M` traces. The two numbering systems differ because reading files add a header and a blank line (five or six extra lines here) and may also wrap long lines. For `Statements.UniformMordellCountSharp` they happen to coincide: the restored archive text and [the reading statement file](../Edition/Statements/UniformMordellCountSharp.lean#L1-L116) are identical, 116 lines each.

### 1.1 The public side, and the entry-point adapter

The public genus and point type are scheme-theoretic. `SmoothCurve` packages a scheme `X`, `hom : X ⟶ Spec F`, and relative-dimension-one smoothness, properness and geometric integrality ([reading/archive `Statements` lines 65–70](../Edition/Statements/UniformMordellCountSharp.lean#L65-L70)). Its function field is `C.field := C.X.functionField`, with `F`-algebra structure from the constants map ([lines 58–60](../Edition/Statements/UniformMordellCountSharp.lean#L58-L60) and [78–80](../Edition/Statements/UniformMordellCountSharp.lean#L78-L80)). Public regular forms are the intersection over scheme points `x : C.X` of `formsOn F (localRing x)`, and `genus` is its `F`-finrank ([lines 62–63 for `localRing`](../Edition/Statements/UniformMordellCountSharp.lean#L62-L63), [lines 82–84 for `forms`/`genus`](../Edition/Statements/UniformMordellCountSharp.lean#L82-L84)). A point is a section `x : Spec F ⟶ C.X` with `x ≫ C.hom = 𝟙 _` (line 86), and `UniformPoints G` bounds `ENat.card C.Point` by `G (C.genus + finrank ℚ F)` under `2 ≤ C.genus` ([lines 90–91](../Edition/Statements/UniformMordellCountSharp.lean#L90-L91)). `Count` is `UniformPoints (fun b => ack 11 (b + 5))` ([lines 107–108](../Edition/Statements/UniformMordellCountSharp.lean#L107-L108)).

The project-03 adapter does not prove that bound; it transports it between two definitions of smooth curve. In [the count entry point](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L35-L39), `curveDefinitions_eq` proves `formsOn`, `constants` and `localRing` agree by `⟨rfl, rfl, rfl⟩`. The conversions `toImportedCurve`/`fromImportedCurve` reuse exactly `C.X C.hom C.smooth C.proper C.integral` ([lines 43–48](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L43-L48)), `inverse` proves both round trips are `rfl` and forward genus preservation `(toImportedCurve C).genus2 = C.genus` ([lines 52–55](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L52-L55)), and `points` extends this to an iff `UniformPoints G ↔ ImportedUniformPoints G` for every `G` by applying a bound to the converted curve ([lines 57–61](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L57-L61)). Specialising to `ack 11 (b + 5)` gives `count_iff_imported`, and `sharpUniformMordellCount` is `count_iff_imported.mpr importedSharpUniformMordellCount` ([lines 63–69](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L63-L69)). So the whole mathematical content is delegated to `importedSharpUniformMordellCount`, the last theorem of archive project-03 `P.M64130`, line 17.

### 1.2 `P.M64130`: scheme points and genus become valuation rings

Archive project-03 `P.M64130` lines 7–10 is `w131481`, and lines 12–15 are its transport lemma `w616194`; line 17 applies it. The reading names are `curve_model_data`, `uniform_points_of_count` and `importedSharpUniformMordellCount` in [UniformPointsFromCurveModels](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L12-L15), [lines 17–20](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L17-L20) and [line 22](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L22-L22). The proof is only extraction:

```lean
obtain ⟨h, hSpanEq, -, e, -⟩ := curveFieldComparison F C
exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) hSpanEq, ENat.card_congr e⟩
```

[reading lines 14–15](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L14-L15) (archive lines 9–10 with `w382262` for `hSpanEq`). The five-component comparison package is consumed as follows: the first component `h` is returned as the function-field hypothesis; the second, an equality of submodules of regular differentials, is pushed through `finrank F` to give the genus equality `C.genus2 = genus2 F C.field`; the fourth component `e`, an equivalence of points, is pushed through `ENat.card_congr` to give `ENat.card C.RationalPoint2 = (points2 F C.field).encard`. The third component and the pointwise local-ring clause for `e` are discarded with `-`. In archive terms the package is the constant `w395860 F C` applied at line 9; in the reading edition it is the theorem [curveFieldComparison](../Edition/P/Curves/S/ShafarevichBaseInputProjections.lean#L187-L189). Line 187 builds `effective_height_results` as `slope_one_ingredients.top field_arithmetic_inputs`. Line 189 projects `effective_height_results.curveFieldComparison`. `P.M64130` uses this package to transfer the bound to curves.

The comparison package states, for `[PerfectField F]`, the conjunction `IsFunctionField2 F C.field ∧ C.forms2 = regularFormsAtAllValuationRings F C.field ∧ HasRiemannRochGenus … ∧ ∃ e : C.RationalPoint2 ≃ rationalValuationRings …, ∀ x, (e x).1.toSubring = localRing2 x.centre2` ([CurveFunctionFieldDictionary lines 32–34](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L32-L34)). Two reading names for the same-formula function-field predicate occur across files: `IsFunctionField2` ([lines 18–20](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L18-L20)) and `IsCurveFunctionField` in `P.M52362`, both saying `(∃ t, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x, IsAlgebraic k x → ∃ c, algebraMap k K c = x` ([CurvePointCountingCorollaries lines 19–20](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L19-L20), archive project-03 `P.M52362` lines 13–14). The second conjunct says the elements of `K` algebraic over `k` are exactly `k` itself; the first says `K` is finite over a rational subfield `k⟮t⟯`.

The function-field genus replaces the scheme intersection by a valuation-ring intersection. Archive `P.M52362` lines 16–20, reading [lines 22–26](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L22-L26): `regularDifferentials k K` is `⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • D k K u}`, and `genus2 k K := finrank k (regularDifferentials k K)`. The infimum ranges over valuation subrings containing `k`, with no scheme points left. The target point set is archive `P.M52362` lines 22–23, reading [`points2` lines 28–29](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L28-L29): `{O | (∀ c, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y − algebraMap k K c) < 1}`. The second clause is the residue condition: every element of `O` differs from some element of `k` by an element of valuation `< 1`, i.e. all residues come from `k`. The count predicate it feeds is `UniformPointCountBound G` (archive `P.M78596` lines 11–12), reading [lines 17–18](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L17-L18): `IsCurveFunctionField F K → 2 ≤ genus2 F K → (points2 F K).encard ≤ G (genus2 F K + finrank ℚ F)`.

`P.M64130` then transports any such bound back to curves (archive lines 12–15, reading [lines 17–20](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L17-L20)): obtain the triple, `rw [gen] at two ⊢`, and `exact card ▸ h F _ hBase two`. The rewrite changes the hypothesis `2 ≤ C.genus2` and the bound argument `G (C.genus2 + finrank ℚ F)` simultaneously to their function-field forms; `card ▸` rewrites the goal cardinal from `ENat.card C.RationalPoint2` to `(points2 F C.field).encard`. Note what is proved here: only this transport. `curveFieldComparison` supplies the forms equality and point bijection used in these two steps.

### 1.3 `P.M02883`: the first jump, and what “bounded degree” means

Definitions first. Reading [EffectiveGrowthAndPolynomialPredicates lines 15–21](../Edition/P/Vojta/E/EffectiveGrowthAndPolynomialPredicates.lean#L15-L21): `Good G := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b`; `jump2 G b := G^[G^[99] b] b` (the `J` of the summary above); `Lift G G' := Good G ∧ ∀ b, G^[99] b ≤ G' b`; `IteratedLift i G G' := Good G ∧ ∀ b, jump2^[i] G b ≤ G' b`, where `jump2^[i]` is the `i`-fold iterate of the function `jump2` on growth functions. Archive project-03 `P.M02883` lines 13–15, reading [`height_bound_implications_of_lift` lines 18–20](../Edition/P/Consequences/H/HeightBoundLiftImplications.lean#L18-L20), is the pair

```lean
((TangentMinorHeightBound G fun g d => G (g + d)) → UnrestrictedDenseHeightBound G') ∧
  (DegreeBoundStatement G G → BoundedDegreeDenseHeightBound G')
```

under the single hypothesis `IteratedLift 1 G G'`. It is proved by one term, `derive_dense_height_bound growth_closure_properties_hold regular_system_step_of_exceptional exists_nonexceptional_tuple_of_dense combine_regular_system_blocks G G' h` (reading line 20; archive line 15 is the same single application `w623995 … G G' h`). So `P.M02883` itself is a thin wrapper: all content is in the named inputs, whose reading imports are the five public imports at the top of its file ([lines 7–11](../Edition/P/Consequences/H/HeightBoundLiftImplications.lean#L7-L11)).

The two output predicates differ in exactly the side condition and error term that matter later. Reading [DenseRelativeHeightReductions lines 46–48](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L46-L48) define `UnrestrictedDenseHeightBound G := DenseRelativeHeightBound G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L))` and `BoundedDegreeDenseHeightBound G := DenseRelativeHeightBound G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g)`. The bounded-degree version is only required when the field degree `d` is at most the complexity `g`, and its error has coefficient `1 / (g + 1)` on `L = log |discr F|`. Its input `DegreeBoundStatement G G` gives a disjunction for admissible tangent data. Either `Exceptional2 (G g) (x ∘ .inl)` holds or the tangent-determinant estimate holds for every choice of nonvanishing place minors, with bound `(1 / (g + 1)) * ∑ heights + L + G g` under `finrank ℚ F ≤ g` ([ThreeExceptionalHeightInequalities lines 16–23](../Edition/P/Vojta/T/ThreeExceptionalHeightInequalities.lean#L16-L23)). In `P.M92690` only the second component `.2` is used, applied to one fixed `frames : DegreeBoundStatement G G`; the first component `.1` (unrestricted, see §2) is used in project-08, not here.

### 1.4 `P.M92690`: packaging `A` at 7, `B := degree` at 11, `C` at 12

Archive project-03 `P.M92690` lines 16–23 define the seven-field structure `w624524 A B C`; reading [`CountingAndHeightBounds` lines 21–28](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L21-L28) names the fields `integral_point_bound`, `degree`, `importedPlaneHeightTheorem`, `thue_bound`, `line`, `importedLogarithmicGeneralBound`, `final_bound2`. The theorem `bounds_of_step_estimates` (archive lines 25–40, reading [lines 30–45](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L30-L45)) assumes `Good G`, `frames : DegreeBoundStatement G G`, and three lift hypotheses at three different heights above the first jump: `hA : IteratedLift 1 (jump2^[1] G) A`, `hB : IteratedLift 5 (jump2^[1] G) B`, `hC : IteratedLift (0 + 1) (jump2^[6] G) C` ([reading lines 30–31](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L30-L31); archive line 26). Two internal monotonicity facts are proved inline: `up`, that the `k`-fold lift from `jump2^[i] G` to `jump2^[n] G` holds whenever `k + i ≤ n` ([lines 34–37](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L34-L37)), and `first`, that every `jump2^[n] G` with `n ≥ 1` satisfies `BoundedDegreeDenseHeightBound`, by `(height_bound_implications_of_lift (up 0 1 n)).2 frames` ([lines 38–39](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L38-L39); archive lines 33–34). This is the sole use of `P.M02883` in the count proof, at `n = 1` and `n = 6`.

Two different pipeline implications are then consumed, and keeping them apart prevents most misreadings. The curves pipeline is the specification `QuantitativeIntegralAndThueBounds` (archive `P.M78596` lines 30–31 defining `w602133`), reading [lines 37–39](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L37-L39): `IteratedLift 5 G G' → (UnrestrictedDenseHeightBound G → BoundedModelOfManyPoints G') ∧ (BoundedDegreeDenseHeightBound G → UniformPointCountBound G' ∧ UniformAffineZeroCountBound G')`. Its proof is archive project-03/08 `P.M84528` (treated in §2); `P.M78596` is definition-only. The integral pipeline is a different, one-fold-lift specification in namespace `Integral`, reading [QuantitativeIntegralAndThueStatements lines 37–40](../Edition/P/Consequences/Q/QuantitativeIntegralAndThueStatements.lean#L37-L40), whose `.2.1` turns `BoundedDegreeDenseHeightBound G` into `integralPointBoundWith G'` and whose `.2.2` turns `UniformAffineZeroCountBound G` into `numberFieldThueBoundWith G'`. In the wrapper it is instantiated as a `have` from named inputs — discriminant/Northcott facts and two integral-basis constructions — at [lines 32–33](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L32-L33) (archive `Integral.w194246 …` at lines 27–28), a wired theorem, not proved in `P.M92690`.

The assembly is four terms ([reading lines 40–45](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L40-L45); archive lines 35–40):

- `c₆`: the curves pipeline at `up 1 5 6`, applied to `first 1`, giving `UniformPointCountBound (jump2^[6] G) ∧ UniformAffineZeroCountBound (jump2^[6] G)`. This is the “six jumps” intermediate: five lift-steps above the first jump `jump2^[1] G`.
- `c`: the same pipeline at `hB`, applied to `first 1`, giving the pair at the target `B`. The tuple below takes `c.1` as `degree : UniformPointCountBound B` and `c.2` as `importedPlaneHeightTheorem : UniformAffineZeroCountBound B` — same function `B`, different conclusions.
- `f₆ := first 6`, consumed with `c₆.1`, `c₆.2` and `hC` to produce the three `C`-level components (`d.1`, `d.2`, sharp concentration at `C 0`).
- `(integral _ _ hA).2.1 (first 1)` for `integral_point_bound` at `A`, and `(integral _ _ hC).2.2 c₆.2` for `thue_bound` at `C`.

Specialisation is archive `P.M92690` lines 42–44, reading [`closing_condition` lines 47–49](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L47-L49): `CountingAndHeightBounds (ack 7 (·+5)) (ack 11 (·+5)) (ack 12 (·+5))`, from the tower `Good` fact, the frames fact `.1`, and lift-to-Ackermann facts at parameters `(1, 1)`, `(5, 1)` and `((0 + 1), 6)` matching `hA`, `hB`, `hC`. The projections are then mechanical ([lines 51–57](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L51-L57); archive lines 46–52):

- `uniform_count_ack` (archive `w540378`, line 46) is `closing_condition.degree : UniformPointCountBound (fun g => ack 11 (g + 5))`. This, and only this, is fed to `P.M64130` line 17.
- `plane_height_bound_ack` (line 53) is the other `B`-level field: `UniformAffineZeroCountBound B` means an affine plane-zero bound `encard {p | P.evalEval p.1 p.2 = 0} ≤ B (n + finrank ℚ F)` for primitive models of a curve function field of genus at least two, with the outer degree and each coefficient degree at most `n` ([UniformCurvePointCountSpecifications lines 25–28](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L25-L28); archive `P.M78596` lines 19–21). It is not a curve point count, despite sharing the index 11.
- Index 7 is `integral_bound_ack_seven`, `integralPointBoundWith (ack 7 (·+5))` (line 55); index 12 is `integral_bound_ack_twelve`, `numberFieldThueBoundWith (ack 12 (·+5))` (line 57), plus the three `C 0 = ack 12 5` fields at [lines 59–72](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L59-L72) (archive lines 54–67).

So the count at index 11 is `hB`’s five-fold lift from `jump2^[1] G`, packaged as `degree`; the neighbouring indices come from the independent `hA`/`hC` lift hypotheses and the fields that consume them. Proved in `P.M92690` itself: only `up`, `first`, the tuple assembly, and the projections. Wired inputs, in order of appearance: the tower `Good` fact, `frames`, the integral pipeline, the curves pipeline `P.M84528` (next section), and the three lift-to-Ackermann facts. None of these is an assumption of the final theorem — each is a named theorem applied — but none is proved in `P.M92690` either.

### 1.5 How the tower and its jumps fit below Ackermann functions (`P.M03846`)

Section 1.4 uses `arithmetic_tower_is_growth_function` once and specializes `iterated_lift_jump_to_ack` three times. The twelve theorems in project-03 [AckermannBoundsForIteratedGrowth lines 12–124](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L12-L124) explain why the resulting indices are 7, 11 and 12. Below, $A_m$ is `ack m`, $T_h$ is `expTower h`, and a superscript $[n]$ counts iterates, as in the summary under “How a tower becomes index 11”.

The objects are defined elsewhere. `arithmeticTowerBound g := expTower 5 (10 ^ 8 * (g + 1) ^ 3)` is the $D$ of that summary (archive `P.M51621` line 31, `w642877`; reading [line 36](../Edition/P/Vojta/E/EffectiveTangentAndRadicalBoundTargets.lean#L36-L36)), and `expTower` is the recursion `expTower 0 x = x`, `expTower (h + 1) x = 2 ^ expTower h x` (archive `P.M26075` lines 8–10, `w719260`; reading [lines 13–15](../Edition/P/AdditionalResults/E/ExplicitAbcTowerBounds.lean#L13-L15)). `Good`, `jump2` and `IteratedLift` are the definitions quoted in §1.3. Six lemmas about `ack` come from Mathlib and keep their library names in the archive: `ack_three` ($A_3(n)=2^{n+3}-3$), `ack_succ_succ` ($A_{m+1}(n+1)=A_m(A_{m+1}(n))$), `ack_mono_left` and `ack_mono_right` (monotonicity in the index and in the argument), `lt_ack_right` ($n<A_m(n)$) and `add_add_one_le_ack` ($m+n+1\le A_m(n)$).

**Two tools.** `eight_mul_two_pow_le_ack_add_three` (archive `w717458`, lines 14–18; reading [lines 19–23](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L19-L23)) says $8\cdot2^x\le A_m(x)+3$ for $m\ge3$. Monotonicity in the index gives $A_3(x)\le A_m(x)$, `ack_three` with `pow_add` rewrites $A_3(x)$ as $2^x\cdot2^3-3$, and `omega` finishes. The proof supplies $0<2^x$, which ensures that subtracting $3$ from $8\cdot2^x$ in $\mathbb N$ leaves the ordinary difference. So every $A_m$ with $m\ge3$ grows at least exponentially. `iterate_ack_le_ack_succ` (archive `w120644`, lines 7–12; reading [lines 12–17](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L12-L17)) says $A_m^{[n]}(b)\le A_{m+1}(n+b)$, by induction on $n$. For $n=0$ it is $b<A_{m+1}(b)$. For the step, `Nat.add_right_comm` and `ack_succ_succ` rewrite $A_{m+1}(n+1+b)$ as $A_m(A_{m+1}(n+b))$, and $A_m$ is monotone, so the induction hypothesis applies inside.

**The tower is `Good`.** `tower_cubic_is_growth_function` (archive `w990433`, lines 72–79; reading [lines 77–84](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L77-L84)) proves `Good fun g => expTower h (c * (g + 1) ^ 3)` whenever $0<h$ and $4\le c$. `Good` has two parts (§1.3). Monotonicity is `tower_monotone4` (archive `w834081`, lines 62–65; reading [lines 67–70](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L67-L70)), an induction on the height in which each step is monotonicity of $x\mapsto2^x$, applied to $c(a+1)^3\le c(b+1)^3$. The lower bound $(b+2)^{b+2}\le T_h(c(b+1)^3)$ is where $0<h$ is used. Writing $h=h'+1$, the `calc` block at archive lines 77–79 ([reading lines 82–84](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L82-L84)) is

$$
(b+2)^{b+2}\le\bigl(2^{b+2}\bigr)^{b+2}=2^{(b+2)^2}\le2^{T_{h'}(c(b+1)^3)}=T_h\bigl(c(b+1)^3\bigr).
$$

The first step is $b+2<2^{b+2}$, and the last equality is the definition of `expTower`. The remaining inequality needs $(b+2)^2\le c(b+1)^3\le T_{h'}(c(b+1)^3)$. Its first half is `h₁` (archive lines 75–76, [reading lines 80–81](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L80-L81)): `nlinarith` proves the case $c=4$, where the difference $4(b+1)^3-(b+2)^2=4b^3+11b^2+8b$ is nonnegative, and $4\le c$ does the rest. Its second half is `le_tower`, $x\le T_h(x)$ for every height (archive `w742445`, lines 67–70; reading [lines 72–75](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L72-L75)). `arithmetic_tower_is_growth_function` (archive `w991991`, lines 103–105; reading [lines 108–110](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L108-L110)) unfolds `arithmeticTowerBound` and checks $0<5$ and $4\le10^8$ by `norm_num`. This is the `Good` fact that `closing_condition` passes four times.

**The tower lies below five iterates of $A_4$.** `tower_cubic_le_five_iterates` (archive `w944812`, lines 81–101; reading [lines 86–106](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L86-L106)) is stated for an abstract function $A$ that is monotone, satisfies $8\cdot2^x\le A(x)+3$, and dominates the height $h$ tower in the form $T_h(y)\le A(h+y)$. For $h\le5$ and $c\le2^{27}$ it concludes $T_h(c(g+1)^3)\le A^{[5]}(g)$. The five applications of $A$ are spent as follows.

- `lin` (archive lines 84–87, [reading lines 89–92](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L89-L92)): $8x+5\le A(x)$, from the exponential hypothesis and $x<2^x$.
- Two applications reach the exponent. First $c(g+1)^3\le2^{27}\cdot(2^{g+1})^3=2^{27+3(g+1)}$ (`h₁`, archive lines 88–90, [reading lines 93–95](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L93-L95)). Then `lin` at $g$ and at $A(g)$ gives $A(A(g))\ge64g+45$, which is at least $27+3(g+1)$ (`h₂`, archive lines 91–94, [reading lines 96–99](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L96-L99)).
- The third and fourth absorb the power of two and the height. With $P=2^{A(A(g))}$, the exponential hypothesis gives $8P\le A^{[3]}(g)+3$ and `lin` gives $8A^{[3]}(g)+5\le A^{[4]}(g)$, so $h+c(g+1)^3\le5+P\le A^{[4]}(g)$. These are the four `have` lines at archive lines 95–98 and the closing `omega` at archive line 101 ([reading lines 100–106](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L100-L106)).
- The fifth is the tower hypothesis followed by monotonicity: $T_h(c(g+1)^3)\le A(h+c(g+1)^3)\le A(A^{[4]}(g))$ (archive line 99, [reading line 104](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L104-L104)).

`arithmetic_tower_le_ack_four_iterate` (archive `w902838`, lines 107–109; reading [lines 112–115](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L112-L115)) applies this with $A=A_4$, $h=5$ and $c=10^8$. The five hypotheses are discharged by `ack_mono_right 4`, the exponential bound at $m=4$, `tower_le_ack_four 5`, $5\le5$, and $10^8\le2^{27}=134{,}217{,}728$ by `norm_num`. The tower hypothesis `tower_le_ack_four` (archive `w956406`, lines 51–60; reading [lines 56–65](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L56-L65)), $T_h(y)\le A_4(h+y)$, has two steps. An induction on $h$ shows $T_h(y)\le A_3^{[h]}(y)$: if $t=T_h(y)\le s=A_3^{[h]}(y)$, then $2^t\le8\cdot2^t-3\le A_3(t)\le A_3(s)$. Then `iterate_ack_le_ack_succ 3 h y` bounds $A_3^{[h]}(y)$ by $A_4(h+y)$. Together these give item 1 of the summary, $D\le A_4^{[5]}$.

**Each jump costs one index.** `jump_le_iterate_ack_succ` (archive `w258389`, lines 20–42; reading [lines 25–47](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L25-L47)) shows that if $m\ge4$ and $G(b)\le A_m^{[5]}(b)$ for every $b$, then `jump2 G b ≤ (ack (m + 1))^[5] b`. The argument is the one written out for the project-08 copy under “One jump” above, and the same landmarks appear here. `iter` is $G^{[n]}(b)\le A_{m+1}(5n+b)$ (archive lines 22–25, [reading lines 27–30](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L27-L30)). `h₂` is $5\cdot99+b\le A_{m+1}^{[2]}(b)$ (archive lines 28–33, [reading lines 33–38](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L33-L38)); it uses $b+6\le A_{m+1}(b)$ from `add_add_one_le_ack`, the step that needs the full hypothesis $m\ge4$, and $512\cdot2^b\le A_{m+1}(b+6)+3$. `generalize` then names $M=A_{m+1}^{[3]}(b)$, and the final `omega` checks $5n+b\le6M\le A_{m+1}(M)$ for $n=G^{[99]}(b)\le M$ (archive lines 37–42, [reading lines 42–47](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L42-L47)). `iterate_jump_le_iterate_ack` (archive `w069405`, lines 44–49; reading [lines 49–54](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L49-L54)) is the induction on the number of jumps: if $G\le A_4^{[5]}$, then `jump2^[i] G b ≤ (ack (4 + i))^[5] b`. This is item 2 of the summary.

**From $(k,i)$ to an index.** `iterated_lift_jump_to_ack` (archive `w540511`, lines 111–116; reading [lines 117–124](../Edition/P/Arithmetic/A/AckermannBoundsForIteratedGrowth.lean#L117-L124)) assumes `Good G` and $G\le A_4^{[5]}$, takes any $k$ and $i$, and sets $m=4+(k+i)+1$. It proves `IteratedLift k (jump2^[i] G) fun g => ack m (g + 5)`. By the definition in §1.3 this has two components. `Good (jump2^[i] G)` is `h.jump_iterate_step_bounded i`, an induction from the fact that a jump of a `Good` function is `Good` (archive `P.M35996` lines 79–82, `w812168`; reading [lines 84–87](../Edition/P/Vojta/G/GrowthIterationAndJumpClosure.lean#L84-L87)). For the bound, `Function.iterate_add_apply` read from right to left merges `jump2^[k] (jump2^[i] G)` into `jump2^[k + i] G`, and then

$$
\mathrm{jump2}^{[k+i]}G\,(b)\le A_{4+(k+i)}^{[5]}(b)\le A_{4+(k+i)+1}(5+b)
$$

by `iterate_jump_le_iterate_ack` and `iterate_ack_le_ack_succ`; `Nat.add_comm 5 b` turns $5+b$ into the $b+5$ of the statement. So the index is $4$ for the tower, one for each jump, and one more for collapsing the five iterates, and the shift by $5$ is the number of iterates collapsed. In `closing_condition` (archive `P.M92690` lines 42–44, reading [lines 47–49](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L47-L49)) the hypothesis `hm` is closed by `rfl` three times:

- $(k,i)=(1,1)$ gives $4+2+1=7$, for `hA`;
- $(k,i)=(5,1)$ gives $4+6+1=11$, for `hB` and hence the count;
- $(k,i)=(0+1,6)$ gives $4+7+1=12$, for `hC`.

The split between the three estimates now has a numerical explanation. Each jump raises the index by one. Collapsing the last five iterates raises it once more and shifts the argument by five.

## Proof chain 2 · Project-08 model: `P.M25770` → `P.M46015` → `P.M33361` → `P.M84528` → `P.M69241`

Archive project-08 ranges in this section, unless a reading-edition range is linked. The chain, read bottom-up, is:

```text
public Model
  ↑  entry adapter (§2.1)
ManyPointsGiveBoundedModel ack18        -- P.M25770 w856920
  ↑  many_points_model_of_input + comparison (§2.3, P.M46015 w324932)
BoundedModelOfManyPoints ack18          -- P.M33361 w915614
  ↑  pipeline .1 + IteratedLift 5 + lifted fibre (§2.4–2.5)
QuantitativeIntegralAndThueBounds       -- P.M78596 w602133, proved in P.M84528 w671944
  ↑  ModelHeightBounds antecedent (§3, P.M69241 w831048)
```

### 2.1 Public `Model`, definitional equalities and the five-field model equivalence

The public statement is `Model := UniformModel strongBound`, where `strongBound g := ack 18 (g + 5)` ([Statements line 47](../Edition/Statements/UniformMordellCountSharp.lean#L47) and [lines 110–111](../Edition/Statements/UniformMordellCountSharp.lean#L110-L111), [lines 101–103 for `UniformModel`](../Edition/Statements/UniformMordellCountSharp.lean#L101-L103)). Unfolded, for `2 ≤ C.genus` and the **strict** inequality `strongBound C.genus < ENat.card C.Point`, it asks for `P : F[X][X]`, `t y : C.field` with `IsModel P t y`, `DegreeLe P (strongBound C.genus)`, and `height P ≤ strongBound (C.genus + finrank ℚ F) * (1 + log |discr F|)`. The three predicates are: `IsModel`, the five fields `transcendental`, `adjoin_eq`, `root`, `natDegree_pos`, `natDegree_eq` ([lines 28–33](../Edition/Statements/UniformMordellCountSharp.lean#L28-L33)); `DegreeLe G n := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n` (line 35); and `height`, the sum over coefficients of `absoluteLogHeight := logHeight₁ x / finrank ℚ F` ([line 15](../Edition/Statements/UniformMordellCountSharp.lean#L15), [lines 38–39](../Edition/Statements/UniformMordellCountSharp.lean#L38-L39)). Note the asymmetry that later sections must preserve: the *threshold* and the *degree bound* use `G C.genus` only, while the *height bound* uses `G (C.genus + d)`.

The project-08 adapter in [UniformMordellCountSharpM](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L73-L78) proves, by `⟨rfl, rfl, rfl, rfl⟩`, that the public `absoluteLogHeight`, `DegreeLe`, `height` and `strongBound` are *equal* (not merely equivalent) to the imported `importedAbsoluteLogHeight` (`StatementData.ht`), `importedModelDegreeLe` (`DegreeLe2`), `importedModelHeight` (`height2`) and `importedStrongBound` (`manyPointsModelConstant`). The renamed imports are fixed at [lines 25–32 of the same file](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L25-L32). `manyPointsModelConstant g := ack 18 (g + 5)` is the reading definition in `P.M33361` ([ExplicitUniformCurveAndPointBounds line 14](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L14-L14)), so `strongBound` and it have the same defining body; the adapter nevertheless records the equality as a rewrite step because the names live in different namespaces.

Curve conversion is as in §1.1: `smoothCurveDefinitionsAgree` is `⟨rfl, rfl, rfl⟩` for `formsOn`/`constants`/`localRing` ([lines 44–48](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L44-L48)); `toImportedCurve`/`fromImportedCurve` reuse `X hom smooth proper integral` ([lines 52–56](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L52-L56)); `inverse` gives both round trips and `(toImportedCurve C).genus2 = C.genus` by `rfl` ([lines 60–63](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L60-L63)); and `points` transports `UniformPoints G` for arbitrary `G` ([lines 67–69](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L67-L69)). For models, `isModelIff` is `⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩` ([lines 82–84](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L82-L84)): the imported `importedIsModel` has the identical five fields in the identical order ([CurvePointCountingCorollaries lines 33–38](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L33-L38)), with `DegreeLe2` at [line 40](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L40-L40) and `height2` (sum of `StatementData.ht` over coefficients) at [lines 43–44](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L43-L44) matching the public formulas above. The iff `model` then eliminates `⟨P, t, y, c⟩`, converts the curve, and rebuilds with `(isModelIff P t y).mp c.1` resp. `.mpr c.1`, keeping `c.2` — the conjunction `DegreeLe … ∧ height … ≤ …` — verbatim ([entry-point lines 88–95](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L88-L95)). Finally `uniformModelStatementIff` unfolds `Model`, rewrites `strongBound` by `modelBoundDefinitionsAgree.2.2.2`, and closes by `model _`; `proveUniformMordellModel` is `.mpr importedUniformModelTheorem` ([lines 97–105](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L97-L105)). The adapter proves the equivalences. The final theorem applies the imported proof `importedUniformModelTheorem`.

### 2.2 `P.M25770`: two applications, and a namespace trap

Archive project-08 `P.M25770` is eleven lines; its two theorems are lines 7 and 9:

```lean
theorem w137155 : w190998 w565234 := w424218 w395860 w540378
theorem w856920 : w396448 w451595 := w324932 w395860 w915614
```

Reading names: `importedUniformModelTheorem` in [ImportedPointAndModelBounds lines 13–15](../Edition/P/Curves/I/ImportedPointAndModelBounds.lean#L13-L15) (and the count analogue at line 13): `many_points_model_of_input curveFieldComparison curve_model_height_bound_ack_eighteen`. Read the identifiers through the opens. `open w839823` (line 5) puts `P.M33361`’s namespace in scope, so the count line’s `w540378` is `P.M33361`’s `w540378 : w101778 w565234` (archive `P.M33361` line 70; reading `point_bound_sixteen_jumps`, [ExplicitUniformCurveAndPointBounds line 76](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L76-L76)) — **not** project-03 `P.M92690`’s `w540378 : w101778 fun g => ack 11 (g + 5)` from §1.4. The same original identifier denotes different theorems in different namespaces/projects; the guide’s earlier `P.M92690 46` is the project-03 one. On the model line, `w451595` is `manyPointsModelConstant`, `w396448` is the curve-side model predicate defined in `P.M46015`, `w324932` is its transport theorem, `w395860` is the comparison package of §1.2, and `w915614` is `P.M33361`’s `BoundedModelOfManyPoints w451595` (archive line 41).

### 2.3 `P.M46015`: every hypothesis transfer, with no bound weakened

The target predicate is defined at archive `P.M46015` lines 7–9, reading [`ManyPointsGiveBoundedModel` lines 13–15](../Edition/P/Curves/C/CurveBoundsViaFunctionFields.lean#L13-L15): for imported `C : SmoothCurveData F`, under `2 ≤ C.genus2` and `G C.genus2 < ENat.card C.RationalPoint2`, there exist `P : F[X][X]` and `t y : C.field` with `importedIsModel P t y ∧ DegreeLe2 P (G C.genus2) ∧ height2 P ≤ G (C.genus2 + finrank ℚ F) * (1 + log |discr F|)`. This is word-for-word the public `UniformModel` after the §2.1 identifications, with `C.field` unchanged (no field conversion occurs anywhere in this chain).

The comparison extraction is `w731238.w265778` (archive lines 11–14), reading [`genus_and_point_count_of_field_comparison` lines 17–20](../Edition/P/Curves/C/CurveBoundsViaFunctionFields.lean#L17-L20): given `(w : CurveFunctionFieldComparison)`, return `⟨IsCurveFunctionField F C.field, C.genus2 = genus2 F C.field, ENat.card C.RationalPoint2 = (points2 F C.field).encard⟩` by `obtain ⟨h, hSubEq, -, e, -⟩ := w F C` and the same `congrArg finrank` / `ENat.card_congr` pair as §1.2. Here, unlike project-03’s application of the constant `w395860`, the package `w` is an explicit argument; `P.M25770` supplies it. The Riemann–Roch component and the pointwise clause for `e` are again discarded — they are not needed to transport counts or models.

The model transport itself, `w324932` (archive lines 21–24), reading [`many_points_model_of_input` lines 27–30](../Edition/P/Curves/C/CurveBoundsViaFunctionFields.lean#L27-L30), is:

```lean
fun F _ _ C two many => by
  obtain ⟨saturated_of_lift_base, gen, card⟩ := w.genus_and_point_count_of_field_comparison C
  rw [gen] at two many ⊢
  exact h F _ saturated_of_lift_base two (card ▸ many)
```

Step by step: (i) `gen : C.genus2 = genus2 F C.field` rewrites the genus hypothesis `two`, the strict threshold `many : G C.genus2 < ENat.card …`, and the goal’s two genus occurrences (the degree argument `G C.genus2` and the height argument `G (C.genus2 + d)`) to function-field genus. (ii) `card ▸ many` rewrites the cardinal in `many` along `ENat.card C.RationalPoint2 = (points2 F C.field).encard`, turning the public-style strict inequality into the `(points2 …).encard` inequality that the hypothesis `h` expects. (iii) `h F _ saturated_of_lift_base two (card ▸ many)` applies `h : BoundedModelOfManyPoints G` — archive `P.M78596` lines 14–17, reading [lines 20–23](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L20-L23), whose statement is exactly “`IsCurveFunctionField` + `2 ≤ genus2` + strict `G genus2 < encard points2` ⇒ `∃ P t y`, model, `DegreeLe2 P (G genus2)`, `height2 P ≤ G (genus2 + d) * (1 + log |discr|)`” — and the result is definitionally the rewritten goal. No growth function changes, no degree or height bound is weakened, and `d`/`L` enter only where they already were in `h`’s statement. The parallel count transport `w424218` (archive lines 16–19, reading [lines 22–25](../Edition/P/Curves/C/CurveBoundsViaFunctionFields.lean#L22-L25)) is the same three steps with `two` only.

### 2.4 `P.M33361`: `BoundedModelOfManyPoints` at `ack 18`, via `.1` of the pipeline

Archive `P.M33361` lines 35–41, reading [lines 41–47](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L41-L47):

```lean
theorem w806237 : v383889 5 w593288 w451595 := w506851.w067410 w992591 (by norm_num)
theorem w856445 {G B : ℕ → ℕ} (h : v383889 5 G B) (fibre : w054166 G) : w669514 B :=
  (w897473.w671944 _ _ h).1 fibre
theorem w915614 : w669514 w451595 := w856445 w806237 w536695
```

- `w806237` (`iterated_lift_five_ack_eighteen`, reading line 41) is `IteratedLift 5 liftedVojtaBound manyPointsModelConstant`. The source `w593288` is the reading `liftedVojtaBound := jump2 importedVojtaConst` ([ComputableLiftedVojtaBound line 13](../Edition/P/Consequences/C/ComputableLiftedVojtaBound.lean#L13-L13)); the proof `w506851.w067410` (archive `P.M51103` lines 47–49) proves a `k`-fold lift from that source to any `B = fun g => ack m (g + 5)` with `m = 4 + (k + 8) + 1`. Here `k = 5`, and `w992591` is the `rfl`-lemma `w451595 = fun g => ack 18 (g + 5)` (archive line 12, reading [line 18](../Edition/P/Arithmetic/E/ExplicitUniformCurveAndPointBounds.lean#L18-L18)), so `(by norm_num)` discharges `18 = 4 + (5 + 8) + 1`. The Ackermann arithmetic inside `w067410` is the index-18 calculation already summarised in “Where index 18 comes from” above; its transfer role here is only the displayed `IteratedLift 5`.
- `w856445` (`curve_model_height_bound_of_lift`) is a one-line projection: `(w671944 _ _ h).1 fibre`, where `w671944` is the curves pipeline of §2.5 and `.1` selects its first component, “unrestricted height bound at `G` ⇒ bounded model at `B`”. The second component (count/affine, used in §1.4) is discarded in this branch — the same pipeline theorem feeds both conclusions through different projections.
- The fibre argument `w536695` is reading `lifted_vojta_height_bound : UnrestrictedDenseHeightBound liftedVojtaBound` ([lines 27–35](../Edition/P/Consequences/C/ComputableLiftedVojtaBound.lean#L27-L35)). Its proof is the [project-08 version of `P.M02883`](../Edition/P/Consequences/H/HeightBoundLiftImplicationsPart2.lean#L18-L20), taking its **first** component: `IteratedLift 1 importedVojtaConst liftedVojtaBound` is `⟨imported_vojta_const_is_growth, fun b => by rw [Function.iterate_one]; exact le_of_eq rfl⟩` because `liftedVojtaBound` is definitionally one `jump2`; the frames hypothesis `TangentMinorHeightBound importedVojtaConst (fun g d => importedVojtaConst (g + d))` is `vojta_base_height_bound` after unfolding `growthValue`; and the conclusion is `(height_bound_implications_of_lift hUnitCase2).1 frames`. So the model branch passes through one `jump2` from the imported Vojta constant, with error `G (g + d) * (1 + L)` and side condition `True` (reading [DenseRelativeHeightReductions line 46](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L46-L46)) — the unrestricted regime, in contrast to §1.3’s `d ≤ g` regime. That is exactly why the model threshold may be taken independent of `d` at the pipeline stage: §3 shows where this is spent.

### 2.5 `P.M78596` is a definition; its proof is `P.M84528`, and `P.M69241` is one named antecedent

Archive `P.M78596` lines 30–31 define `w602133` and contain no proof of it; the file is definitions only (among its definitions are `w101778`, `w669514`, `w174758`, used above). Reading [lines 37–39](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L37-L39) restates it as `QuantitativeIntegralAndThueBounds`. The proof is archive project-08 `P.M84528` line 138, `theorem w671944 : w602133`, reading [`quantitative_bounds_of_pipeline` lines 144–145](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L144-L145). That proof is a long sequence of named `have`s and a final assembly. The node that matters here is archive line 190, reading [`hKappaAux14 : ModelHeightBounds := assemble_model_height_bounds` at line 196](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L196-L196): `assemble_model_height_bounds` is `P.M69241`’s `w831048` (§3), whose type `ModelHeightBounds` is the implication ending in `BoundedModelOfManyPoints G'` ([CurvesProofDependencyStatements lines 68–69](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L68-L69)). Neighbouring named inputs include the large-height and small-point place assemblies at [lines 195 and 201](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L195-L201), which supply the two arithmetic estimates that `P.M69241` takes as hypotheses `hL`/`hK` (§3.3–3.4).

The close of the proof is three lines, reading [lines 290–292](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L290-L292):

```lean
have h := assemble_curve_reductions
unfold QuantitativeIntegralAndThueAssembly at h
apply h <;> assumption
```

`QuantitativeIntegralAndThueAssembly` is a long implication whose final segment reads `… → ModelHeightBounds → ExplicitCurvePointBoundReduction → UniformCountAssembly → QuantitativeIntegralAndThueBounds` ([QuantitativeIntegralAndThueAssembly lines 34–36](../Edition/P/Consequences/Q/QuantitativeIntegralAndThueAssembly.lean#L34-L36)), and `assemble_curve_reductions` is a proved theorem of that implication type ([CurveBoundMonotonicityAndAssembly line 215](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L215-L215)). `quantitative_bounds_of_pipeline` introduces 117 local `have` bindings at the outer level before the final `h` (growth closure, two-chart integral basis, trace-dual bounds, the place assemblies, `ModelHeightBounds`, …), unfolds the assembly specification, and discharges its 50 antecedents by `assumption`. Several local results themselves combine earlier inputs — e.g. the integral-basis and trace-dual inputs at [lines 146–149](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L146-L149). The assembly introduces no new axioms. What remains genuinely conditional is inside the collected nodes themselves, and §3 opens the one that produces the model: `P.M69241` proves `ModelHeightBounds` *from* its five hypotheses, so its output is exactly as unconditional as those inputs are in the pipeline.

Summary of proved vs. imported in this chain. Proved locally: the entry adapter (§2.1), both transports in `P.M46015` (§2.3), the `.1` projection in `P.M33361` (§2.4), and the two applications in `P.M25770` (§2.2). Definition-only: `P.M78596`, the predicates in `P.M46015`/`P.M33361`, and `P.M69241`’s specification type. Wired theorems applied, not proved at the site: `curveFieldComparison`, `w067410`’s lift to `ack 18`, `lifted_vojta_height_bound`, `quantitative_bounds_of_pipeline` with its `assemble_curve_reductions` close, and — next section — `assemble_model_height_bounds` itself.

## Proof chain 3 · Inside `P.M69241`: near-minimal height, the two `P.M25834` estimates, and why both the point cutoff and the degree bound depend on genus alone

Archive project-08 ranges below (the project-03 restored copies of `P.M69241` and `P.M25834` are textually identical, checked by diff). Reading ranges are linked. In this section `a := G n` and `b := G (n + 2a)` are local abbreviations for readability, not Lean names; `hP` is `height2 P` for the near-minimal model `P` selected in §3.2, and `Λ := a * (1 + hP + e₁)` is the height budget called `w940399`/`heightBudget` in the proof.

### 3.1 The two arithmetic inputs are definitions in `P.M25834`, evaluated at places by `residueValue`

Evaluation at a place is defined once, at archive `P.M25834` line 17, reading [`residueValue` line 24](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L24-L24):

```lean
def residueValue (O : points2 F K) (f : K) : F :=
  if h : f ∈ O.1 then (O.2.2 f h).choose else 0
```

Here `O.2.2` is the second component of `points2`, `∀ y ∈ O, ∃ c : F, O.valuation (y − algebraMap F K c) < 1` (§1.2), so `.choose` picks a residue representative in `F`. If `f ∉ O` — a pole at that valuation ring — the value in `F` is defined to be `0`, so `ht (residueValue O f)` is the height of that conventional value, never an infinite quantity. Every height of an evaluation below is `ht (residueValue O t)` or `ht (residueValue O y)`.

The degree bound that resets every model in this argument is archive line 65, reading [`modelDegreeBound` line 74](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L74-L74): `modelDegreeBound g := 12 * g ^ 3`. In `P.M69241` the proof sets `n := modelDegreeBound (genus2 F K)` (archive line 139, reading line 144), and the private lemma `twelve_mul_cube_le_growth` (archive lines 81–86, reading [lines 86–91](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L86-L91)) shows `n ≤ G g` for `2 ≤ g`, via `12 g ^ 3 ≤ (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) ≤ G g`, the last step being the `Good G` lower bound. This one inequality — degree bound controlled by `G` at the genus alone — is the seed of every genus-only threshold below.

The first estimate, archive `P.M25834` lines 164–168, reading [`LargeHeightPointCountBound` lines 179–183](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L179-L183), says: for any `N`, `Q`, `err` with `DenseRelativeHeightBound N Q err`, any `F K P t y g g'` with `IsCurveFunctionField`, `2 ≤ genus2`, `importedIsModel P t y`, `DegreeLe2 P g`, `G g ≤ g'` and `Q g' d`,

```text
{O | G g * (1 + height2 P + max 0 (err g' d (log |discr F|))) < ht (residueValue O t) + ht (residueValue O y)}.encard ≤ G (g + N g').
```

Call the set on the left `Bad`. Note three things: the `max 0 (err …)` truncation inside the threshold; `Q g' d` restricts applicability, while the count `G (g + N g')` has no explicit `height2 P`, `err` or `d` argument; and that with `Q := fun _ _ => True` the hypothesis `Q g' d` is `trivial` for every `d`.

The second estimate, archive lines 170–176, reading [`SmallModelAndPointExistence` lines 185–191](../Edition/P/Consequences/C/CurveModelHeightAndPointConditions.lean#L185-L191), says: under the same `DenseRelativeHeightBound N Q err`, for `P t y g k g' H E T` with `IsCurveFunctionField`, `2 ≤ genus2`, model, `DegreeLe2 P g`, `height2 P ≤ H`, `∀ O ∈ T, ht (residueValue O t) ≤ H`, `G (g + k) ≤ g'`, `Q g' d`, `G (g + k + N g') < T.encard`, and

```text
H / (k + 1) + G g * max 0 (err g' d (log |discr F|)) + G (g + k) ≤ E,
```

there is a new model `(∃ P' t' y', importedIsModel P' t' y' ∧ DegreeLe2 P' (modelDegreeBound genus) ∧ height2 P' ≤ E)` **and** a place `O ∈ T` with `ht (residueValue O t) + ht (residueValue O y) ≤ G g * height2 P + E`. Two features matter. First, `E` is a hypothesised ceiling: a caller may instantiate `E` as the left-hand expression itself and close that hypothesis by `le_rfl`. Second, the new model’s degree is reset to `modelDegreeBound` of the genus — i.e. to `n` — whatever `g, k, g'` were. `P.M69241` uses only the first conjunct and discards the place with `-`.

Both are `Prop`-valued definitions in `P.M25834`; no proof terms occur there. In `P.M69241` they enter as hypotheses `hL` and `hK` of `ModelHeightBounds` (§3.3). The full pipeline obtains them from the place assemblies of §2.5. The local theorem also requires an initial model, a lift and the unrestricted dense-height estimate.

### 3.2 `exists_model_height_near_inf` (archive lines 19–39): well-ordering the natural-number height bounds

The private statement (archive lines 19–23, reading [lines 24–28](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L24-L28)) is: if there exists one model of degree `≤ n` in `K`, then there exists one, still of degree `≤ n`, whose height satisfies, for every competing model `P'` of degree `≤ n` in the same `K`,

```text
height2 P ≤ max 0 (height2 P' + 1).
```

Proof, step by step (archive lines 24–39, reading [lines 29–44](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L29-L44)):

1. **An integer bound exists.** From the given model, `exists_nat_ge (height2 P)` supplies `k : ℕ` with `height2 P ≤ (k : ℝ)`, so `hP : ∃ k : ℕ, ∃ P t y, model ∧ DegreeLe2 P n ∧ height2 P ≤ k` holds (lines 25–29).
2. **Take the least such integer.** `obtain ⟨P, t, y, hm, hd, hk⟩ := Nat.find_spec hP` (line 30) gives a model whose height is at most `(Nat.find hP : ℝ)`. `Nat.find` is well-ordering on `ℕ`: `Nat.find hP` is the *least* natural number for which a degree-`≤ n` model of height `≤ k` exists. This is the whole selection principle — the proof needs no minimum for the real heights themselves, only well-ordering of their natural-number ceilings.
3. **Case `Nat.find hP = 0`.** Then `hk` gives `height2 P ≤ 0` after `Nat.cast_zero`, and `le_max_of_le_left hk` closes `height2 P ≤ max 0 (height2 P' + 1)` (lines 32–34). This case is why the conclusion carries `max 0 (…)` rather than a bare `height2 P' + 1` with a sign hypothesis.
4. **Case `Nat.find hP > 0`.** `Nat.find_min hP (show Nat.find hP − 1 < Nat.find hP by omega)` says no degree-`≤ n` model has height `≤ ((Nat.find hP − 1 : ℕ) : ℝ)`; applied to `P'` this gives `¬ height2 P' ≤ ((Nat.find hP − 1 : ℕ) : ℝ)`. Rewriting the cast subtraction (`Nat.cast_sub`, `1 ≤ Nat.find hP`) and `not_le` yields `(Nat.find hP : ℝ) − 1 < height2 P'`; with `hk : height2 P ≤ (Nat.find hP : ℝ)`, `linarith` gives `height2 P ≤ height2 P' + 1 ≤ max 0 (height2 P' + 1)` via `le_max_of_le_right` (lines 35–39).

When `Nat.find hP > 0`, the `+1` comes from rounding. A competitor is excluded at or below the integer `Nat.find hP − 1`, while the selected model may have height up to the integer `Nat.find hP`. At the use site in the main proof this is converted to the cleaner `height2 P ≤ height2 P' + 1` (archive lines 185–186, reading [lines 190–191](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L190-L191)) by transitivity through `max_le`: `max 0 (height2 P' + 1) ≤ height2 P' + 1` because `0 ≤ height2 P' + 1` (`linarith` from the private `height_nonneg17` at archive lines 15–17, applied at archive line 184, [declaration at reading lines 20–22](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L20-L22), [application at reading line 189](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L189)) and equality in the second component. Note what the selection does **not** give: any a-priori bound on `hP` itself. The starting model from `HasGaussianFiltrationModel` (§3.3) has degree `≤ n` and some finite height; near-minimality is a comparison property, used only at the end to eliminate `hP` (§3.6).

### 3.3 Main theorem setup (archive lines 132–148): hypotheses, near-minimal start, and the first estimate instantiated

`w831048 : w981062` (archive lines 132–133, reading [`assemble_model_height_bounds` lines 137–138](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L137-L138)) proves `ModelHeightBounds`, defined as `HasGaussianFiltrationModel modelDegreeBound → ∀ G G', Lift G G' → LargeHeightPointCountBound G → SmallModelAndPointExistence G → UnrestrictedDenseHeightBound G → BoundedModelOfManyPoints G'` ([CurvesProofDependencyStatements lines 68–69](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L68-L69)). `Lift G G'` unfolds to `Good G ∧ ∀ b, G^[99] b ≤ G' b` ([EffectiveGrowthAndPolynomialPredicates line 19](../Edition/P/Vojta/E/EffectiveGrowthAndPolynomialPredicates.lean#L19)), destructured as `⟨hG, hGG'⟩`. `HasGaussianFiltrationModel n` is the reading name for a model-existence condition over a characteristic-zero base field. It supplies, for a curve function field of genus `≥ 2`, *some* model of degree `≤ n genus` with no height control ([CurveSpecializationAndHeightReductions lines 112–113](../Edition/P/Consequences/C/CurveSpecializationAndHeightReductions.lean#L112-L113)).

The intro pattern (archive line 133) names, in order: the initial model hypothesis `hInitialBound`, `G G'`, `hLift`, `hL` (large-height estimate), `hK` (small-model estimate), `hF` (unrestricted dense bound), then `F`, its instances, `K`, its instances, `hReduction : IsCurveFunctionField F K`, `hg2 : 2 ≤ genus2 F K`, and `hN : G' genus < (points2 F K).encard` — the many-points hypothesis of the goal `BoundedModelOfManyPoints G'`. Then (archive lines 136–137, reading [lines 141–142](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L141-L142)): obtain an initial model `P₁` from `hInitialBound F K hReduction hg2`, and apply `exists_model_height_near_inf` to get `P, t, y` with the near-minimal property, which is retained as `hModelAux`/`w159613` for §3.6. The proof then sets (archive lines 139–146, reading [lines 144–151](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L144-L151)):

```text
n = 12g³,  d = finrank ℚ F,  L = log |discr F|,
e₁ = max 0 ((G (G n + d) : ℝ) * (1 + L)) = max 0 ((G (a + d) : ℝ) * (1 + L)),
Λ = (G n : ℝ) * (1 + height2 P + e₁) = a * (1 + hP + e₁),
T = {O : points2 F K | ht (residueValue O t) ≤ Λ}.
```

Here `e₁` depends on `F` through both `d` and `L`, and `hP` is the height of the selected model for this `F, K`; `a = G n` depends only on the genus `g` (through `n = 12g³`). The first estimate is instantiated (archive lines 143–144, reading [lines 148–149](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L148-L149)) as `hL G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (G n) hReduction hg2 hm hdP le_rfl trivial`. Reading off §3.1: `N := G`, `Q := True`, `err g d L := G (g + d) * (1 + L)`, dense-bound hypothesis `hF` (which is definitionally that `DenseRelativeHeightBound`), `g := n`, `g' := G n = a`; the side hypotheses are `le_rfl : G n ≤ G n` and `trivial`. The conclusion is `Bad.encard ≤ G (n + G (G n))`, i.e. `Bad.encard ≤ G (n + G a)`, where now `Bad`’s threshold is `a * (1 + hP + max 0 (err a d L))` and `err a d L = (G (a + d) : ℝ) * (1 + L)`, so the threshold is exactly `Λ` by the definition of `e₁`. **The bound `G (n + G a)` is genus-only although the set `Bad` is cut out by the `F`-dependent number `Λ`.** That separation is the mechanism of the whole proof.

### 3.4 Many points force `T` large (archive lines 147–175): a genus-only cutoff

First the counting bound (archive lines 147–148, reading [lines 152–153](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L152-L153)): `G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G' genus`, proved as `(nested_growth_sum_le_iterate hG (twelve_mul_cube_le_growth hG hg2)).trans (hGG' _)`. In `a, b` notation the two summands are `G (n + G a)` and `G (n + 2a + G b)`. The private lemma (reading [lines 93–94](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L93-L94)) bounds their sum by `G^[99] b₀` for any `b₀` with `n ≤ G b₀`; here `b₀ := genus` via `twelve_mul_cube_le_growth`, and `hGG'` converts `G^[99] genus ≤ G' genus`. Every argument occurring — `n = 12g³`, `a = G n`, `b = G (n + 2a)`, `G a`, `G b` — is built from the genus by iterated application of `G`; `d`, `L`, `hP` and `Λ` do not occur.

Then `hGrowthLtEncard` (archive lines 149–175, reading [lines 154–180](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L154-L180)) proves `((G (n + 2a + G b) : ℕ) : ℕ∞) < T.encard` by contradiction. If `T.encard ≤ (G (n + 2a + G b) : ℕ∞)`, then every place lies in `T ∪ Bad`: for `O ∉ T`, `ht (residueValue O t) > Λ` by `not_le`, and `ht (residueValue O y) ≥ 0` by the private `ht_nonneg`, so `linarith` puts `O ∈ Bad` (lines 152–161). Hence `(points2 F K).encard = (univ).encard ≤ T.encard + Bad.encard ≤ G (n + 2a + G b) + G (n + G a) ≤ G' genus` as elements of `ℕ∞`, the last step by casting the sum bound above (`omega` only commutes the summands). This contradicts `hN : G' genus < (points2 F K).encard`. So more than `G' genus` places force more than `G (n + 2a + G b)` places with `ht (residueValue O t) ≤ Λ` — a statement whose numerical threshold is genus-only, about a set defined using `Λ`.

### 3.5 The second model (archive lines 176–186): the small-model estimate instantiated at `k = 2a`, `H = Λ`

Preliminaries (archive lines 176–180, reading [lines 181–185](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L181-L185)): `1 ≤ (G n : ℝ)` from `n < G n` (`Good`); `0 ≤ e₁` by `le_max_left`; and `height2 P ≤ Λ` by `nlinarith` after unfolding `Λ = a * (1 + hP + e₁)`, using `hP ≥ 0` and `e₁ ≥ 0`. This last fact is the `height2 P ≤ H` hypothesis of the second estimate with `H := Λ`.

The application (archive lines 181–183, reading [lines 186–188](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L186-L188)) is `hK G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (2 * G n) (G (n + 2 * G n)) Λ _ T …`. Instantiation against §3.1: `N := G`, `Q := True`, same `err`, `g := n`, `k := 2a`, `g' := b = G (n + 2a)`, `H := Λ`, `T` as above, and `E` left as an underscore to be inferred from the final `le_rfl`. The hypotheses check in order: curve field, genus `≥ 2`, model, `DegreeLe2 P n`, `height2 P ≤ Λ` (above), `∀ O ∈ T, ht (residueValue O t) ≤ Λ` (the definition of `T`, supplied as `fun O hO => hO`), `G (n + 2a) ≤ b` by `le_rfl`, `Q` by `trivial`, and `G (n + 2a + G b) < T.encard` — exactly `hGrowthLtEncard`. The final `le_rfl` forces

```text
E = Λ / (2a + 1) + a * max 0 (err b d L) + (b : ℝ)
  = Λ / (2a + 1) + a * max 0 ((G (b + d) : ℝ) * (1 + L)) + b.
```

The first conjunct of the conclusion gives `P', t', y'` with model, `DegreeLe2 P' n` (reset to `n`, not to `b`), and `height2 P' ≤ E`; the second conjunct (a place in `T` of controlled combined height) is discarded with `-`. Immediately, `height2 P ≤ height2 P' + 1` is obtained from near-minimality as in §3.2 (archive lines 184–186). Note where `d` and `L` have now entered the *height* side: inside `err b d L`. They have not entered any cardinal bound.

### 3.6 Eliminating `hP` (archive lines 187–214): degree by genus, height by `G' (g + d) * (1 + L)`

**Degree bound.** `n ≤ G' genus` (archive lines 187–189, reading [lines 192–194](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L192-L194)): `n ≤ G genus` (twelve lemma) `≤ G^[99] genus` (private iterate-monotonicity, reading [lines 59–61](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L59-L61), at `i = 1, j = 99`) `≤ G' genus` (`hGG'`). The `refine` at archive lines 194–195 upgrades `DegreeLe2 P' n` to `DegreeLe2 P' (G' genus)` componentwise by transitivity, and supplies the model and degree parts of the goal before the height calculation. Genus-only again: `n = 12g³` and `G^[99]` started at `g`.

**The controlling growth bound.** `hC`/`hGrowthExprBound` (archive lines 190–193, reading [lines 195–198](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L195-L198)): apply the private nested-bound lemma (statement at reading [lines 109–112](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L109-L112)),

```text
2 + G (G n + d) + 2 * (G n * G (G (n + 2 * G n) + d)) + 2 * G (n + 2 * G n) ≤ G^[99] b₀
```

with `b₀ := genus + d` this time. Its hypotheses are `n ≤ G (genus + d)` (twelve lemma composed with monotonicity `hG.1` along `genus ≤ genus + d`), `d ≤ genus + d` (`Nat.le_add_left`), and `2 ≤ genus + d` (`omega` from `hg2`). Composing with `hGG'` and casting to `ℝ` gives, in `a, b` notation,

```text
2 + G (a + d) + 2 * (a * G (b + d)) + 2 * b ≤ G' (genus + d).        (★)
```

This is the first place in the counting chain where the base point is `genus + d` rather than `genus`, and the proof marks it: `d` appears both as the base shift and inside the arguments `G n + d`, `G (n + 2Gn) + d`.

**Removing the `max 0`s and dividing `Λ`.** Two `max_eq_right (by positivity)` rewrites (archive lines 198–201, reading [lines 203–206](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L203-L206)) turn `e₁` into `(G (a + d) : ℝ) * (1 + L)` and the `max 0 (err b d L)` in `hh'` into `(G (b + d) : ℝ) * (1 + L)`. The fact `0 ≤ L` is recorded as `hFieldAux` (`w262360` at archive line 135), from the private lemma `log_abs_discr_nonneg19` (archive lines 41–47, reading [lines 46–52](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L46-L52)). Next, `Λ / (2a + 1) ≤ (1 + hP + e₁) / 2` (archive lines 202–205, reading [lines 207–210](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L207-L210)), by `div_le_div_iff₀`, unfolding `Λ = a * (1 + hP + e₁)`, `push_cast`, and `nlinarith` with `1 ≤ a`: algebraically this is `2a ≤ 2a + 1` times the nonnegative quantity `1 + hP + e₁`.

**Rearrangement.** `linarith` on `hh'`, the division bound, the `e₁` equality, and `hP ≤ height2 P' + 1` (archive lines 206–210, reading [lines 211–215](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L211-L215)) gives

```text
height2 P' ≤ 2 + (G (a + d) : ℝ) * (1 + L) + 2 * (a * ((G (b + d) : ℝ) * (1 + L))) + 2 * (b : ℝ).   (†)
```

The algebra is: `height2 P' ≤ (1 + hP + e₁)/2 + a * G (b + d) * (1 + L) + b`, and `hP ≤ height2 P' + 1` replaces `hP` by `height2 P' + 1`, leaving `height2 P'` on both sides with coefficient `1/2` on the right; doubling yields `(†)`. This is the only place `hP` is eliminated, and it costs exactly the factor `2` and the constant `2`. The `d, L` dependence in `(†)` is inherited verbatim from `e₁` and from `err b d L` — i.e. from the two instantiations, not from the elimination.

**Final comparison.** The closing `calc` (archive lines 211–214, reading [lines 216–219](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L216-L219)) bounds the right side of `(†)` by `(2 + G (a + d) + 2 * (a * G (b + d)) + 2 * b) * (1 + L)` via `nlinarith` with `mul_nonneg` facts against `0 ≤ L` — expanding the product multiplies every nonnegative summand by `1 + L ≥ 1`, and the two summands already containing `(1 + L)` match exactly — and then by `G' (genus + d) * (1 + L)` using `(★)` and `mul_le_mul_of_nonneg_right` with `0 ≤ 1 + L`. Since `d` was set to `finrank ℚ F` and `L` to `log |discr F|`, this is precisely the height bound in `BoundedModelOfManyPoints G'` (§2.3).

### 3.7 Why the separation holds — and what is proved where

| Quantity | Depends on | Reason in the proof |
|---|---|---|
| `n = 12g³`, `a = G n`, `b = G (n + 2a)` | `g` only | definitions from `n`, `G` |
| `Bad.encard ≤ G (n + G a)`, `T` lower bound `G (n + 2a + G b)`, sum `≤ G' g` | `g` only | §3.4: nested-sum lemma at base `g`; `G (g + N g')` in §3.1 mentions no `d, L, hP` |
| degree bound `G' g` | `g` only | twelve lemma + iterate monotonicity at base `g` (§3.6) |
| `Λ = a (1 + hP + e₁)`, `e₁ = max 0 (G (a + d) (1 + L))` | `g, d, L, hP` | definition of the budget in `hL`’s instantiation |
| `height2 P' ≤ G' (g + d) (1 + L)` | `g, d, L` | `e₁` and `err b d L` terms in `(†)`, plus `(★)` at base `g + d` |

The mechanism in one sentence: the large-height estimate gives a genus-only bound for the *number* of places where the combined height exceeds the specific budget `Λ`; so `> G' g` places force `> G (n + 2a + G b)` places under the (possibly large, `F`-dependent) budget `Λ`; dividing that budget by `k + 1 = 2a + 1` in the small-model estimate produces a second model whose height, after eliminating the near-minimal `hP`, is controlled by the two error terms `G (a + d) (1 + L)` and `a · G (b + d) (1 + L)` — the exact places where `d` and `L` enter — and `(★)` packages them as `G' (g + d) (1 + L)`.

Proved in `P.M69241`: the near-minimal selection (§3.2, complete proof), the private growth lemmas (`twelve_mul_cube_le_growth`, the two nested bounds, iterate monotonicity/addition/multiplication helpers, reading [lines 54–132](../Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean#L54-L132)), and the main assembly (§§3.3–3.6) conditional on its five hypotheses.

Not proved there: `HasGaussianFiltrationModel` existence (hypothesis `hInitialBound`), `hL`/`hK` (the `P.M25834` definitions of §3.1), and `hF : UnrestrictedDenseHeightBound G`, used only as the dense-bound argument to both instantiations. The three supply chains in the full pipeline are as follows. The initial model helpers are traced below. Helper results behind the remaining named inputs stay cited by statement.

**Initial model.** In `P.M84528`, `hModelDegree : Constructions3 modelDegreeBound` is `hAlpha7 hRegularDualBasis hDifferentialBasis`, and `hModelProp2 : HasGaussianFiltrationModel modelDegreeBound` is `bounded_model_of_differential_model hRegularDualBasis hDifferentialBasis _ hModelDegree` ([lines 252–253](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L252-L253)).

`integral_basis_to_regular_dual_basis` uses the two-chart integral basis and the trace dual criterion. The same criterion gives `differential_basis_of_trace_duality` ([lines 146–149](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L146-L149)).

The trace dual criterion is `trace_dual_denominator_bounds` ([lines 168–170](../Edition/P/Consequences/T/TraceDualityByClearingDenominators.lean#L168-L170)). It applies a local criterion at each irreducible polynomial. That local input is cited by statement.

The reduction around it is proved in full ([lines 141–163](../Edition/P/Consequences/T/TraceDualityByClearingDenominators.lean#L141-L163)). Assume regularity at every valuation ring containing $k$ and $t$. For each irreducible $P$, the local criterion gives a denominator for the trace that is prime to $P$.

Clearing denominators prime by prime then puts the trace in the polynomial ring. The denominator step lowers the degree of the denominator at each stage ([lines 35–71](../Edition/P/Consequences/T/TraceDualityByClearingDenominators.lean#L35-L71)).

The other direction splits on the valuation ring. If some irreducible polynomial has valuation below one, the local criterion applies at that prime. A denominator avoiding the prime is cleared first ([lines 117–132](../Edition/P/Consequences/T/TraceDualityByClearingDenominators.lean#L117-L132)).

If no such prime exists, every element lies in the ring ([lines 105–115](../Edition/P/Consequences/T/TraceDualityByClearingDenominators.lean#L105-L115)). Regularity is then direct.

The regular dual basis step is `integral_basis_to_regular_dual_basis` ([lines 63–109](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L63-L109)). It takes the two-chart integral basis and the criterion. Each coefficient `t ^ j * dual l₀` must be regular, with `j + 2 ≤ d l₀`.

Regularity is checked on two charts ([lines 19–37](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L19-L37)). A valuation ring contains `t` or its inverse. On the inverse chart, `-(t ^ 2 * s) • D t⁻¹` equals `s • D t`. So one chart condition covers each ring.

On the finite chart, an integral element expands in the basis `ω`. The trace against `dual l₀` picks out one coefficient ([lines 39–42](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L39-L42)). That coefficient is a polynomial in `t`, times `t ^ j`. The criterion then gives regularity.

On the reciprocal chart, the scaled basis `ω l / t ^ d l` is used instead. The same trace calculation picks out one coefficient. The bound `j + 2 ≤ d l₀` turns it into a polynomial in `t⁻¹` ([lines 54–57](../Edition/P/Consequences/T/TwoChartRegularTraceDualBasis.lean#L54-L57)). The criterion at `t⁻¹` finishes the check.

The differential basis step is `differential_basis_of_trace_duality` ([lines 246–267](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L246-L267)). It takes the criterion alone. The coefficients `𝓑.s` are linearly independent ([lines 212–227](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L212-L227)). Powers of the parameter stay independent. The dual family stays independent under the trace pairing.

Every regular coefficient lies in their span. Write it through the dual basis expansion ([lines 31–39](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L31-L39)). Each trace coordinate is a polynomial in `t`. Its degree plus two is at most `d l`, unless it is zero ([lines 145–179](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L145-L179)).

The finite chart gives the polynomial. The reciprocal chart gives the degree bound. Basis elements are integral on both charts, after scaling at infinity ([lines 55–97](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L55-L97)). So each term is a multiple of some `𝓑.s` element ([lines 181–195](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L181-L195)).

The genus bound follows by counting. Regular differentials map into the span of the coefficients. Multiplication by `D t` is bijective ([lines 229–241](../Edition/P/Consequences/R/RegularDifferentialsFromTraceDuality.lean#L229-L241)). So the genus is at most the number of coefficients. Equality holds once every coefficient is regular.

`hAlpha7` itself is `bounded_model_of_differential_basis` ([line 187](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L187-L187)), of type `RegularDualBasisExistence → DifferentialBasisProperties → Constructions3 modelDegreeBound` ([CurvesProofDependencyStatements line 45](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L45-L45)).

The last step is proved in full. `bounded_model_of_differential_model` ([DifferentialModelBoundedness lines 60–68](../Edition/P/Consequences/D/DifferentialModelBoundedness.lean#L60-L68)) first chooses a transcendental `t` and a nonzero `s` with `s` and `t * s` both regular differential coefficients.

The choice ([lines 29–56](../Edition/P/Consequences/D/DifferentialModelBoundedness.lean#L29-L56)) takes two linearly independent basis elements, which exist because the basis has `genus2 k K ≥ 2` elements. Their quotient is transcendental, since an algebraic quotient would give a linear relation.

Write $a,b$ for the two coefficients at the original parameter $t_0$, so $t=b/a$. The second basis, at $t$, gives $s\,dt=a\,dt_0$. Multiplying by $t$ gives $(ts)\,dt=b\,dt_0$. Thus both $s$ and $ts$ are regular differential coefficients at $t$. With that pair, the construction input `hHomog10` is applied to the basis reindexed by `Fin (genus2 k K)`.

It returns a monic relation polynomial, and the model is that polynomial with coordinates `t` and the second coordinate it supplies. No height bound is produced. That matches §3.2: the starting model has bounded degree and some finite height.

**Place estimates.** The two estimates are not built in `P.M84528` directly. They are antecedents of the assembly implication: `LargeHeightPlaceCountAssembly` and `SmallHeightPlaceAssembly`, immediately before `ModelHeightBounds` ([QuantitativeIntegralAndThueAssembly lines 34–36](../Edition/P/Consequences/Q/QuantitativeIntegralAndThueAssembly.lean#L34-L36)).

In `P.M84528` they are discharged by `assemble_large_height_point_count` and `model_bounds_from_point_selection` ([lines 195 and 201](../Edition/P/Consequences/Q/QuantitativeBoundsAssemblyPart2.lean#L195-L201)), through the final `apply h <;> assumption` of §2.5.

Inside `assemble_curve_reductions` they arrive as `hJumpIter2` and `hKW`. Each is an implication that still needs place, basis and growth inputs ([CurvesProofDependencyStatements lines 62–66](../Edition/P/Consequences/C/CurvesProofDependencyStatements.lean#L62-L66)).

Both are instantiated at the same lifted growth function, `(jump2 (jump2 G))^[99 ^ 1]`, with the same lift proof `hJJLift01` and the same function arithmetic, sized basis and point selection inputs at `jump2 (jump2 G)`. The large-height estimate also takes the local auxiliary bounds.

The small-model estimate also takes the independent copies input, the auxiliary ratio height bounds and the bounded model from ratios ([CurveBoundMonotonicityAndAssembly lines 299–300](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L299-L300)).

The results, `hJumpTwoIter` and `combinedParameterBound`, are then passed in that order into `hUS`, the `ModelHeightBounds` antecedent ([line 307](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L307-L307)). So `hL` and `hK` in §3 are these two values, at the lifted growth function, not at `G` itself.

**Dense bound.** The remaining argument of that application is `bounds_mono_of_pointwise_le hLeJJIter1 hInput` ([line 307](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L307-L307)).

Here `hInput` is the unrestricted dense height bound at `G`, introduced in the first branch of the final constructor ([lines 305–307](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L305-L307)).

And `hLeJJIter1` says `G b ≤ (jump2 (jump2 G))^[99 ^ 1] b` for every `b`, by two jump steps and one iterate step ([lines 301–302](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L301-L302)).

The monotonicity step is proved in the same module. `bounds_mono_of_pointwise_le` ([lines 173–175](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L173-L175)) reduces to `bounds_mono_of_le_of_error_le` ([lines 163–171](../Edition/P/Consequences/C/CurveBoundMonotonicityAndAssembly.lean#L163-L171)). That lemma keeps the same dense set and the same point.

It only weakens two numbers: the density threshold, through `HasDenseRange` composed with the pointwise bound, and the error term, which grows because the error is multiplied by `1 + L` with `L ≥ 0`. So `hF` in §3 is the original dense bound transported up to the lifted growth function. Nothing about the dense set changes.

The [source inventory](../CONTRIBUTING.md#trace-the-mathematics) locates the growth calculation in [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4 and the model argument in part 9 for the projects used here.

```sh
python3 scripts/inventory.py --copies project-03 P.M03846
python3 scripts/inventory.py --copies project-08 P.M69241
python3 scripts/inventory.py --read . project-08 P.M69241 | cat -n | sed -n '181,214p'
```
