# Zilber–Pink through optimal subvarieties

For a fixed subvariety $V$, the formal statement gives two kinds of finiteness.
There are **finitely many optimal subvarieties** of $V$.
Inside a fixed special ambient set $S$ containing $V$, there is a **finite cover by atypical subvarieties** of all the atypical components in $V$.
The second assertion allows many different components inside one member of the cover.

The [entry point](../EntryPoints/project-zilber-pink/ZilberPinkConjectureC.lean#L15-L26) combines four results from the Alpöge–Anonymous–Claude archive `project-zilber-pink`.
The order in [`Statements.ZilberPinkConjecture 310–311`](../Edition/Statements/ZilberPinkConjecture.lean#L310-L311) is pure finiteness, mixed finiteness, pure effective bounds and mixed effective bounds.
Each of the first two includes geometric conclusions needed to interpret the dimensions and defects.

This is a source reading. It follows selected proof steps and identifies imported results. It does not independently check the Lean proofs or compare the public definitions with every formulation of Zilber–Pink. Module-qualified line numbers written in the prose (such as `P.M41482 34–74`) refer to the original `project-zilber-pink` archive; clickable `Edition/` links (and `[line …]` / `[lines …]` labels paired with an archive citation) give the corresponding lines in the reading edition.

## What the geometric data supply

Write **C** for `Statements.ZilberPinkConjecture`. In the pure case the caller supplies an integral Lie lattice $L$, a period point $J_0$ and an arithmetic group $\Gamma$.
In particular the lattice structure includes the bracket identities.
Let $A_J=\operatorname{ad}(J)$ and let $B$ be the matrix of traces of products of adjoint matrices.
A period point satisfies

$$
A_J^3=-A_J,\qquad -B(1+2A_J^2)\ \text{is positive definite}.
$$

The domain $X$ is the connected component of $J_0$ in that locus.
A frame has $\operatorname{rank}(A_{J_0})/2$ independent complex columns in the $i$-eigenspace of $A_J$.
Elements of $\Gamma$ are integral automorphisms preserving the bracket and the component.
A finite set of representatives must cover all allowed integral automorphisms by left cosets of $\Gamma$ ([**C** 15–49](../Edition/Statements/ZilberPinkConjecture.lean#L15-L49)).

There are two ways to specify a subset of $X$ in [**C** 53–80](../Edition/Statements/ZilberPinkConjecture.lean#L53-L80).

* **Closed.** Take a family of forms and require every form to vanish on every frame of the point. The forms satisfy analyticity, a determinant transformation law, invariance under $\Gamma$ and a norm bound. A subvariety is a nonempty irreducible closed set.
* **Special.** Take a rational subspace $U$ closed under the bracket. Intersect its real span with $X$, require this intersection to be nonempty, and take its $\Gamma$-saturation.

To define dimension, take the supremum of the lengths $m$ of strictly increasing chains of $m+1$ subvarieties contained in the set.
[**C** 97–106](../Edition/Statements/ZilberPinkConjecture.lean#L97-L106) makes the following facts conclusions of the theorem.

1. Every point orbit and every special set is a subvariety.
2. The greatest chain length in $X$ equals the prescribed complex dimension.
3. Every subvariety $W$ has a least special superset $\langle W\rangle$ under inclusion.

## Why a finite cover follows

[**C** 82–95](../Edition/Statements/ZilberPinkConjecture.lean#L82-L95) defines defect by taking the infimum of dimensions of special supersets and subtracting $\dim W$ in the integers.
With the least special superset this reads

$$
d(W)=\dim\langle W\rangle-\dim W.
$$

A subvariety $W\subseteq V$ is optimal in $V$ if $d(W)<d(Y)$ whenever $W\subsetneq Y\subseteq V$ and $Y$ is a subvariety.
In particular $V$ itself qualifies if it is a subvariety.

For atypicality fix $V\subseteq S$ as above.
There must be a special $T\subseteq S$ such that $W$ is a maximal subvariety of $V\cap T$ and

$$
\dim V+\dim T<\dim W+\dim S.
$$

As a numerical illustration of the guide (not a calculation in the source), if $S$ has dimension four and $V,T$ both have dimension two, a one-dimensional component exceeds the expected dimension zero.
It has defect at most one, strictly less than $\dim S-\dim V=2$.

### Tracing the abstract covering proof

The abstract setting lives in `P.M07519`: [`Closed2`, `Subvariety2`, `chains2`, `dim`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L19-L24) (`P.M07519 13–18`) and [`sectionMassDefect` through `NoetherianClosedSystem`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L25-L41) (`P.M07519 19–35`).
A [`NoetherianClosedSystem`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L37-L41) (`w937705`, `P.M07519 31–35`) requires four properties of $(X,\mathscr F)$:

* `empty`: $\emptyset$ is closed;
* `union`: $Y\cup Z$ is closed whenever $Y$ and $Z$ are closed (giving closure under all finite unions);
* `wf`: every nonempty family of closed sets contains a minimal member under inclusion;
* `bdd`: the set of chain lengths `chains2 X 𝓕 X` is bounded above in $\mathbb N$.

A special-closure hypothesis [`hasSpecialClosure`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L35-L36) (`w755641`, `P.M07519 29–30`) has two clauses: every special set is a subvariety, and every subvariety $W$ has a least special superset under inclusion.
The target implication [`ApproximateQuadraticFormPrinciple`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L148-L149) (`v461021`, `P.M07519 142–143`) deduces [`AtypFinite2`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L32-L34) (`w912452`) from `NoetherianClosedSystem`, `hasSpecialClosure` and [`OptFinite2`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L31) (`w485932`, stating that $\{W\mid\operatorname{Optimal}(V,W)\}$ is finite for every subvariety $V$).

[`special_defect_principle`](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L40-L80) (`w483806`, `P.M41482 34–74`) proves `hNPos4 → ApproximateQuadraticFormPrinciple`.
Its hypothesis [`hNPos4`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L139-L147) (`w966260`, `P.M07519 133–141`) bundles five consequences of `NoetherianClosedSystem` (closure under binary intersections, finite irreducible decomposition, finite unions and the prime property of subvarieties, monotonicity of `dim` on arbitrary subsets, and greatest chain length together with strict monotonicity of `dim` on subvarieties).
It is a proved theorem, not an assumption: [`noetherian_dimension_theory`](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L143-L147) (`w840169`, `P.M43028 137–141`) establishes `hNPos4`, and [`P.M72674 311–312`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L317-L318) and [`685–686`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L691-L692) plug it into `w483806`.

The proof works with finite covers and chains of subvarieties.
Here is how intersections, maximal components and strict dimension growth enter.

* [`closed_inter2`](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L19-L30) (`P.M43028 13–24`) proves closure under binary intersections.
  Each closed set is cut out by a family of functions.
  The union of the two families cuts out the intersection.
  A point lies in both sets exactly when every function in either family vanishes there.

* [`exists_irreducible_decomposition`](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L52-L80) (`P.M43028 46–74`) writes a closed set as a finite union of subvarieties inside it.
  Suppose some closed set has no such decomposition.
  The minimal member property gives a minimal one, call it $Y$.
  The empty set and an irreducible $Y$ both decompose at once.
  Otherwise $Y$ lies in a union of two closed sets and in neither one alone.
  Intersecting $Y$ with each gives a smaller closed set.
  Minimality decomposes both intersections.
  The two finite families together decompose $Y$, since $Y$ equals the union of the intersections.
  That contradicts the choice of $Y$. To pass to [maximal components](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L82-L102), use the finite union property. Every subvariety inside the closed set lies in one cover member. Thus the maximal subvarieties of the closed set are exactly the maximal members of the finite cover, and these still cover the closed set.

* [`dim_lt_of_ssubset_irreducible`](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L138-L141) (`P.M43028 132–135`) gives strict growth of dimension.
  For a subvariety $W$, dimension is the greatest chain length below $W$.
  A chain realizing $\dim W$ gains one more term by appending $W'$ when $W'$ is a subvariety and $W\subsetneq W'$.
  So $\dim W+1$ is a chain length below $W'$, hence at most $\dim W'$.
  This uses the chain bound and the existence of a greatest chain length.

The finite union, monotonicity and greatest chain clauses come from three lemmas in the same module.

* [`closed_sUnion_irreducible_cover`](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L32-L50) (`P.M43028 26–44`) handles a finite family of closed sets.
  Its union is closed, and a subvariety inside the union already lies in one member.
  The proof is induction on the finite family.
  For the empty family the union is empty, hence closed, and a subvariety is nonempty, so it cannot sit inside.
  Adding one closed set $a$ to a family writes the new union as $a$ together with the old union.
  The binary union axiom closes that union.
  The prime property of a subvariety $W$ inside it gives $W\subseteq a$ or $W$ inside the old union.
  In the second case the induction hypothesis puts $W$ inside a member of the old family.

* [`dim_mono2`](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L110-L112) (`P.M43028 104–106`) gives monotonicity of dimension on arbitrary subsets.
  If $W\subseteq W'$, every chain of subvarieties below $W$ is also a chain below $W'$, by transitivity of inclusion.
  So the supremum of chain lengths below $W$ is at most the supremum below $W'$.
  That comparison needs the chain lengths below $W'$ to be bounded above.
  [`chains_bddAbove`](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L104-L108) (`P.M43028 98–102`) supplies the bound for every set.
  Each term of a chain is closed, and a closed set lies inside $X$, so every chain length below any set is a chain length below $X$.
  The boundedness axiom for $X$ then bounds them all.

* [`dim_isGreatest_chains`](../Edition/P/Siegel/N/NoetherianClosedSetDimension.lean#L114-L118) (`P.M43028 108–112`) shows the dimension of a subvariety $W$ is itself a chain length, and the greatest one.
  The constant chain at $W$ makes $0$ a chain length, so the set of chain lengths is nonempty.
  It is also bounded above, by the chain bound above.
  A nonempty bounded set of natural numbers contains its supremum, so $\dim W$ is attained by a chain.
  No chain length exceeds the supremum, by definition of supremum.

Together with the closed intersection, irreducible decomposition and strict growth traces, these passages cover every clause of the bundle.

Two private lemmas in `P.M41482` prepare the main step.

* [`defect_le_dim_sub`](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L15-L20) (`w136959`, `P.M41482 9–14`): if $T$ is special and $W\subseteq T$, then `Nat.sInf_le` bounds the infimum of special-superset dimensions by $\dim T$, giving $d(W)\le(\dim T:\mathbb Z)-\dim W$.
* [`exists_least_special_superset`](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L22-L38) (`w808193`, `P.M41482 16–32`): assuming subset monotonicity `hmono` of `dim` and the second clause of `hasSpecialClosure`, let $T$ be the least special superset of a subvariety $W$. Then $T$ itself shows $\{n\mid\exists S,\ \text{special}(S)\wedge W\subseteq S\wedge\dim S=n\}$ is nonempty, so `Nat.sInf_mem` picks an attaining special superset $S$. Leastness and `hmono` give $\dim T\le\dim S$, while `Nat.sInf_le` gives $\dim S\le\dim T$; hence $d(W)=(\dim T:\mathbb Z)-\dim W$.

Given special $S$ and a subvariety $V\subseteq S$, `special_defect_principle` proceeds as follows (`P.M41482 35–74`).

1. **Extract only dimension monotonicity.** At [lines 42–44](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L42-L44) (`P.M41482 36–38`), the proof applies `h1` to `hN`, discards the first three fields of `hNPos4` ([line 42](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L42), `P.M41482 36`), and defines `hlt` via `(hDimStrict W hW).2` ([lines 43–44](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L43-L44), `P.M41482 37–38`), dropping the `IsGreatest` clause of the fifth field. It thus retains only `hmono` ($W\subseteq W'\Rightarrow\dim W\le\dim W'$) and `hlt` ($W\subsetneq W'\Rightarrow\dim W<\dim W'$ for subvarieties $W,W'$), and likewise never uses the first clause of `hasSpecialClosure` (that every special set is a subvariety).
2. **Form the covering family.** [Lines 45–46](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L45-L46) (`P.M41482 39–40`) take $\mathscr Q=\{Q\mid\operatorname{Optimal}(V,Q)\wedge\operatorname{Atypical}(S,V,Q)\}$. Every member is atypical by definition, and $\mathscr Q$ is finite as a subset of $\{Q\mid\operatorname{Optimal}(V,Q)\}$ by `OptFinite2 V hV` (the sole use of `hV : Subvariety2 V`).
3. **Bound the defect of $W$.** Let $W$ be atypical with witness $T$. [Lines 47–53](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L47-L53) (`P.M41482 41–47`) extract $W$ being a subvariety and $W\subseteq V\cap T$—discarding both the hypothesis $T\subseteq S$ and the maximality clause of `Maximal ... W`—and combine `defect_le_dim_sub` with $\dim V+\dim T<\dim W+\dim S$. This inequality is in $\mathbb N$. Casting it to $\mathbb Z$ and applying the defect bound gives $d(W)<(\dim S:\mathbb Z)-\dim V$.
4. **Choose a maximal-dimension candidate $U$.** [Lines 54–60](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L54-L60) (`P.M41482 48–54`) set
   $$
   D=\{d\in\mathbb N\mid\exists W',\ \text{subvariety}(W')\wedge W\subseteq W'\subseteq V\wedge d(W')\le d(W)\wedge\dim W'=d\}.
   $$
   This set is nonempty because $W$ itself witnesses $\dim W\in D$, and bounded above by $\dim V$ via `hmono`. `Nat.sSup_mem` ([line 60](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L60), `P.M41482 54`) returns a candidate $U$ with $\dim U=\sup D$.
5. **Check optimality of $U$.** [Lines 61–68](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L61-L68) (`P.M41482 55–62`): if a subvariety $U'$ satisfies $U\subsetneq U'\subseteq V$ and $d(U')\le d(U)$, transitivity gives $W\subseteq U'$ and $d(U')\le d(W)$, so $\dim U'\in D$. Then `le_csSup` yields $\dim U'\le\dim U$, contradicting `hlt` on $U\subsetneq U'$.
6. **Check atypicality of $U$.** [Line 69](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L69) (`P.M41482 63`) invokes `exists_least_special_superset` with `hmono` and the second clause `hS0.2` to obtain the least special superset $T'$ of $U$, with $d(U)=(\dim T':\mathbb Z)-\dim U$. Since $U\subseteq V\subseteq S$ and $S$ is special, leastness gives $T'\subseteq S$ (the sole use of `hS` and $V\subseteq S$). For maximality of $U$ in $V\cap T'$ ([lines 72–79](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L72-L79), `P.M41482 66–73`), if a subvariety $Y\subseteq V\cap T'$ satisfies $U\subseteq Y$ and $U\ne Y$, then optimality gives $d(U)<d(Y)$, `defect_le_dim_sub` gives $d(Y)\le(\dim T':\mathbb Z)-\dim Y$, and `hlt` gives $\dim U<\dim Y$, contradicting $d(U)=(\dim T':\mathbb Z)-\dim U$. Finally, $d(U)\le d(W)<(\dim S:\mathbb Z)-\dim V$ yields $\dim V+\dim T'<\dim U+\dim S$ ([line 80](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L80), `P.M41482 74`).

Because $T'$ need not equal $T$, the covering element $U$ can strictly enlarge $W$.
In the pure application, [`P.M75138 130–137`](../Edition/P/PureShimura/A/ArithmeticSaturationUnderSubgroups.lean#L136-L143) (`intStep`, `v512875`) and [`161–166`](../Edition/P/PureShimura/A/ArithmeticSaturationUnderSubgroups.lean#L167-L172) call its [`QuotientByGroupTransfer`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L154-L161) (`w537396`, `P.M07519 148–155`) parameter `hShiftedPowLe` (`w705934`, archive line 161) to transport `NoetherianClosedSystem`, `hasSpecialClosure` and `OptFinite2` from an auxiliary subgroup $\Lambda$ to $\Gamma$, and then invoke its `ApproximateQuadraticFormPrinciple` parameter `hISupMax` (`w570428`, archive line 166).
[`P.M72674 711–712`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L717-L718) passes `height_bridge_theta_consequence` (`w399431`, wrapping `w041878`, [`P.M72674 687–688`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L693-L694)) for `hShiftedPowLe` and `approximate_quadratic_form_principle2` (`w217183`, wrapping `w483806`, [`P.M72674 685–686`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L691-L692)) for `hISupMax` into `localExpansion_core` (`w478616`, wrapping `intStep`, [`P.M72674 683–684`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L689-L690)).

## Where optimal finiteness enters

The two qualitative results come from projections in [`P.M06008 5`](../Edition/P/SpecialSubvarieties/C/ClosedPairedFinitenessResults.lean#L10) and [`9`](../Edition/P/SpecialSubvarieties/C/ClosedPairedFinitenessResults.lean#L14) of a joint theorem in [`P.M91883 5–7`](../Edition/P/SpecialSubvarieties/P/PairedFinitenessAssembly.lean#L10-L12).
For the pure case [`P.M72674 2759–2762`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L2765-L2768) chooses an auxiliary system.
Follow [`P.M72674 747–750`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L753-L756) through [`P.M15421 8–12`](../Edition/P/SpecialSubvarieties/U/UniformDescentAndZilberPinkInputs.lean#L14-L18) to [`P.M75164 95–100`](../Edition/P/PureShimura/Z/ZilberPinkReductionInputs.lean#L101-L106) for the use of a level-three model.

The abstract theorem `w099475` in [`P.M07519 200–201`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L206-L207) is conditional.
The source supplies it in [`P.M72674 341–342`](../Edition/P/SpecialSubvarieties/A/AnalyticInputObligationDischarge.lean#L347-L348). Its four inputs explain the value of passing to projective coordinates.

* The model gives nonzero coordinate vectors $\theta(p)$ and finitely many open patches on which the homogeneous equations recover its image up to scaling ([`P.M07519 49–57`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L55-L63)).
* The special sets include a least special set $\operatorname{sp}(p)$ through each point. Bounded complexity gives finite families. Conjugation by an automorphism of $\mathbb C$ fixing a chosen parameter can be realized on the coordinates while preserving $\dim\operatorname{sp}(p)$ ([`P.M07519 80–85`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L86-L91)).
* If the coordinate ratios lie in an extension of degree at most $d$ over the prime subfield of $\mathbb C$, $\operatorname{sp}(p)$ has a complexity witness at most $c d^k$ for fixed $c,k$ ([`P.M07519 71–72`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L77-L78) and [`P.M07519 86–87`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L92-L93)).
* For each closed $V$ and $\varepsilon>0$ there is a constant $C_V(\varepsilon)$. Take a finite family of projectively distinct points of $V$ with $\dim\operatorname{sp}(p)$ constant and complexities at most $T\ge1$.
  If its size exceeds $C_V(\varepsilon)T^\varepsilon$, some member $p$ lies on a positive-dimensional subvariety $Y\subseteq V$ satisfying
  $\dim\operatorname{sp}(\tau)\le\dim\operatorname{sp}(p)+\dim Y$ for all $\tau\in Y$ ([`P.M07519 67–68`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L73-L74) and [`P.M07519 88–90`](../Edition/P/Siegel/A/AbstractAtypicalIntersectionFramework.lean#L94-L96)).

The last input converts a large family into a geometric witness. Its constant can depend on $V$ and $\varepsilon$ but must work for all $T$ and all common special dimensions.
Proving the input for the model is a separate mathematical task from the deduction of finiteness.

## The mixed version

[**C** 170–194](../Edition/Statements/ZilberPinkConjecture.lean#L170-L194) adds a grading element $w$ with adjoint eigenvalues among $0,1,2$, a centrality condition and a rational subspace $u$ of degree two.
A mixed period point uses a pure degree-zero element, a real degree-one vector and a complex degree-two vector.
Frames now use the $-1$ eigenspace of the transpose of the adjoint. Allowed automorphisms fix the degree-two part pointwise ([**C** 198–213](../Edition/Statements/ZilberPinkConjecture.lean#L198-L213)).

In [**C** 217–239](../Edition/Statements/ZilberPinkConjecture.lean#L217-L239) the vanishing test uses sums of forms with a common weight and rational character indices agreeing on $u$.
The orbit relation $R$ allows $\mu'=\gamma(1+\operatorname{ad}s)\mu$ with $s$ in the complex span of $u$.
A special set comes from a bracket-stable rational subspace containing $u$ by taking the relational image of its nonempty domain.

[**C** 241–243](../Edition/Statements/ZilberPinkConjecture.lean#L241-L243) instantiates the abstract predicate of [**C** 120–151](../Edition/Statements/ZilberPinkConjecture.lean#L120-L151).
Closed sets are proved equal to their relational images. The greatest chain length is
$\operatorname{complexDimension}(D,\mu_0)-\dim_{\mathbb Q}u$, with natural-number subtraction.
The same optimality and covering quantifiers apply.

In the mixed proof [`P.M04808 4`](../Edition/P/SpecialSubvarieties/M/MixedShimuraConsequencesOfOrthogonality.lean#L9) obtains an auxiliary system via [`P.M50220 3–5`](../Edition/P/SpecialSubvarieties/P/PolynomialSchemeBoundsFromOrthogonality.lean#L8-L10).
The first conjunct in [`P.M81599 8–10`](../Edition/P/Shimura/M/MixedShimuraConclusionsAndCases.lean#L13-L15) comes from [`P.M02396 232–238`](../Edition/P/Shimura/M/MixedShimuraZilberPinkAssembly.lean#L237-L243).
There `w996256` obtains the intermediate property `w200147` and `w558615` transfers the result to the mixed setting. See [`P.M05219 93–96`](../Edition/P/Shimura/H/HeightBoundsAndSpecialLociStatements.lean#L99-L102) for the intermediate finiteness assertion.

## What the effective bounds control

[**C** 253–269](../Edition/Statements/ZilberPinkConjecture.lean#L253-L269) and [**C** 279–306](../Edition/Statements/ZilberPinkConjecture.lean#L279-L306) fix a size $s$ bounding $n$, the absolute structure constants and the number of coset representatives needed.
In the mixed case it also bounds numerators in absolute value and denominators for $w$ and for a spanning family of $u$.

For **every closed** $V$, possibly reducible, some defining weight cutoff $\delta$ exists.
For **every** valid cutoff $\delta$, put $C=\operatorname{ack}(22,\delta+s+1)$ in the pure case and $C=\operatorname{ack}(26,\delta+s+1)$ in the mixed case.
There are finitely many optimal $W$, at most $C$, and each is a component of some $Z$ cut out in weight at most $C$.
A mixed cutoff also bounds character indices in the stated rational height.
The definition allows a set of equations of unspecified cardinality. The component clause leaves open whether $W$ itself admits equations of that weight.

Both effective reductions share the growth predicates of [`P.M31363 8–13`](../Edition/P/SpecialPoints/A/AckermannGrowthAndDefinableCoordinates.lean#L14-L19): `ScaleAtLeast65536 R` (`w524132`) is $65536\le R$, `A k R` is $\operatorname{ack}(6)^{[k]}(R)$, `MonotoneWithAckermannLowerBound F` (`w265480`) says $F:\mathbb N\to\mathbb N$ is monotone with $A(9,R)\le F(R)$ for all $R$, and `hxPolar` (`w733626`) is the operator sending $G$ to $G^{[99]}$.
[`StrongGrowth F`](../Edition/P/SpecialPoints/A/AutomorphicReductionInputs.lean#L16-L17) (`w886645`, `P.M26497 10–11`) extends `MonotoneWithAckermannLowerBound F` with $\operatorname{ack}(13,R)\le F(R)$ for all $R$ (where `hFirstFamily` on [line 15](../Edition/P/SpecialPoints/A/AutomorphicReductionInputs.lean#L15), `P.M26497 9`, is $\operatorname{ack}(13)$).
The wrappers also set [`B m = (ack m)^[9]`](../Edition/P/SpecialPoints/A/AckermannIterationScaleCalculus.lean#L11) (`P.M06210 6`).

### Pure effective bound and level-three reduction

The pure proof passes from [`P.M08372 7`](../Edition/P/SpecialSubvarieties/C/ClosedTwoVarietyResults.lean#L13) through [`P.M16072 4`](../Edition/P/SpecialSubvarieties/E/EffectiveShimuraBoundProjections.lean#L9) to the first field of [`P.M26614 4–10`](../Edition/P/SpecialSubvarieties/E/ExplicitBoundsAndTwoVarietyBundle.lean#L10-L16) (`w079754`, [line 11](../Edition/P/SpecialSubvarieties/E/ExplicitBoundsAndTwoVarietyBundle.lean#L11), archive line 5), which carries the type [`AckermannComponentBoundsForm`](../Edition/P/SpecialPoints/E/EffectiveZilberPinkFormulations.lean#L100-L101) (`w237394`, `P.M76228 91–92`) and is supplied by [`P.M65686 1938–1941`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkHypothesisBundleProjections.lean#L1944-L1947).
That field is `ackermann_component_bounds` (`w301869`, [`P.M65686 1906–1907`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkHypothesisBundleProjections.lean#L1912-L1913)), which instantiates `automorphic_zilber_pink_reduction2` (`w678958`, [`P.M65686 268–269`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkHypothesisBundleProjections.lean#L274-L275)) on $F=\operatorname{hxPolar}^{[817]}(B(14))$ (applying $G\mapsto G^{[99]}$ 817 times to $B(14)$).
It discharges $F(R)\le\operatorname{ack}(18,R)$ for $R\ge65536$ via [`iterated_base_le_ack_eighteen`](../Edition/P/SpecialPoints/E/ExtendedAckermannIterationBounds.lean#L50-L51) (`w157386`, `P.M11572 45–46`, valid for $6\le m\le16$ and $i\le9000$).
The underlying reduction is [`PureShimuraBounds2.U.adjoin_eq_top_of_tower_generators`](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L53-L94) (`w812365`, `P.M72038 48–89`), preceded by four helper lemmas in the same module.

**Level-three index.** In [`P.M76228 29–30`](../Edition/P/SpecialPoints/E/EffectiveZilberPinkFormulations.lean#L35-L36), `level2 L J₀ 3` (`w499190`) is the subgroup of $\operatorname{GL}_n(\mathbb Z)$ generated by automorphisms in `IsAut2 L J₀` congruent to $I_n$ entrywise modulo $3$.
Given `lv : F.CanonicalHeights2` (`w249175`, [`P.M58780 35–36`](../Edition/P/PureShimura/L/LieDomainGeometryAndGaloisHypotheses.lean#L41-L42)), which characterizes membership in `D.level2 M` by `IsAut2` and entrywise congruence modulo $M$, [`level_three_index_bound`](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L14-L25) (`w928790`, `P.M72038 9–20`) proves `Index2 D.L D.y₀ (level2 D.L D.y₀ 3) i` ([`P.M76228 16–17`](../Edition/P/SpecialPoints/E/EffectiveZilberPinkFormulations.lean#L22-L23)) whenever $3^{n^2}\le i$ (for $n=D.n$).
It defines a finite set $T$ as the image of all maps $m:\operatorname{Fin} n\times\operatorname{Fin} n\to\mathbb Z/3\mathbb Z$ under the following choice. For each $m$, `Classical.epsilon` picks a lift $t\in\operatorname{GL}_n(\mathbb Z)$ satisfying `IsAut2` if one exists, and an arbitrary element of $\operatorname{GL}_n(\mathbb Z)$ otherwise.
Hence $|T|\le3^{n^2}\le i$. This choice works because `Index2` only asks that each automorphism $\gamma$ have some $t\in T$ with $t^{-1}\gamma$ in the level-three subgroup.
For any $\gamma$ satisfying `IsAut2`, $\gamma$ itself witnesses existence for its own mod-$3$ reduction, so `Classical.epsilon_spec` returns $t\in T$ with `IsAut2` and $t_{kj}\equiv\gamma_{kj}\pmod3$.
Then $t^{-1}\gamma\in D.\mathrm{level2}(1)$ satisfies `IsAut2`, and because $t^{-1}\gamma-I_n=t^{-1}(\gamma-t)$ has $(i,j)$-entry $\sum_k (t^{-1})_{ik}(\gamma_{kj}-t_{kj})$, $3$ divides every entry, giving $t^{-1}\gamma\in D.\mathrm{level2}(3)$.

**Three Ackermann and monotonicity helpers.** [`component_bounds_mono`](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L26-L28) (`w594366`, `P.M72038 21–23`) raises any component-bound function $c$ to $c'$ pointwise.
[`ack_six_add_le_ack_twenty_one`](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L29-L35) (`w129036`, `P.M72038 24–30`) shows that $b\le t$ and $x\le\operatorname{ack}(21,t)$ imply $A(1,x+b)\le\operatorname{ack}(21,t+2)$: since $t<\operatorname{ack}(21,t)$,

$$
x+b\le2\operatorname{ack}(21,t)+3=\operatorname{ack}(2,\operatorname{ack}(21,t))\le\operatorname{ack}(20,\operatorname{ack}(21,t))=\operatorname{ack}(21,t+1),
$$

and $\operatorname{ack}(6,\cdot)\le\operatorname{ack}(20,\cdot)$ adds one more step via $\operatorname{ack}(20,\operatorname{ack}(21,t+1))=\operatorname{ack}(21,t+2)$.
[`shifted_iterate_le_ack`](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L36-L51) (`w433148`, `P.M72038 31–46`) takes `MonotoneWithAckermannLowerBound F`, $F(R)\le\operatorname{ack}(18,R)$ for $R\ge65536$, $a\ge65536$ and $a+99\le y$, and proves by induction on $m$ that $(d\mapsto F^{[99]}(d+a))^{[m]}(y)\le\operatorname{ack}(21,y+m)$.
In the inductive step it writes $\operatorname{ack}(21,y+m)=z+1$, runs an inner induction on $j$ giving $F^{[j]}(z+1+a)\le\operatorname{ack}(19,z+1+a+j)$, and evaluates at $j=99$.
Since $a+99\le y+m<z+1$, one has $z+1+a+99\le2z+3=\operatorname{ack}(2,z)\le\operatorname{ack}(20,z)$, so $\operatorname{ack}(19,z+1+a+99)\le\operatorname{ack}(20,z+1)=\operatorname{ack}(21,y+m+1)$.

**Tracing the pure reduction (`w812365`, `P.M72038 48–89`).** After five geometric and algebraic inputs (`fx`, `lv`, `sp`, `defectIdeal`, `adjugateTracePairing`), the target type [`AutomorphicZilberPinkReduction`](../Edition/P/SpecialPoints/A/AckermannReductionPipeline.lean#L23) (`w408297`, `P.M66504 17`) takes five reduction steps—`BoundedAuxiliaryPolynomial` ([`P.M66504 10`](../Edition/P/SpecialPoints/A/AckermannReductionPipeline.lean#L16)), `IterationCountBound` ([`P.M76958 51–53`](../Edition/P/SpecialPoints/A/AuxiliaryPolynomialReductionStatements.lean#L57-L59)), `ComponentBoundsFromPeriods` ([`P.M66504 12–14`](../Edition/P/SpecialPoints/A/AckermannReductionPipeline.lean#L18-L20)), `adicIdeal` ([`P.M66504 15–16`](../Edition/P/SpecialPoints/A/AckermannReductionPipeline.lean#L21-L22)) and `transferAcrossDomain` ([`P.M26497 32–34`](../Edition/P/SpecialPoints/A/AutomorphicReductionInputs.lean#L38-L40))—plus `ReductionInputs F` ([`P.M26497 35–40`](../Edition/P/SpecialPoints/A/AutomorphicReductionInputs.lean#L41-L46)) and `PeriodCoordinatesSatisfyDomain F` ([`P.M26497 30–31`](../Edition/P/SpecialPoints/A/AutomorphicReductionInputs.lean#L36-L37)).
All of these are proved theorems rather than assumptions: [`P.M65686 268–269`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkHypothesisBundleProjections.lean#L274-L275) invokes `adjoin_eq_top_of_tower_generators` directly, [`P.M65686 270–291`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkHypothesisBundleProjections.lean#L276-L297) builds the five reduction steps (including `selectByKeyOrder`, `w794211`, from [`P.M34229 34–38`](../Edition/P/SpecialPoints/A/AssemblyOfPeriodCoordinateConsequences.lean#L39-L43)), [`P.M65686 1906–1907`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkHypothesisBundleProjections.lean#L1912-L1913) supplies $F$, `ReductionInputs F` and `PeriodCoordinatesSatisfyDomain F`, and `Hypotheses` is discharged via [`P.M65686 1941`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkHypothesisBundleProjections.lean#L1947), [`P.M16072 4`](../Edition/P/SpecialSubvarieties/E/EffectiveShimuraBoundProjections.lean#L9) and [`P.M08372 7`](../Edition/P/SpecialSubvarieties/C/ClosedTwoVarietyResults.lean#L13).
Given $(n,L,J,\Gamma,s)$ with $J\in\operatorname{periodPoints}_2(L)$, `Small2 L s` and `Index2 L J Γ s`:

1. **Basepoint shift ([lines 55–62](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L55-L62), `P.M72038 50–57`).**
   Set $R_j=F^{[j]}(s+65536)$ using [`scaleOfGrowthBound`](../Edition/P/SpecialPoints/I/IteratedScalesAndCoordinateBounds.lean#L22-L25) (`P.M67588 17–20`), so $s\le R_j$ and $65536\le R_j$.
   Applying `ok.hyPos` (`approxPoint`, [`P.M71329 63`](../Edition/P/SpecialPoints/Z/ZilberPinkCoreStatementPredicates.lean#L69)) gives a period point $J'$ in the same connected component `hermitianDomain2 L J` whose coordinates each vanish for a nonzero polynomial in $\mathbb Z[T]$ of degree and coefficient absolute value at most $R_1$ ([`P.M31363 16–17`](../Edition/P/SpecialPoints/A/AckermannGrowthAndDefinableCoordinates.lean#L22-L23) and [`50`](../Edition/P/SpecialPoints/A/AckermannGrowthAndDefinableCoordinates.lean#L56)).
   Package $D=\langle n,L,J',\cdot\rangle$; then `isBoundedDatum D R₁` and `logT 3 R₁` ($0<3$, $3\mid3$, $3\le R_1$; [`P.M71329 15`](../Edition/P/SpecialPoints/Z/ZilberPinkCoreStatementPredicates.lean#L21) and [`18`](../Edition/P/SpecialPoints/Z/ZilberPinkCoreStatementPredicates.lean#L24)) hold.
2. **Ambient relation bound ([lines 63–76](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L63-L76), `P.M72038 58–71`).**
   `exists_choice_with_source ok.hFinMod` yields a scheme $S$ with $\operatorname{ack}(13)$-controlled theta data and `SourceSlot (S.C D)`.
   Since $\operatorname{ack}(13,R_1)\le F(R_1)=R_2$, the level-$3$ coordinate count satisfies $r_3=(S.C\,D).r(3)\le R_2$.
   The proof applies `N.inducedMap` to the identity map $D\to D$ (shift $0$, levels $3,3$), feeds the result into [`frameEquations`](../Edition/P/SpecialPoints/D/DefinabilityOverCountableFields.lean#L147) (`w228561`, `P.M01072 141`) at bound $A(27,R_2)\le R_5$ (since $27=9\cdot3$), and invokes [`maximal_components_count_le`](../Edition/P/AdditionalResults/E/EffectiveIrreducibleComponentBounds.lean#L167-L169) (`w956071`, `P.M64325 161–163`) at $\delta=R_6$ on $V=D.X$ (cut out by $\emptyset$, and a maximal subvariety of itself by `(sp S D).top`).
   This gives a `CoordinateRelationDegreeBound` on $D.X$ of degree $R_6^{\operatorname{levelStepCount}(r_3)}$, where $\operatorname{levelStepCount}(r)=2^{(r+5)(r+1)}(r+1)^2$ (`w219224`, [`P.M64325 67`](../Edition/P/AdditionalResults/E/EffectiveIrreducibleComponentBounds.lean#L73)), lifted to $R_{15}$ by monotonicity.
3. **Level-three bound and return to $\Gamma$ ([lines 77–86](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L77-L86), `P.M72038 72–81`).**
   Set $f_1(d)=F^{[99]}(d+R_1)$ and $f_2(\delta)=f_1^{[3R_{15}+9]}(\delta+R_{15})$, both monotone.
   Since $A(1,x)\le F^{[99]}(x)\le f_1(x)$ (via [`aLeM`](../Edition/P/SpecialPoints/I/IteratedScalesAndCoordinateBounds.lean#L32), `P.M67588 27`), `baseInput` and `deriveLe` yield `optimalFamilyBounds` at degree $f_2(\delta)$ on $D.X$.
   Together with the level-$3$ `ImportedModel` and $a\le F(R_1)$ from `zeroAddShift` (widened from $F(R_1)=R_2$ to $R_{15}$ via `up 13`) and `IsPlaneNorm (S.C D) 3 (ack 13 R₁)` from [line 66](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L66) (`P.M72038 61`, widened directly from $\operatorname{ack}(13,R_1)$ to $R_{15}$ via `u0 13 : ack 13 R₁ ≤ R₁₅`, proved through $F(R_1)=R_2$, at [line 84](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L84), `P.M72038 79`), `auxStep` gives `HasComponentBounds` for `level2 D.L D.y₀ 3` with $\delta\mapsto A(1,f_2(\delta)+R_{15})$, which is monotone.
   `transferAcrossDomain` carries `Index2 L J Γ s` to $J'$, widened to $R_{15}$, while `level_three_index_bound` bounds the index of `level2 D.L D.y₀ 3` by $3^{n^2}\le R_{15}$.
   `auxBound` transfers to $\Gamma$ with bound $\delta\mapsto A(1,A(1,f_2(A(1,\delta+R_{15}))+R_{15})+R_{15})$, `component_bounds_mono` replaces it by $\operatorname{ack}(22,\delta+s+1)$, and `transferAcrossDomain` returns from $J'$ to $J$.
4. **Collapse to $\operatorname{ack}(22,\delta+s+1)$ ([lines 87–94](../Edition/P/SpecialPoints/L/LevelThreeIndexAndComponentGrowth.lean#L87-L94), `P.M72038 82–89`).**
   Put $t_0=A(1,\delta+R_{15})+R_{15}$, $m_0=3R_{15}+9$, and $S_j=F^{[j]}(\delta+s+65536)$.
   Since $R_1+99\le R_{15}\le t_0$, `shifted_iterate_le_ack` and two calls to `ack_six_add_le_ack_twenty_one` with $b=R_{15}$ give
   $$
   A\bigl(1,\,A(1,f_2(A(1,\delta+R_{15}))+R_{15})+R_{15}\bigr)\le\operatorname{ack}(21,t_0+m_0+4).
   $$
   In the shifted scale, $\delta\le S_0$, $R_{15}\le S_{15}$ and $A(1,\delta+R_{15})\le S_{17}$, so [`le_affineLineGrading_of_le`](../Edition/P/SpecialPoints/I/IteratedScalesAndCoordinateBounds.lean#L38) (`P.M67588 33`) gives $t_0+m_0+4\le S_{99}$.
   By [`scale_at_ninety_nine_le_ack_bound`](../Edition/P/SpecialPoints/P/PairedOrbitsAndTwoVarietyBounds.lean#L53-L60) (`w963564`, `P.M04983 48–55`), $S_{99}\le\operatorname{ack}(20,\delta+s+9)$ ([`P.M76228 76`](../Edition/P/SpecialPoints/E/EffectiveZilberPinkFormulations.lean#L83)).
   Since $\delta+s+9\le21+(\delta+s)+1\le\operatorname{ack}(21,\delta+s)$,
   $$
   \operatorname{ack}(20,\delta+s+9)\le\operatorname{ack}(20,\operatorname{ack}(21,\delta+s))=\operatorname{ack}(21,\delta+s+1)\le\operatorname{ack}(22,\delta+s),
   $$
   and applying $\operatorname{ack}(21,\cdot)$ gives $\operatorname{ack}(22,\delta+s+1)$.

### Mixed effective bound, factorial level and coordinate count

The mixed proof runs from [`P.M08372 19`](../Edition/P/SpecialSubvarieties/C/ClosedTwoVarietyResults.lean#L25) through [`P.M43514 24–30`](../Edition/P/SpecialSubvarieties/A/AckermannComponentEstimateAssembly.lean#L29-L35) to [`P.M84147 98–102`](../Edition/P/SpecialSubvarieties/C/CoreHypothesisBundle.lean#L104-L108), proving [`ShimuraComponentBounds.AckermannComponentBoundsForm`](../Edition/P/SpecialSubvarieties/S/ShimuraComponentBoundDefinitions.lean#L41-L42) (`w237394`, `P.M26472 36–37`).
It calls [`ShimuraComponentBounds.LevelChoiceProof.adjoin_eq_top_of_tower_generators`](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L97-L129) (`w812365`, `P.M27493 91–123`) at $F=\operatorname{hxPolar}^{[940]}(B(20))$.
Here [`PureShimuraBounds2.J.fin`](../Edition/P/SpecialPoints/A/AckermannIterationScaleCalculus.lean#L91-L95) (`P.M06210 86–90`, valid for $6\le m$ and $i\le999$) gives $F(R)\le\operatorname{ack}(22,R)$ for $R\ge65536$, widened to $\operatorname{ack}(23,R)$ by `ack_mono_left`.
Its type [`ShimuraComponentBounds.AutomorphicZilberPinkReduction`](../Edition/P/SpecialSubvarieties/S/SymplecticGrowthComponentBounds.lean#L39-L40) (`w408297`, `P.M34877 33–34`) accepts five structural theorems (`lm`, `hReductionAux`, `map_infinitesimal_action`, `sat`, `hSatAux`), $F$ with `StrongGrowth F` and $F(R)\le\operatorname{ack}(23,R)$ for $R\ge65536$, a scheme $S$ with `ExplicitInequalities2 F S`, and four $F$-bounded inputs (`emb`, `grp`, `hHeights`, `all`).
All are proved theorems built in `P.M84147` from `CoreHypotheses2 S` (established in [`P.M43514 24–30`](../Edition/P/SpecialSubvarieties/A/AckermannComponentEstimateAssembly.lean#L29-L35), with the arithmetic input discharged at [`P.M08372 19`](../Edition/P/SpecialSubvarieties/C/ClosedTwoVarietyResults.lean#L25)), and the body uses `StrongGrowth F` only through its underlying `MonotoneWithAckermannLowerBound F` ([line 98](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L98), `P.M27493 92`).

Let $\operatorname{slotDegree}(0,x)=x$, $\operatorname{slotDegree}(k+1,x)=2^{\operatorname{slotDegree}(k,x)}$ ([`P.M25832 10–12`](../Edition/P/AdditionalResults/E/ExplicitOptimalSubvarietyBounds.lean#L15-L17)), and $E(0,R)=R$, $E(k+1,R)=\operatorname{slotDegree}(E(k,R),E(k,R))$ ([`P.M64480 17–19`](../Edition/P/AdditionalResults/T/TowerBoundReductionHypotheses.lean#L22-L24)).
Given $(n,D,\mu_0,\Gamma,s)$ with $\mu_0\in\operatorname{periodPoints}_2(D)$, `Small2 D s` and `Index2 D μ₀ Γ s`:

1. **Embedding, factorial level and subgroup ([lines 100–111](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L100-L111), `P.M27493 94–105`).**
   Using the monotonicity lemmas in [`P.M27493 70–86`](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L76-L92), widen `Small2 D s` to $s+65536$.
   Applying `emb` (`boundedFactorizationOnMinimalSpaces`, [`P.M74800 115`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkReductionStatements.lean#L121)) produces $g,r\in\mathbb N$, a mixed datum $B$, a subspace $\mathfrak u:\mathrm{MixedShimura2.Sub}\,r$ and a `CoordinateRankEmbedding` $e$ satisfying `separatedImageBound e R` at $R=F(s+65536)$ (so $s+65536\le R$, `Small2 D R`, $g+r\le R$ and `IsBoundedContext B R`, [`P.M74800 110`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkReductionStatements.lean#L116)).
   Now define
   $$
   M=\bigl(E(9,g+65536)+F(R)\bigr)!.
   $$
   Because $65536\le R\le F(R)$ and $E$ is monotone in its first argument, this single factorial simultaneously yields $M>0$, $E(k,g+65536)!\mid M$ for every $k\le9$ (which is `ZilberPink3.logT k g M`, [`P.M28939 15`](../Edition/P/AdditionalResults/E/EffectiveOptimalSubvarietyInputs.lean#L20)), $3\mid M$, $65536\le M$ and $F(R)!\mid M$.
   Next `grp` (`CompatibleLevelSubgroup`, [`P.M74800 116`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkReductionStatements.lean#L122)) returns a level-compatible subgroup $\Lambda$ (in particular arithmetic, via `gp.1`) with `Index2 D μ₀ Λ (F (R + M))`.
2. **Coordinate count and transfer to $\Gamma$ ([lines 112–129](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L112-L129), `P.M27493 106–123`).**
   Set $R_2=E(95,M)+R$ (so $R\le R_2$ and $M\le R_2$) and lift `separatedImageBound` to $R_2$.
   Passing `logT 7 g M` and the base-model witness `((S.C B.D).base M m0 hThreeDvdM).1` (built from $0<M$ and $3\mid M$, [line 116](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L116), `P.M27493 110`) to `lm` (`RationalPeriodMapAtLevel`, [`P.M42255 29`](../Edition/P/SpecialSubvarieties/P/ProductEmbeddingsAndPeriodMaps.lean#L35)) supplies a `RationalPeriodMap` and `ImportedModel` over the product coordinate index `PreservesUpper g r M × Fin ((S.C B.D).r M)`.
   Here `PreservesUpper g r M` (`w247873`, [`P.M88588 41`](../Edition/P/MixedShimura/T/ThetaCoordinateSpecialSets.lean#L47)) is $\operatorname{Option}\{p:\operatorname{Fin} r\times\operatorname{Fin} r\mid p_1\le p_2\}\times((\operatorname{Fin} g\oplus\operatorname{Fin} g)\to\operatorname{Fin} M)$ ([`P.M64548 8–10`](../Edition/P/Siegel/S/SiegelThetaAndLieDomainFoundations.lean#L13-L15)).
   Bounding the subtype simply by $\operatorname{Fin} r\times\operatorname{Fin} r$, [`card_coords_le`](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L93-L95) (`w873003`, `P.M27493 87–89`) proves its cardinality is at most $(r^2+1)M^{g+g}$, and multiplying by $(S.C\,B.D).r(M)\le F(R_2)$ (from `nm.nm` at $R_2$, `P.M27493 122–123`) bounds the total coordinate count $b$ by $(r^2+1)M^{g+g}F(R_2)$.
   At `logT 9 g M` and $M\le R_2$, `hHeights` ([`P.M74800 117–118`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkReductionStatements.lean#L123-L124)) and `map_infinitesimal_action` ([`P.M34877 28–29`](../Edition/P/SpecialSubvarieties/S/SymplecticGrowthComponentBounds.lean#L34-L35)) give lower and upper cut-out transfers with $c(\delta)=F(\delta+R_2)$, while `all` ([`P.M34877 31–32`](../Edition/P/SpecialSubvarieties/S/SymplecticGrowthComponentBounds.lean#L37-L38), using `layeredSizeAtMost g r M R₂` from [`P.M28939 24`](../Edition/P/AdditionalResults/E/EffectiveOptimalSubvarietyInputs.lean#L29) and `IsBoundedContext B R₂`) supplies optimal bounds on $B.X(r)$ for `SpecialSet2 M ⊥` with $c'(\delta)=F(\delta+R_2)$.
   Passing $b+65536$ to `hReductionAux` ([`P.M34877 25–27`](../Edition/P/SpecialSubvarieties/S/SymplecticGrowthComponentBounds.lean#L31-L33)) yields `HasComponentBounds` for `D.trivialValue2` (which replaces $D.u$ by $\perp$, [`P.M38515 23`](../Edition/P/Shimura/M/MixedShimuraFrameFormsAndEmbeddings.lean#L28)) and $\Lambda$, with $C_0(\delta)=F(A(1,F(F(\delta+R_2)+R_2)+(b+65536))+R_2)$.
   Then `sat` (`ComponentBoundsDescend`, [`P.M74800 121`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkReductionStatements.lean#L127)) restores $D.u$ with the same $C_0$, and `hSatAux` (`ComponentBoundsTransfer`, [`P.M74800 122–123`](../Edition/P/SpecialSubvarieties/Z/ZilberPinkReductionStatements.lean#L128-L129)) passes from $\Lambda$ to $\Gamma$ at common bound $K=F(R+M)$ (using $s\le R\le K$, $65536\le R\le K$, `Small2 D K` via `small_mono28` and `Index2 D μ₀ Γ K` via `index_mono` at [line 125](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L125), `P.M27493 119`, plus monotonicity of $C_0$ at [line 126](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L126), `P.M27493 120`), producing $\delta\mapsto A(1,C_0(A(1,\delta+K))+K)$.
3. **Nineteen-step collapse to $\operatorname{ack}(26,\delta+s+1)$ ([lines 19–72](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L19-L72), `P.M27493 13–66`).**
   Define `L F x i a` to mean $a\le F^{[i]}(x)$ ([line 19](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L19), `P.M27493 13`).
   Under `MonotoneWithAckermannLowerBound F`, [`P.M27493 20–32`](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L26-L38) closes `L` under raising $i$, applying $F$ or $A(1,\cdot)$ ($i\mapsto i+1$), adding, multiplying or exponentiating ($\max(i,j)+1$, via $(y+3)^{y+3}\le A(1,y)\le F(y)$) and taking factorials ($i\mapsto i+1$ via $a!\le a^a$).
   [`iterate_bound_step`](../Edition/P/SpecialSubvarieties/A/AckermannGrowthIterateBounds.lean#L44-L46) (`w029068`, `P.M44305 38–40`) sends $R'$ at level $i$ to $E(k,R')$ at level $i+1$ whenever $R'\ge65536$ and $k\le999$.
   Setting $x=\delta+s+65536$, [`nested_A_one_le_ack_26`](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L46-L72) (`v952775`, `P.M27493 40–66`) assigns `L`-levels to each term: $\delta,65536,1$ at $0$; $R,g,r$ at $1$; $E(9,g+65536)$ at $3$; $M$ at $5$; $E(95,M)$ at $6$; $R_2$ and $K=F(R+M)$ at $7$; $b$ at $9$; $F(F(A(1,\delta+K)+R_2)+R_2)$ at $13$; and $A(1,C_0(A(1,\delta+K))+K)$ at $19$.
   By induction on $i$, [`fin`](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L39-L45) (`P.M27493 33–39`) gives $F^{[19]}(x)\le\operatorname{ack}(24,\delta+s+65536+19)$.
   Applying [`ack_add_le`](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L20-L23) (`w075445`, `P.M27493 14–17`), $\operatorname{ack}(m,n+k)\le\operatorname{ack}(m+k,n)$, gives
   $$
   \delta+s+65555\le2^{\delta+s+26}-3=\operatorname{ack}(3,\delta+s+23)\le\operatorname{ack}(26,\delta+s),
   $$
   so $\operatorname{ack}(24,\delta+s+65555)\le\operatorname{ack}(25,\operatorname{ack}(26,\delta+s))=\operatorname{ack}(26,\delta+s+1)$.
   Finally [`pow_bound_le_counting_bound`](../Edition/P/SpecialSubvarieties/A/AckermannIterateBounds.lean#L79-L80) (`w375114`, `P.M27493 73–74`) substitutes this upper bound.

## Which arithmetic assumptions are discharged

[`P.M06673 5–8`](../Edition/P/SpecialSubvarieties/C/CompatibleAnalyticInputAssembly.lean#L10-L13) supplies `w001137.both`. Its type in [`P.M50461 7–16`](../Edition/P/SpecialSubvarieties/U/UniformZetaAndFrobeniusHypotheses.lean#L12-L21) includes two uniform conclusions.

* For every number field $K$ there is a holomorphic, nowhere zero function on $\Re s>1/2$ agreeing with $(s-1)\zeta_K(s)$ on $\Re s>1$. The type asks for some common positive strip width, and the proof chooses $1/2$.
* For a Galois extension $L/K$ of number fields, $\sigma\in\operatorname{Gal}(L/K)$ and a positive integer $r$, there is a prime ideal $Q$ of $L$ with arithmetic Frobenius $\sigma$. The norm of the prime below $Q$ in $K$ is a rational prime $p\nmid r$ with
  $p\le ([L:\mathbb Q]+\log|\operatorname{disc}L|+\log r+2)^{24}$.

The source imports the analytic input through [`P.M85766 10`](../Edition/P/AuxiliaryBounds/S/StageHypothesesFromFieldCriterion.lean#L15) and [`P.M26845 17–22`](../Edition/P/AuxiliaryBounds/Q/QuantitativeFieldCriterionAssembly.lean#L22-L27).
[`P.M90265 12–16`](../Edition/P/SpecialSubvarieties/E/ExplicitFrobeniusCountFromStages.lean#L17-L21) provides the prime-counting estimate used in [`P.M45190 155–208`](../Edition/P/SpecialSubvarieties/E/EffectiveChebotarevPrimeCounting.lean#L160-L213).
The qualitative route weakens the fixed exponent to an existential one ([`P.M59422 4`](../Edition/P/SpecialSubvarieties/C/CombinedInputWithConstant.lean#L9-L11) and [`P.M53917 7–16`](../Edition/P/SpecialSubvarieties/Z/ZeroFreeRegionFrobeniusInputs.lean#L13-L23)). The effective results in [`P.M08372 7`](../Edition/P/SpecialSubvarieties/C/ClosedTwoVarietyResults.lean#L13) and [`P.M08372 19`](../Edition/P/SpecialSubvarieties/C/ClosedTwoVarietyResults.lean#L25) use the original package.
A caller of the public statement supplies neither arithmetic theorem.

Finally [`Statements.ZilberPinkConjectureDefinitions 16–24`](../Edition/Statements/ZilberPinkConjectureDefinitions.lean#L21-L29) converts the lattice and mixed data.
[`Statements.ZilberPinkConjectureDefinitions 182–199`](../Edition/Statements/ZilberPinkConjectureDefinitions.lean#L187-L204) combines the four equivalences, and [`Statements.ZilberPinkConjectureProvedC 1–6`](../Edition/Statements/ZilberPinkConjectureProvedC.lean#L7-L12) applies the reverse implication to the imported results.

To inspect the covering argument, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) from the repository root with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-zilber-pink P.M41482
python3 scripts/inventory.py --read . project-zilber-pink P.M41482 | cat -n | sed -n '34,74p'
```
