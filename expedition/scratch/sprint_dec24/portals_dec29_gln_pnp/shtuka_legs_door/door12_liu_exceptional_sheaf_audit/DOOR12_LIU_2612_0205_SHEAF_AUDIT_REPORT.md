# Door 12 · Jihao Liu, 2612.0205 v2 · The three sheaf obligations

**Stage 1 pre-audit · 29 December 2026 · function fields · §§10–12**

All three obligations pass **in the form actually used in Theorem 10.13 and Corollary 10.14**. The statements about an arbitrary diagonal, a literal infinite ULA object and arbitrary Gysin exchange would give different answers. The distinction matters even for two moving legs.

| Obligation | Classification | Decisive check |
|---|---|---|
| O1 · (10.11) | **PROVED_IN_PAPER** | Lemma 10.11(2) gives a global argument via the proper relative flag variety and an empty common zero locus. Lemma 10.10 and Corollary 10.5 supply its hypotheses. |
| O2 · (10.8)–(10.9) | **PROVED_IN_PAPER** | Set-up 10.1(3)–(8) tests the unit of the generic restriction adjunction on separated smooth charts. Lines 10526–10539 impose a column-finite convention. The chain projection is locally projective on its target. |
| O3 · (10.9) to (10.10) | **PROVED_IN_PAPER** | Step 4, lines 10645–10667, uses naturality between external products. The supported intermediate sheaf is a proper closed pushforward from a smooth factor. The earlier purity argument (10.5) is a different step. |

No additional restriction on the five exceptional types or on the residue characteristic comes from these three checks. These are local conclusions with Liu's inputs, including the given Hecke isomorphisms. The certificate at the end covers this pre-audit and the finite checks only. It does not establish Theorem 1.2, construct the input eigencomplexes, or verify the other global comparisons.

## 1. Text, line numbers and scope

The supplied file identifies the work as *Global Langlands reciprocity and functoriality over function fields*. Its local accompanying abstract, `jihaoliu_abs_2612.0205.txt`, identifies **liuXiv:2612.0205 v2**, revised 2026-12-29. I use that identifier and the supplied text, without assuming an arXiv posting. The public abstract was unavailable through the web reader. The downloaded PDF is watermarked. The checkable text identifier is SHA-256 `23825328496962aa35da4318274a97732f3a5342993135a5f48988f5d85440a2`.

**Verbatim extraction.** The two local appendices are part of this report. A five-digit source line number and one tab precede each unchanged source line, including blank lines. Numbers count LF only. Form feeds, the PDF text layer's broken mathematical layout, page furniture and overprinted characters remain in place. Removing the prefixes recovers the requested byte ranges. See the comparisons in [VERIFICATION.txt](VERIFICATION.txt).

* [Liu, Lemma 2.3 and §§10–12](LIU_V2_LF_EXTRACT.txt) contains 878–1022, 9187–10787, 10788–11652 and 11653–13997. The last range ends at the proof square, before Part 4. In what follows unqualified numbers refer to the original file `2612.0205_fulltext.txt`.
* [Neon §2.3(iii)](NEON_C3_III_LF_EXTRACT.txt) contains lines 216–219 of the specified Round-3B report. **This is the checklist.** Liu's own Lemma 2.3(3), 909–929 and 978–1022, concerns hyperspecial invariants of normalized parabolic induction and unramified twisting. Equation (2.3), 942–947, is a Haar integral. Neither contains a sheaf obligation.
* Neon 189–219 and 312–323 motivate the tests. The description of a product of doubled origins there is a toy. Door 5 §§2.1, 2.5–2.6, lines 209–216, 251–275, 277–309, are the basis for the final comparison. Door 9 is read as mathematical source, with no build. All citations to the supplied sources are local.

I use \(\Lambda=\overline{\mathbb Q}_\ell\). The PDF on p. 107, Set-up 10.1(3), has a bar that the text layer loses. Compare 478, 514–518 and 650–661. The nonzero rational scalars below already have inverses in \(\mathbb Q_\ell\). Other bars, duals, hats and differentials in this report are mathematical transcriptions, distinct from the literal appendices.

### What the argument must deliver

Theorem 1.2, 216–249, is functorial transfer for connected reductive groups over a global function field, with quasi-split target, admissible \(L\)-homomorphism and the stated Satake matching at unramified hyperspecial places. It is broader than this audit. The introduction at 375ff. and Part 3 at 9142–9186 preview the Chern argument. The proofs governing O1–O3 are in §10.

Here is the precise local problem. I write \(\mathcal G\) for the group scheme, \(G\) for the simple simply connected derived group of the split model and \(\widehat G\) for its dual.

| Lines | Input or inference |
|---|---|
| 9203–9213, 9249–9258 | \(S=\operatorname{Spec}A\) for an absolutely integrally closed rank-one valuation ring. The generic field is algebraically closed of characteristic zero, the residue field algebraically closed of characteristic zero or \(p>0\), and \(\ell\) is invertible. Write \(j,i\) for generic and special inclusions. Complexes on locally finitely presented stacks are bounded constructible after pullback to each quasi-compact smooth chart. ULA means ULA over \(S\) on smooth charts. |
| 9266–9295, 9576–9605 | Higgs fields are in \(\mathfrak g_E^\vee\otimes\omega\). The differential at \(o\) factors through the deformation class in \(H^1\) and Serre duality. Lemma 10.6 supplies smoothness, local finite presentation and affine diagonal for the bundle stack under its curve and group hypotheses. |
| 9607–9631, 9632–9679 | Proper flat curve with the stated nodal allowance, smooth schematic open \(C^\circ\) meeting the special fiber, smooth affine \(\mathcal G\), quasi-split pinned form on that open split by the finite étale \(\Delta\)-torsor \(\widetilde C^\circ\). Generic Satake kernels have no shift along the legs. Only positions from the derived group enter this part. |
| 9680–9687, 10428–10451 | \(F\) ULA, \(Y\) affine finitely presented over \(S\), smooth over \(\mathrm{Bun}_{\mathcal G}\), \(f(o)=0\), \(df_o\) induced by \(\phi\). The theorem further requires a smooth projective curve with geometrically connected fibers, generic Hecke eigenisomorphisms for every finite \(I\) and representation of \(\widehat G^I\), natural and compatible with tensors, permutations and fusion, with lisse eigenfactors extending over \(S\). Over the algebraic closure of \(k(C_s)\), \(\phi\) kills a Borel Lie algebra and is nonzero on every simple root line in the quotient. That Borel is not defined over \(k(C_s)\). |
| 10452–10505, 10510–10522, 10738–10784 | The open can be shrunk while meeting \(C_s\). Corollary 10.14 permits a possibly disconnected reductive \(Z/\Lambda\) acting compatibly on the lisse factors, and a linear functor on finite-dimensional \(Z\)-representations with (10.6). The theorem is the trivial-\(Z\) case. For the \(L\)-group variant one requires the tautological finite-quotient action. Step 6 uses induction and the identity idempotent of \(\mathcal O(\Delta^I)\), (10.12). |

The target is \(K_W=\mathrm{van}_f(F_W)_o=0\). In 9249–9254 Liu defines
\[
 \mathrm{van}_X(B)=\operatorname{cofib}(i_X^*B\longrightarrow i_X^*Rj_{X*}j_X^*B),
 \qquad \mathrm{van}_f(B)=\mathrm{van}_{Y_0}(B|_{Y_0}),\quad Y_0=V(f).
\]
The specialization direction is the valuation base. The function first selects the hypersurface. This is crucial to O3.

## 2. O1 · Why the class vanishes globally

### Reading the proof in order

* **9372–9389, 9390–9423.** Set-up 10.3 works over an algebraically closed field of positive characteristic on a smooth projective connected curve, an open split by a finite étale cover, an adjoint torsor, a line bundle and the stated regular simple-line condition. Lemma 10.4(1) works in every characteristic. A different Borel has a Bruhat representative with a negative simple root line carried into its Lie algebra modulo the original Borel, contradicting the condition. This concerns characters of the torus, with no need to differentiate a weight in bad characteristic.
* **9424–9467, 9468–9530.** Uniqueness forces purely inseparable field of definition. A separable splitting cover cannot rationalize the Borel. Glue any finite collection of lattices giving zeros to an extension of the torsor, subtract those zeros and add a fixed pole divisor, obtaining \(L_N\). If \(\deg L_N<\min(0,2-2g)\), pull back to the least purely inseparable level \(r\ge1\) defining the Borel. Each simple negative-root line has degree at most \(p^r\deg L_N\). All negative-root quotients have degree strictly below \(\deg T_{C_r}\) by (10.1). The differential of the section is vertical, then zero by the filtration. Over the perfect constant field the section descends one level, a contradiction. Thus the number of such points is bounded.
* **9531–9561, 9562–9569, 9799–9833, 10559–10571.** Corollary 10.5 quantifies over algebraically closed extensions and all lattices. A transcendental point has infinite automorphism orbit. Embed witnesses for constant points into a common algebraically closed extension to get simultaneous finiteness. Properness of the closed incidence of annihilated Borels supplies a Borel in each regular special fiber. Step 2 excludes characteristic-zero residue by uniqueness and perfectness. Lemma 10.9 picks the affine coordinate open above the good set. These steps justify “any geometric point” below.
* **9296–9358, 9835–9859, 9871–9938, 9939–9960, 9962–10013.** Lemma 10.10 is proved here. The bounded chains permit finite jets on a thickening of the sum of site graphs, a finite flat divisor even when graphs repeat. Clearing poles by \(\tau^b\) and reducing modulo \(\tau^b\) gives sections of vector bundles. Their common zero set is closed. On its reduction the sections vanish identically and division by the non-zero-divisor \(\tau^b\) gives actual evaluations. For a pole at stage \(h\), varying the preceding chain by the smooth jet group gives the two smooth arrows of Lemma 10.2(1), with equal generic kernels by jet equivariance. Triviality of every residue pairing with the local lattice, including every power of the local parameter times a test vector, would imply regularity. A pole therefore gives a nonzero fiber derivative. The other projection restricted to the hypersurface is smooth near that point, giving zero cofiber. The argument takes place in a separated chain chart and an étale scheme neighborhood of the auxiliary space.
* **10123–10133, 10228–10277, 10666–10706.** Place plus steps in decreasing order, then the marker \(x_0\), then minus steps in increasing order. Changing the sign of \(i\) is allowed only away from equality with any earlier site. Orders inside each coincident block agree, and different blocks have disjoint graphs locally. Formal gluing gives the cocycle, the end torsors, kernels and the closed regularity locus. The middle torsor \(E\) need not glue. Its germ at \(x_0\) does, which identifies \(E(x_0)\) and the evaluations of \(\phi\). The differential \(dt\) trivializes the remaining line factor. The modification on the disc at \(x_0\) is one of the lattices covered above, even for collisions.

### Lemma 10.11, including the trace step

At 10024–10035 and 10043–10048 the hypothesis expressly reads “algebraic space of finite type over k, not necessarily separated”. The field is algebraically closed, \(\ell\) invertible, the Lie algebra is that of a split reductive group with simply connected derived group \(G\), and \(E\) is a \(G^{ad}\)-torsor. Put \(m=|\Phi|\). The required class is
\[
 c_m(\mathfrak g_E)\in H^{2m}(X,\Lambda(m)).
\]
It is generally below the rank of the adjoint bundle. Part (2) requires a section of the **dual** nonzero at every geometric point and annihilating a Borel Lie algebra there. The choice of Borel may vary.

**10050–10071.** Set \(q:P=E/B^{ad}\to X\), \(N=m/2\), \(c=c_1(\omega_{P/X}^{-1})\). This is a smooth proper flag bundle. Properness here is relative to \(X\). To check the trace with no separatedness assumption on \(X/k\), take an étale atlas trivializing the torsor. Proper base change for algebraic spaces ([Stacks, Theorem 84.4.6](https://stacks.math.columbia.edu/tag/0DFW)) identifies the cohomology sheaves on these charts with the flag cohomology, first at finite coefficients. There is nothing above degree \(2N\). Fiber degree identifies \(R^{2N}q_*\Lambda(N)\) with \(\Lambda_X\), since flag automorphisms preserve the class of a point. These identifications descend and are compatible at the torsion levels, hence for the rational coefficient system. In particular one can construct the required trace by the top truncation
\[
 Rq_*\Lambda_P(N)[2N]\longrightarrow R^{2N}q_*\Lambda(N)\simeq\Lambda_X .
\]
Cup with \(c^N\) followed by this trace on the unit is an endomorphism of \(\Lambda_X\), hence a degree-zero section. On each geometric fiber it is \(d=\deg(c^N)>0\) by ampleness of the anticanonical bundle of the flag variety. This proves the equality globally in degree zero. By the projection formula the composite on all cohomology is \(a\mapsto d a\). Dividing by \(d\) splits pullback. The map \(E/T^{ad}\to P\) has affine-space fiber \(B^{ad}/T^{ad}\) and is étale locally a product. Homotopy invariance gives the unit isomorphism on the constant sheaf there, hence globally. This proves injectivity to the torus reduction. Simply checking the vanishing of a positive-degree class on the atlas would have been insufficient.

**10050–10056, 10073–10103.** On that reduction the zero weight part is trivial and
\[
 \mathfrak g_E=(\operatorname{Lie}T\otimes\mathcal O)\oplus
 \bigoplus_{\beta\in\Phi} L_\beta,\qquad
 c_m(\mathfrak g_E)=\prod_\beta c_1(L_\beta).
\]
If all root components \(s_\beta\in L_\beta^{-1}\) of the dual section vanish at one geometric point, the form is torus fixed. The nonempty closed projective set of Borels annihilated there is stable under the torus, hence has a fixed point. Equivalently, take a regular cocharacter and its limit on that set. The resulting Borel contains \(T\). The toral component must vanish too, contradicting nonvanishing. This argument uses the original maximal torus in the reductive group, without identifying Lie algebras through a possibly inseparable central isogeny.

Thus \(\bigcap Z(s_\beta)=\varnothing\). Localization lifts each \(c_1(L_\beta)\) to cohomology supported on \(Z(s_\beta)\), since \(s_\beta\) trivializes the dual off that set. Cup with supports lands in the cohomology of the empty support. Alternatively the tuple is a nowhere-zero section of the rank-\(m\) sum of dual root lines, giving a trivial line subbundle and zero top Chern class. Both arguments take place on the whole torus reduction, so injectivity settles the original space.

**10668–10706.** Substitute \(X=(\mathrm{Reg}_\phi)_{\mathrm{red}}\subset\mathrm{Ch}_o\). This is finite type over \(k(s)\), covered by finitely many finite-type charts. With \(u\) the closed inclusion, \(B_o\) vanishes off \(X\), so localization and nilpotent invariance give \(B_o\simeq u_*u^*B_o\). The class on \(\mathrm{Ch}_o\) acts by the pushforward of its restriction on \(u^*B_o\). That restriction is zero by (10.11), lines 10680–10685. Its direct image \(A_s\) is zero. This is an ordinary class restricted to a support. No diagonal of \(X\) is pushed forward.


### Counterexample search · the ordinary doubled diagonal

Work over an algebraically closed field, taking characteristic zero for the explicit trace-pairing example. Write \(X_r\) for \(r\) copies of \(\mathbb A^1\) identified along \(\mathbb G_m\), and \(X=X_2\). Write \(\mathbb L=[\mathbb A^1]\). The classes below are scissors classes **by separated strata** in \(K_0(\mathrm{Var}_k)\), so they also make sense when the convention for varieties requires separatedness.

In \(X^2\) the four affine charts have common formula \(x-y=0\) for the scheme-theoretic closure \(Z=X\times_{\mathbb A^1} X\). On a mixed chart the diagonal itself has \(x=y\ne0\). The quotient by \(x-y\) is \(k[t]\), with no \(t\)-torsion, so saturation adds exactly the reduced origin of each mixed chart. Thus \(\Delta X=X_2\) is open in \(Z=X_4\) and closed in the complement of the two mixed corners. On \(x=0\) through either mixed corner the closure has local intersection ring \(k[x,y]_{(x,y)}/(x-y,x)=k\). The image contributes zero there. The closure has a nonzero local fundamental class, with multiplicity one, but its ordinary divisor class is zero since it is principal. One cannot use a global closed-immersion Gysin for \(\Delta\). On the common open where it is closed the normal line is trivial, with zero first Chern class.

| Space | Scissors class | Ordinary \(H^0,H^1,H^2\) | \(H_c^0,H_c^1,H_c^2\) | \(\chi_c\) |
|---|---|---|---|---|
| \(\Delta X\) | \(\mathbb L+1\) | \(\Lambda,0,\Lambda(-1)\) | \(\Lambda,0,\Lambda(-1)\) | 2 |
| \(Z\) | \(\mathbb L+3\) | \(\Lambda,0,\Lambda(-1)^3\) | \(\Lambda^3,0,\Lambda(-1)\) | 4 |
| \(Z\setminus\Delta X\) | \(2\) | \(\Lambda^2,0,0\) | \(\Lambda^2,0,0\) | 2 |

The compact convention here is derived compact support by open-cover gluing of the separated charts, equivalently the dual of ordinary cohomology of the smooth dualizing complex in this example. It is important to specify this for nonseparated spaces. Each additional chart overlaps the preceding union in \(\mathbb G_m\). For ordinary Mayer–Vietoris the degree-zero difference map \(\Lambda^r\to\Lambda^{r-1}\) has rows \(e_1-e_j\), and \(H^1(\mathbb G_m)=\Lambda(-1)\) contributes one degree-two generator per gluing. For compact gluing the degree-two map reverses by trace and is injective. The \(r-1\) copies of \(H_c^1(\mathbb G_m)=\Lambda\) give the degree-zero term. All omitted degrees vanish. In particular \(H_c^0\) here should not be read as ordinary global locally constant functions with a naive support condition.

At either mixed corner \(\Delta_!\Lambda\) has zero stalk, \(\Lambda_Z\) has stalk \(\Lambda\), and \(R\Delta_*\Lambda\) has cohomology \(\Lambda,\Lambda(-1)\) in degrees 0 and 1 from the punctured strict local smooth curve. At either equal corner all three give \(\Lambda\) in degree zero. These are real boundary differences.

**A test of the actual hypothesis with room for nonvanishing.** Localization on \(X\) has residue map from \(H^1(\mathbb G_m,\Lambda(1))\) to the two origin classes given by \((1,1)\), the divisor of \(t\). Thus \([+]= -[-]\ne0\). On \(X^2\) let \(a,b\) denote the two pullbacks of \([+]\). Then \(a^2=b^2=0\), \(ab\ne0\) by Künneth (also obtained by iterating the chart triangles). Use the adjoint torus of \(\mathrm{SL}_2\), whose root character is primitive there. For the root line \(L=\mathcal O(2[+])\) pulled back from the first factor take the associated \(\mathrm{PGL}_2\)-torsor. The trace pairing identifies the adjoint bundle and its dual. Choose sections of \(L,L^{-1}\) with divisors \(2[+],2[-]\) and product \(t^2\), using \(\mathrm{div}(t)=[+]+[-]\). With the second section negated the traceless matrix in the two charts is
\[
 \begin{pmatrix}t&t^u\\-t^v&-t\end{pmatrix},\qquad (u,v)=(2,0),(0,2).
\]
Its square vanishes and it has rank one everywhere. In a basis adapted to the kernel it is strictly upper triangular, so its trace pairing kills the upper triangular Borel. Indeed \(c_2=(2a)(-2a)=0\), also at mixed origins. As a negative control take \(c_1(L)=a-b\) using the difference of the two pullbacks and a constant nonzero semisimple toral form. The Borel hypothesis fails and \(c_2=-(a-b)^2=2ab\ne0\). This class vanishes on every product affine chart. It demonstrates exactly why the global part of Lemma 10.11 is needed.


## 3. O2 · Generic extension, chain projection and finite columns

### The actual theorem and its extension

**9210–9247.** [Hansen–Scholze, *Relative perversity*, pp. 633, 642–649, especially Theorem 4.1 and Corollary 4.2](https://pure.mpg.de/pubman/item/item_3561443_1/component/file_3561445/Hansen-Scholze_Relative%2Bperversity_2023.pdf#page=18) use a separated scheme of finite presentation over the spectrum of an absolutely integrally closed valuation ring in Theorem 4.1. Its settings are (B) and (C). Setting (C) includes an algebraic extension of \(\mathbb Q_\ell\) with constructibility in the sense of a dualizable restriction on a constructible stratification. The inverse is \(Rj_*\) in the pro-étale formalism. The paragraph after Proposition 3.3 extends smooth pullback and proper pushforward stability to (B),(C). Proposition 3.4(ii) includes biduality for ULA objects. Corollary 4.2 gives constructibility, duality and external products. Theorem 4.1 alone makes no assertion about unrestricted infinite matrices or stacks.

Here is the descent implicit in Set-up 10.1(5)–(8).

1. Use affine smooth charts \(U\) of a locally finitely presented stack over \(S\). An affine such \(U\) is separated of finite presentation over the affine base. Refine overlaps by affine smooth charts as well. Constructibility and ULA are tested on these charts. For a quasi-compact smooth chart only finitely many affine pieces are needed to bound the amplitude. The rank-one assumption also makes the generic open principal, \(D(a)\) for \(0\ne a\in\mathfrak m_A\).
2. On a smooth map \(v:U'\to U\) of the separated charts, the natural comparison \(v^*Rj_{U*}M\to Rj_{U'*}v_\eta^*M\) is an isomorphism. Both sides are ULA by smooth stability and Theorem 4.1, and the map restricts to the identity. Thus one can even derive the smooth comparison used here directly from the separated theorem. The maps are the canonical adjunction maps and are compatible with composition.
3. Apply this to a smooth presentation and its iterated overlaps, taking affine refinements as needed. The chartwise right adjoints assemble by smooth descent of cartesian complexes. Equivalently, the generic restriction adjunction descends by taking the limit of the adjunctions on this presentation, using the smooth comparisons for the face maps. The unit \(B\to Rj_*j^*B\) for ULA \(B\) and counit for generic \(M\) are isomorphisms on the cover, hence globally. Alternatively the identity on the generic fiber determines the descent equivalences and their coherences by full faithfulness on every separated refinement. This uses descent of complexes and mapping spaces. Merely testing equality of two derived morphisms after restricting them to opens would be unsafe.
4. Consequently restriction identifies Hom groups globally by adjunction as at 9222–9236. A finite-rank lisse sheaf is dualizable, so tensoring through \(Rj_*\) is valid by the projection formula for a dualizable factor. The unit criterion then gives 9243–9247. Proper, scheme-representable pushforward of finite presentation may likewise be tested on affine smooth charts of the target. There the source is separated of finite presentation over \(S\) by composition. This proves exactly the stability used in 9214–9217.

No quasi-compactness of the entire bundle stack is needed. In particular \(Y\), \(\mathrm{Ch}\) and \(Y\times_S D^m\) in (10.8) admit finite affine covers. The full-faithfulness step in (10.9) already concerns schemes.

### Why \(\pi\) is eligible

**9727–9776, 9786–9798, 10123–10133, 10228–10277, 10583–10618.** In one sign chart, each step is a bounded modification in a closed Schubert variety of the split affine Grassmannian, projective and finitely presented as in Set-up 10.8(11)–(14). The formal disc is split at the chosen site. A trivialization of the initial torsor for that step exists étale locally, by smoothness and lifting along infinitesimal thickenings. A faithful representation bounds a variable lattice between \(\tau^N E_0(Q)\) and \(\tau^{-N}E_0(Q)\). Its quotient modulo the lower bound is a subbundle of the finite Grassmannian model, checked by fiberwise injectivity. The reduction is determined by this modification because the group is closed in the general linear group and agreement off the Cartier divisor extends by schematic density. This gives the proper monomorphism of 9791–9796, hence a closed immersion ([Stacks, Tag 04XV](https://stacks.math.columbia.edu/tag/04XV)). Even just the étale-local Schubert model suffices for properness and finite presentation.

Iterate the construction. The sign charts form a Zariski open cover of the target. The actual identifications on intersections described in §2 above glue schemes over these opens. Thus \(\pi:\mathrm{Ch}\to Y\times_S D^m\) is representable by schemes, proper and of finite presentation, all local on this target. Neither absolute separatedness of the target nor descent of one relatively ample line bundle is required. Base change to \(Y_0\) preserves the properties. The generic tensor on each chain space has a unique ULA extension by the preceding argument. No special-fiber smoothness of a Schubert variety is assumed.


### The formal eigenobject

**10470–10492, 10526–10550.** The key sentence at 10536–10539 is “All functors are applied to R summand by summand”. For an additive category \(\mathscr C\) Liu uses
\[
 R=\mathop{\bigoplus}^{\rm formal}_{W'} F_{W'}\otimes (W')^\vee,\qquad
 \mathrm{Hom}_{\rm formal}((B_a),(C_b))
   =\prod_a\bigoplus_b\mathrm{Hom}_{\mathscr C}(B_a,C_b).
\]
A column of a composite is supported in a finite union of finite sets. Identities, associativity, equality, and extension of isomorphisms follow column by column. The product of the direct sums of the compared Hom isomorphisms is an isomorphism. Functors needed here are additive covariant functors, including the exact specialization cofiber in a derived enhancement. This argument requires no triangulated structure on arbitrary formal sums.

For fixed \(W\) and finite-rank lisse \(U=V'_\rho\), the algebraic \(Z\)-module \(W\otimes U\) has finite isotypic decomposition on each connected piece. There are finitely many pieces on the leg opens used. Locally constant transition maps are \(Z\)-linear. In characteristic zero reductivity gives \(\mathcal O(Z)=\bigoplus_{W'}W'\otimes(W')^\vee\) for the left action. The change of variables \(h(z)\mapsto z^{-1}h(z)\) takes the diagonal action to left translation alone, with inverse \(h'(z)\mapsto zh'(z)\). Matrix coefficients and those of inversion are regular. Either transformation sends each finite input block to a finite sum of blocks, by applying it to a basis. Naturality makes this compatible with monodromy and tensors. Thus (10.6) really yields (10.7) in the displayed category, in both directions.

**10583–10637.** After the chain convolution and projection formula over \(\eta\),
\[
 R\pi_*B \simeq R|_Y\boxtimes\mathrm{pr}^*\mathcal V^{\boxtimes m}
 \tag{10.8}
\]
uses ULA extension on each entry. On the right smooth projection onto \(Y\) and the lisse leg factor preserve ULA. On the left use properness. The two sides of (10.9) are morphisms between these ULA terms with shift and twist. Uniqueness applies to the morphisms, independent of whether one uses intermediate objects in their factorizations.

**10646–10651, 10707–10730.** For the final contradiction one can stay entirely in finite blocks. Any nonzero cohomology of \(K\) is witnessed in one \(K_{W'}\otimes (W')^\vee\). Over a field the latter splits off \(\Lambda[-j]\) in that degree, by choosing cycles and complements. Include and project this block in (10.10). This gives \(\mathrm{gys}(e_\rho)=0\) if \(A_s=0\). There is no move of \(R\mathcal Hom\) or duality through the formal sum.

### Counterexamples to larger assertions

* **A genuine infinite direct sum on a point.** With \(V=\bigoplus_{n\ge1}\Lambda e_n\), degree-zero \(R\mathrm{Hom}(V,\Lambda)\) is \(\prod_n\Lambda\), containing the all-ones functional. Finite-support sequences form a proper subspace. A linear functional on the product which kills that subspace and sends the all-ones sequence to 1 exists by extending a basis of the quotient. It cannot be evaluation at a vector of \(V\), as testing on each coordinate vector would make that vector zero. Thus algebraic biduality fails. Also any coevaluation in \(V\otimes V^\vee\) would give a finite-rank identity. Even over a point this sum lies outside constructible ULA duality. The argument concerns the algebraic vector-space model. It does not identify all topological or completed duals with algebraic duals.
* **Unbounded shifts.** \(C=\bigoplus_{i\ge0}\Lambda[-i]\) has one-dimensional cohomology in each nonnegative degree, and fails boundedness on the point. Its graded bidual can still agree degreewise. The identity in \(H^0R\mathrm{Hom}(C,C)=\prod_{i\ge0}\Lambda\) cannot arise from a finite-support degree-zero tensor in \(C^\vee\otimes C\). In contrast, a family locally finite on every quasi-compact smooth chart has a genuine sum tested there by finite sums.
* **A base-change failure with an actual infinite family.** Use ordinary étale sheaves of rational vector spaces, \(T=\mathbb A^1_{\mathbb C}\), and \(p:\coprod_{n\ge1}\{n\}\to T\). Let \(F_n\) be the constant line on component \(n\), extended by zero. Each \(p_*F_n\) is a skyscraper and satisfies base change. Yet \(p_*(\bigoplus_n F_n)=\prod_n p_*F_n\) has nonzero stalk at a geometric generic point. The section with value 1 on every component survives every pointed étale neighborhood, whose open image contains all but finitely many integers. The generic pullback of \(p\) has empty source, so the base-change target is zero. This already fails in degree zero. Here the source family is locally finite, while the map is non-quasi-compact and nonproper. Stalk pullback itself commutes with sheaf coproducts. The Hom example alone would not have exhibited this base-change failure.
* **Finite tests.** The oracle checks ranks, cohomological windows, tails, and inverse column-finite shears \(e_i\mapsto e_i\pm e_0/i\) for \(i>0\), fixing \(e_0\). An infinite first row causes no issue. The proofs above decide the infinite cases.


## 4. O3 · Which collision, which purity, which exchange?

### 4.1 The support projector

**9689–9728, 10104–10115, 10196–10227.** Put \(U=\widetilde C^\flat\), affine smooth of relative dimension one, with connected nonempty fibers and étale coordinate \(t\). The open \(X_m\subset U^{m+1}\) removes equalities \(x_i=\varsigma x_j\) for \(i\ne j\) and \(1\ne\varsigma\in\Delta\). The torsor action is free. The total diagonal \(T\simeq U\) survives, and sites with the same image downstairs coincide. Set
\[
 L_i=\bigcup_{0\le j<i}\{x_i=x_j\},\quad
 D(i)=X_m^+\cup_{X_m-L_i}X_m^-,\quad
 D^m=\prod_{X_m,\,i=1}^{m}D(i).
\]
Each chart is an open copy of \(X_m\). The map \(\mathrm{pr}:D^m\to X_m\) is étale and may be nonseparated. Each fold through the minus chart is étale too, as seen on the open charts. For the projection \(\mathrm{pr}_i:D^m\to D(i)\), the preimage of the complement of the minus copy is the closed \(L_i^+\). The intersection of all \(L_i^+\) as supports is \(T^+\), by induction from \(x_1=x_0\). It lies in the all-plus chart. More precisely, the divisors
\[
 N_i=\mathrm{pr}_i^{-1}\bigl(\{x_i=x_0\}\text{ in the plus copy of }D(i)\bigr)
\]
are closed since \(\{x_i=x_0\}\subset L_i\). Their scheme intersection is \(T^+\). The inclusion \(a:T^+\hookrightarrow D^m\) is a closed immersion, also seen on the cover by the plus chart and the complement of this closed set. It is a smooth pair over \(S\) of relative codimension \(m\). It is unrelated to closedness of the absolute diagonal of \(D^m\).

For bounded-below \(H\) on \(X_m\) or a geometric fiber, restriction to the minus copy splits by pullback. The fiber is local cohomology on the closed complement, computed in the plus chart by excision. Thus the operator \(1-\mathrm{fold}_i^*\) selects that fiber. Applying this successively, étale base change transports the other doubles and
\(R\underline\Gamma_A R\underline\Gamma_B=R\underline\Gamma_{A\cap B}\)
by localization. In commuting support and direct image one uses the **inverse image** of the support upstairs, as follows also by restricting to the complementary open. Consequently (10.4) is
\[
 R\mathrm{pr}_*\mathrm{pr}^*H\simeq
 \bigoplus_{I\subset[1,m]}R\underline\Gamma_{L_I}H,\qquad
 L_I=\bigcap_{i\in I}L_i,\quad L_\varnothing=X_m .
\]
The product \(P=\prod_i(1-\mathrm{fold}_i^*)\) selects \(R\Gamma_T(X_m,H)\) after global sections. Its inclusion is split even for the nonseparated target. No purity of an individual union \(L_i\) enters.

**Adversarial reading of 10225–10227.** As a statement about supports \(L_1\cap\cdots\cap L_m=T\) is correct. The literal scheme equality with the reduced diagonal would be false. Étale locally at the diagonal set \(u_i=t_i-t_0\), \(u_0=0\). The reduced unions have equations
\[
 P_i=\prod_{j<i}(u_i-u_j).
\]
For \(m=2\) their ideal is \((u_1,u_2^2)\). In general each new equation is monic of degree \(i\) in \(u_i\). Successive polynomial division gives a basis \(\prod_i u_i^{a_i}\), \(0\le a_i<i\), of the transverse algebra, of length \(m!\). This thickening has the same open complement, so (10.4) is unchanged. The intersection multiplied in 10395 is instead \(\bigcap N_i\), with equations \(u_1,\ldots,u_m\) and length one. The factorial there comes from polarization. Multiplying by a second factorial would be an error.

### 4.2 The generic Satake step

**10134–10195, 10278–10310.** Lemma 10.12(3) is over an algebraically closed **characteristic-zero field**, with \(X\) separated of finite type smooth over \(X_m\) and \(E_0\) a torsor on the formal neighborhood of the sites. In Step 3 the choice \(X=Y_\eta\times (X_m)_\eta\) meets this by smoothness of \(Y/S\). Write \(\mathcal S=\mathrm{Sat}_{V^{\boxtimes m}}\), with \(V\) irreducible of highest weight \(2\varrho^\vee\). Locally trivialize \(E_0\) on the sum of graphs and lift. Proper convolution in each order has the same reduced image and the same fused kernel. On the distinct-site open the chain is determined by the pair of endpoints. Uniqueness of intermediate extension identifies the comparisons on the overlaps. The generic convolution statement is [Richarz 2014, Proposition 3.22, Theorem 3.24 and Corollary 3.27](https://pure.mpg.de/pubman/item/item_3121109_4/component/file_3121110/Richarz_A%2Bnew%2Bapproach_2014.pdf#page=16). The input is a finite family of equivariant one-leg ULA kernels, with the perverse leg shifts restored for the citation. On the coordinate line these are the constant-in-the-leg spreads of the spherical objects. A formal coordinate \(t-t(x)\) identifies the disc with that model. This is local along the collision blocks and does not require \(t\) to be globally injective.

For \(r:\mathrm{Hk}\to X_m\) the projected cup morphism is calculated by (10.4) with \(H=Rr_*R\mathcal Hom(\mathcal S,\mathcal S)(m)\), bounded below. Support adjunction gives
\(\mathrm{Hom}(\mathrm{diag}^*\mathcal S,\mathrm{diag}^!\mathcal S[2m](m))\).
No assertion of smoothness of \(\mathrm{Hk}\) is being made.

**10311–10355.** In (10.5) the specific morphism from \(\mathrm{diag}^*\mathcal S\) to \(\mathrm{diag}^!\mathcal S[2m](m)\) is cup with the base fundamental class. Here is why it is invertible.

1. Pull back the diagonal to the smooth \(X\). It is a smooth closed subscheme of codimension \(m\). In the ordered convolution tower, at every step choose a local trivialization of the preceding torsor on sufficiently many jets of the next graph. Smoothness permits étale-local choices on the preceding stage. The next step then has the fixed Schubert model and its sheaf is the corresponding equivariant kernel. Iterating gives an étale-local product over the base, with coefficient pulled from the Schubert factors, also when the sites coincide.
2. In this product the class acts in the smooth base factor. External product purity there, tensored with the unchanged geometric kernel, yields the asserted comparison. For example, one can apply Verdier duality on the product to reduce exceptional restriction to ordinary restriction on the base factor. Singular Schubert factors cause no application of absolute purity to a singular ambient pair.
3. Project back by the proper convolution morphism. Ordinary restriction commutes by proper base change and exceptional restriction by its dual, or by adjunction from base change for extension by zero. The projection formula transports the class itself. Invertibility is local. To identify \(e\) globally Liu additionally uses the connected diagonal, the coordinate, spherical semisimplicity and the étale descent for morphisms of perverse sheaves after removing a common shift, 10335–10355. In the trivial model the restriction is the constant spread of the kernel for \(V^{\otimes m}\). Endomorphisms of the simple spherical IC objects are scalars and distinct ones have no maps. This gives the \(\widehat G\)-endomorphisms on the multiplicities. On the twisted model equivariance and equality on the local perverse restrictions identify the same \(e\).

Thus (10.3) is \(P A=\mathrm{gys}(e)\). The step proved a purity isomorphism for this coefficient on the generic convolution model. It did not assert that all sheaves on a singular correspondence have this property.


### 4.3 Passage to the cofiber, with the supported term included

**10572–10582, 10617–10637.** Put \(D=D^m\), \(L=\mathrm{pr}^*\mathcal V^{\boxtimes m}\), where \(\mathcal V\) is the lisse factor attached to \(V\) on \(U\). Fusion identifies \(a^*L\) with \(\mathcal V^{\otimes m}\). A generic endomorphism of this lisse system extends by Set-up 10.1 on the smooth diagonal. The relative class of \(a\) exists over \(S\). Locally the \(m\) equations \(t_i-t_0\) are independent coordinates normal to the diagonal. One can form its supported class as the product of the \(m\) Cartier classes of \(N_i\). The equations stay regular and of the same codimension under base change in \(S\), including passage to \(s\), and after forming a product with \(Y_0\). This is the zero-excess case of [Riou, Exposé XVI, Proposition 2.3.2 and Theorem 2.3.3](https://numdam.org/item/AST_2014__363-364__301_0.pdf#page=13), also cited at 11264–11269 and 11349–11350. Equivalently use the relative coordinate Thom classes at finite levels and their compatible limit. No regularity of \(Y_0\) is necessary.

The convolution of (10.3) with \(R\) is performed over \(\eta\) first. The projection formula with supports transports \(A\) and the supported class, the étale folds commute by base change, and naturality with fusion transports \(e\) to \(\mathrm{id}_R\otimes e_\rho\). Both maps of (10.9) exist over \(S\) on the ULA terms of (10.8), so the generic equality implies the equality over \(S\). This occurs **before** restriction to \(Y_0\), where ULA may be lost.

**10645–10667.** Take one column, \(N=R|_{Y_0}\) in the finite sense. On \(Y_0\times_S D\), form
\[
 \theta_M:\mathrm{van}_{Y_0}(N)\boxtimes i_D^* M
 \ \longrightarrow\ \mathrm{van}_{Y_0\times D}(N\boxtimes M).
\]
Use the identity on the special term and on the nearby term restrict the canonical map
\[
 (Rj_{Y_0*}j_{Y_0}^*N)\boxtimes M
 \longrightarrow Rj_{Y_0\times D,*}
        \bigl((N\boxtimes M)_\eta\bigr).
\]
It is adjoint to the generic identity. The square with specialization units commutes by adjunction. Taking cofibers in the derived enhancement gives a transformation natural in every map of \(M\), including maps of nonzero cohomological degree after shifting.

| Term in lines 10654–10660 | Reason \(\theta\) is invertible |
|---|---|
| \(L\), or \(L[2m](m)\) | Projection \(Y_0\times_S D\to Y_0\) is smooth because \(D\to X_m\) is étale and \(X_m/S\) smooth. Smooth base change and finite lisse tensor compatibility give the comparison. |
| \(a_*H\) for shifted lisse \(H\) on \(T^+\), including \(a^*L\) | Let \(b=1\times a\). The projection formula gives \(N\boxtimes a_*H=b_*(N\boxtimes H)\). Both \(a,b\) are proper closed immersions of finite presentation. Proper base change on special terms and composition of the proper and generic direct images on nearby terms identify \(\theta_{a_*H}\) with \(b_{s*}\theta_H\) on the diagonal. There \(Y_0\times_S T^+\to Y_0\) is smooth. |

More explicitly, for proper \(b\) one uses \(Rj_* Rb_{\eta *}=Rb_* Rj'_*\) with the appropriate generic inclusions and \(i^*Rb_*=Rb_{s*}i'^*\). These are compatible with the unit defining the cofiber. This supplies the support step implicit in 10657–10658, using 9259–9263. The closed immersion is not being treated as smooth. As an independent check, on separated charts the external product comparison on nearby terms also follows from HS Corollary 4.2(iv) with the second factor ULA, including its closed pushforward.

The full leg morphism is
\[
  L\xrightarrow{\rm res} a_*a^* L
     \xrightarrow{a_*e_\rho} a_*a^*L
     \xrightarrow{[T^+]}\ L[2m](m).
\]
Naturality of \(\theta\) with the three arrows and invertibility at their endpoints identifies the specialized composite with precisely the same three special-fiber arrows tensored by \(\mathrm{id}_{\mathrm{van}(N)}\). In the last arrow use compatibility of the relative class just proved. This argument proves equality of morphisms globally, without inferring such equality from restrictions to an open cover.

On the left, \(Y_0\)-restriction first uses proper base change for \(\pi\). Then \(\mathrm{van}\) commutes with that proper pushforward, with étale folds and with the action of the class defined on the entire chain space, by 9258–9265. For the last assertion one may take the natural tensor comparison above on a single space for the maps \(\Lambda\to\Lambda(m)[2m]\). The restriction to \(o\) comes **after** forming the cofiber, with proper base change again. There is no invocation of smoothness of \(\{o\}\to Y_0\). This proves
\[
 P A_s=\mathrm{gys}(\mathrm{id}_K\otimes e_\rho):
 K\otimes L_s\longrightarrow K\otimes L_s[2m](m).
 \tag{10.10}
\]

**Negative controls.** Already three sites give the three distinct walls \(u_1=0,u_2=0,u_2-u_1=0\) in a two-dimensional normal slice. The full braid union is not simple normal crossings. Only the first two equations enter the star of collisions with \(x_0\). For general \(m\) their analogues have identity Jacobian in \(u_1,\ldots,u_m\), in every characteristic. Moreover an arbitrary complex supported on \(a\) need not satisfy (10.5), since \(a^!a_*H=a^*a_*H=H\), incompatible with the purity shift for a nonzero bounded \(H\) and \(m>0\). Arbitrary pullback does not commute with specialization either. On \(S\) the constant sheaf has zero cofiber, while on \(\operatorname{Spec}(A/(a_0))\) for a nonzero nonunit \(a_0\) the generic fiber is empty, giving cofiber \(\Lambda[1]\) on the special fiber. The oracle models this last failure and an even-shift external tensor square on two-term complexes. No general non-characteristic theorem for singular sheaves, nor any claim of normal crossings for all walls, is needed.


## 5. The scalar and the finite collision models

**10356–10367, 10375–10427.** With \(E_0\) trivial take the section \(q\) of \(\mathrm{Hk}\) twisting by \(2\varrho^\vee(x_1+\cdots+x_m)\). For a block of \(l\) coincident moving sites this is the open orbit of \(2l\varrho^\vee\). Convolution is an isomorphism there ([Richarz, paragraph preceding Corollary 5.3](https://pure.mpg.de/pubman/item/item_3121109_4/component/file_3121110/Richarz_A%2Bnew%2Bapproach_2014.pdf#page=24)). Thus on \(q\) one has the distinguished chain and a shifted rank-one kernel. Its pre-marker steps give
\[
 L_\beta\simeq\mathcal O_D\left(\pm\langle\beta,2\varrho^\vee\rangle\sum_i N_i\right),
 \quad
 P\,c_m(\mathfrak g_{E(x_0)})=
 \left(\prod_{\beta\in\Phi}2\,\mathrm{ht}(\beta)\right)m![T^+] .
\]
The sign convention disappears because \(m\) is even. Indeed \(\mathrm{fold}_i^*[N_i]=0\) and other divisor classes are fixed. Only words using every variable survive in degree \(m\). They are the \(m!\) permutations. The product of their divisor classes is the class of the transverse intersection. The open-orbit stalk sees just the unique Cartan constituent of highest weight \(2m\varrho^\vee\). No assertion of invertibility on the whole tensor product is needed.

**Normal-bundle check.** On \(T^+\) the relative normal bundle is \((T_{U/S})^{\oplus m}\), via differences with the \(x_0\) component. It is trivialized on this chart by \(t\). Its ordinary Euler class is zero for \(m>0\), compatible with zero ordinary self-intersection after restricting the supported class back to the diagonal. Its Thom class supplies the Gysin orientation. The nonzero **coefficient** comes from the moving root lines of the adjoint bundle paired with \(2\varrho^\vee\) and from polarization. An equivariant root Euler polynomial for the sum of nonzero weight spaces gives the root product. Attributing that polynomial to the geometric normal bundle would conflate two different bundles. In particular no principal \(\mathrm{SL}_2\) in residue characteristic \(p\) has to be constructed.

**10707–10730.** Purity in the smooth geometric special fiber identifies
\[
 H^0(T_s,\operatorname{End}(\mathcal V^{\otimes m}))
 \simeq H^{2m}_{T_s}((X_m)_s,\operatorname{End}(\mathcal V^{\boxtimes m})(m))
 \hookrightarrow H^{2m}(D_s,\operatorname{End}(L_s)(m)).
\]
The last arrow is split by (10.4). It realizes the leg Gysin map. If a block of \(K\) survives, (10.10) and \(A_s=0\) force \(e_\rho=0\). The Cartan factor survives under the tensor functor because the unit–duality–pairing composite has scalar its positive dimension. The following computation makes zero action on it impossible. This completes the contradiction.

### Exact checks over \(\mathbb Q\)

The [oracle](verify_door12_liu_sheaf_models.py) generates the roots by simple reflections with \(A_{ij}=\langle\alpha_j,\alpha_i^\vee\rangle\). It separately generates the coroots using \(A^\mathsf{t}\), sums the positive ones and tests the simple pairings. It compares the signed root product and the selected coefficient with a support-mask recursion on words and inclusion–exclusion \(\sum_{j=0}^m(-1)^{m-j}\binom mj j^d\) for \(1\le d\le m\).

| Type | \(m\) | Positive pairings | Product including negatives | \(e(\Phi)\) | Signed factorization |
|---|---:|---|---:|---:|---|
| \(A_1\) | 2 | 2 | −4 | −8 | \(-2^3\) |
| \(A_2\) | 6 | 2, 2, 4 | −256 | −184,320 | \(-2^{12}3^2 5\) |
| \(B_2\) | 8 | 2, 2, 4, 6 | 9,216 | 371,589,120 | \(2^{17}3^4 5\cdot7\) |
| \(G_2\) | 12 | 2, 2, 4, 6, 8, 10 | 58,982,400 | 28,252,663,971,840,000 | \(2^{28}3^7 5^4 7\cdot11\) |

For \(G_2\) the positive roots in short-first coordinates are \((1,0),(0,1),(1,1),(2,1),(3,1),(3,2)\). Six negative signs cancel. The paired product is \((2\cdot2\cdot4\cdot6\cdot8\cdot10)^2=2^{18}3^2 5^2\). Independently \(12!=479001600=2^{10}3^5 5^2 7\cdot11\). A nonzero integer stays a unit in \(\Lambda\) for every allowed \(p,\ell\), even when both divide it. Over \(\mathbb Z_\ell\) divisibility precludes division by that scalar. This alone proves no failure of a particular integral conclusion.

As a further regression the script generated \(m=48,72,126,240\) for \(F_4,E_6,E_7,E_8\), respectively. Signs and digit counts are \(+103,+165,-336,+754\), where the sign refers to the scalar. The signed-decimal hashes match the prefixes in Neon 209–212. The script does not enumerate \(2^{240}\) charts.

**Two different arrangements.** The rational root hyperplanes are kernels of roots in the cocharacter space. The oracle builds their lattice by canonical row spans of normals, computes Möbius values recursively and sums by dimension. The collision lattice is the partition lattice for the \(n\) labeled sites. A flat of block sizes \(b\) has dimension the number of blocks and Möbius value \(\prod_b(-1)^{b-1}(b-1)!\), with each block counted. Indeed the interval factors over blocks and the signed cycle count of permutations sums to zero on a block of size at least two. The script counts each size type with multiplicity, checks level sizes by the Stirling recurrence and verifies \(\chi_n(t)=\prod_{j=0}^{n-1}(t-j)\). Quotienting the common translation direction divides this polynomial by \(t\). These are local linear arrangements in characteristic zero, not the global cohomology of the curve configuration space.

| Type | Root flats by codimension | Root \(\chi(t)\) | Root projective \(\chi_c\) | Braid flats, \(m\) moving sites | Braid flats, \(m+1\) sites | All-site walls / rank | All-site projective \(\chi_c\) |
|---|---|---|---:|---:|---:|---|---:|
| \(A_1\) | 1,1 | \(t-1\) | 1 | 2 | 5 | 3 / 2 | −1 |
| \(A_2\) | 1,3,1 | \((t-1)(t-2)\) | −1 | 203 | 877 | 21 / 6 | −120 |
| \(B_2\) | 1,4,1 | \((t-1)(t-3)\) | −2 | 4,140 | 21,147 | 36 / 8 | −5,040 |
| \(G_2\) | 1,6,1 | \((t-1)(t-5)\) | −4 | 4,213,597 | 27,644,437 | 78 / 12 | −39,916,800 |

Inclusion–exclusion gives the affine complement class \(\chi(\mathbb L)\), hence affine \(\chi_c=\chi(1)=0\) throughout. The projectivized complement has Euler characteristic \((\chi(t)/(t-1))|_{t=1}=\chi'(1)\), by the corresponding projective flat sum. The full coefficient arrays and the one-fewer-site Euler numbers are in the receipt. The rank-12 star uses twelve of 78 walls for \(G_2\). Overlap orders are exhaustively compared for \(m=2,3,4,6\), with decorated partition counts also at \(m=8\). For \(m=12\) all sign choices on the total collision are checked, and the whole lattice is counted by types. The argument in §4.1 applies to every finite \(m\).


## 6. Downstream use in §§11–12

These paragraphs track the three obligations through the comparison, including the competing branch of the proof. They do not certify every auxiliary result in those sections.

| Lines | What is used and where the hypotheses enter |
|---|---|
| 10788–10928, 10929–11155 | Lemma 11.1 constructs \(J\) with connected center, including the extra central torus for \(E_6,E_7\). Lemma 11.2 treats forms killing finitely many nilradicals but no Borel Lie algebra. Equations (11.2)–(11.6) give an isolated regular modification with nonzero residue for a long-root coroot or a minuscule lift. |
| 11156–11245 | Lemma 11.3(1) takes smooth separated finite-presentation \(Y_0,Y_1,T,Z\), an étale map to a separated finite-presentation proper model over \(Y_1\), smooth arrows of equal relative dimension \(d\ge1\), matching ULA coefficients, \(f\) smooth along its zero fiber, an isolated relative critical point on the indicated fiber, and local vanishing in (1)(b). Parts (2),(3) use a **finite** direct-summand one-leg hypothesis. |
| 11246–11304, 11305–11372, 11373–11465 | (11.7) gives a natural comparison for any pullback and an isomorphism for smooth pullback. (11.8)–(11.9) apply the functor to a Gysin arrow then factor through support. The quadric calculation (11.10) uses \(c_d(N)=[(1+H)^d/(1+2H)]_d=(-1)^dH^d\). For (11.11) the pulled-back regular embedding retains codimension \(d\). The outside arrows are invertible by smooth projection and its section with identity composite. Invertibility of the middle arrow is unnecessary. (11.12)–(11.13) then use a finite flat local degree and trace. This separate argument does not presume arbitrary Gysin exchange. |
| 11466–11538, 11539–11608, 11609–11652 | Étale slices (11.14)–(11.15) of the two smooth projections, fixed-position differential (11.16) and moving-leg residue (11.17) produce the hypotheses. Extension of finite retracts by 10.1 and smooth pullback verify (1)(b). Step 8 selects the site and the needed representation or dual. |
| 11653–11761, 11762–12344, 12345–12663 | Set-up 12.1 distinguishes a mixed-characteristic smooth projective family, a characteristic-zero nodal family, and a single curve. In the first two cases \(S\) is obtained by integral closure of the complete DVR in an algebraic closure of its fraction field. Proposition 12.2 supplies the smooth affine model, including the vertical ideals and root filtration. Definition-Proposition 12.3 constructs the positive-extension family \(a\), coordinates indexed by simple-root orbits, and its automorphism family. These are different from the \(m\) moving sites. |
| 12664–12715, 12716–12861 | Definition 12.4 and Lemma 12.5 compute the equivariant total cofiber \(\mathcal W\) by (12.18)–(12.20) as successive cofibers of restrictions from 0 to 1. The filtration (12.21) is finite, indexed by cube vertices. The reduction (12.22) and specialization are natural. The base-change argument uses scaling equivariance for this particular functor. |
| 12862–12925, 12926–13044, 13045–13130 | Proposition 12.6 works on the affine finitely presented smooth chart with étale coordinates. Equation (12.23) is \(f=\sum_i t_i+\sum_j z_j y_j\). The partial derivatives in \(t_i\) are 1. Translation in \(y_j\) for \(z_j\ne0\) and torus motion for \(z=0,t_i\ne0\) use Lemma 10.2. Equation (12.28) identifies the remaining differentials with the affine space of fields \(\mathcal F_s\). |
| 13131–13172, 13213–13289, 13290–13496 | Lemma 12.7 gives a finite geometrically injective orbit map \(v\mapsto v\xi\). A killed Borel on each geometric generic component is unique with nonzero simple-line evaluations, (12.32). Descent (12.33) and extension of the coordinates, including (12.34)–(12.35) for the nontrivial diagram action, characterize the orbit. In residue characteristic zero this Borel is rational. |
| 13497–13564, 13565–13664, 13665–13710 | Proposition 12.8 takes finitely many relative perverse cohomologies on \(Y\). On these separated finite-presentation schemes [HS Theorems 6.1, 6.7](https://pure.mpg.de/pubman/item/item_3561443_1/component/file_3561445/Hansen-Scholze_Relative%2Bperversity_2023.pdf#page=26) apply since \(S\) is irreducible with just two points and constructible subsets have finitely many components. Smooth pullback with dimension shift gives the equivariance. (12.37)–(12.40) give constancy on the orbit. The generic equivalence is perverse exact by the fiber criterion and stability of truncations. The dual computation (12.41) also uses HS Corollary 4.2(iii) and Proposition 6.5 for the affine open immersion, the complement of a single equation in a finitely presented affine scheme. |
| 13711–13789, 13797–13843, 13849–13876 | (12.42)–(12.45) use equivariant hyperbolic localization on an affine scheme with a torus action. The generic inclusion is induced from \(S\), giving base change of the localization diagram. This is the distinct exchange of [Richarz 2019, Theorem 2.6, Proposition 3.1(i),(iv), Remark 3.2](https://arxiv.org/pdf/1611.01669#page=22). Lines 13769–13784 treat torsion then equivariant lattices and reduction. (12.46)–(12.47) give (12.36). On orbit support each perverse piece has compact cohomology concentrated in at most one degree. A nonzero bounded specialization defect tensored with \(\Lambda_0\) would have two distinct extreme nonzero degrees by 13510–13511. This forces the defect to vanish. |
| 13884–13938, 13939–13957, 13965–13997 | Theorem 12.9 assumes a ULA complex and an open meeting every component. Condition (a) is the étale-local one-leg finite retract. Condition (b) in the vertical case additionally requires 10.13(a) or 10.14. If some component has no killed Borel, (12.49) follows by 11.3(3). If every component has one but the point lies outside the orbit, 12.7 forces the vertical irrational-Borel case. **Only here**, at 13969–13970, is 10.13 or 10.14 invoked. Proposition 12.8(4) then gives the natural comparison (12.48), \(\mathcal W(a_s^* F_s)\simeq\mathcal W(a_\eta^*F_\eta)\). |

**Two scope corrections to Neon 219.** At 9202, 9262–9263, 10016 and 10795–10796 the references to Hu describe parallels or additional references. The support and isolated-modification proofs here are written out. Also (H2) occurs in the supplied text at 31900–31901, in Definition 24.5. Proposition 24.6, Step 10, 32398–32421, appeals to Claim 24.7 and (E1) for the trivial-modification normalization. That later verification is outside O1–O3. It is not an input to (10.9) under the explicitly assumed fusion data.

## 7. One operator comparison across the three settings

Door 5 lines 105–118, 209–216 and 251–309 describe the number-field axioms. The Door 9 references below are to the source file `../door9_logdet_g2_unification/LogDetG2ConeUnification.lean` as text, in particular lines 381–383, 481ff., 596ff., 636–650, 695ff., 1586–1592 and 1628ff. The four local ingredients below have different domains.

| Input or operator | Function-field role | What the number-field data would still need |
|---|---|---|
| Door 9 alternating \(\phi\), \(B_\phi=I_7\), and the rational stabilizer | A tensor constraint can specify a form of \(G_2\) after choosing a realization. The positive rational metric does not specify the split form over every field. Over an algebraically closed characteristic-zero field also impose determinant one or take the connected stabilizer, since scalar cube roots preserve the 3-form. | A compatible tensor realization with duals and idempotents on the representation spaces. The boxes of `ShtukaOf` are on the image algebra. Its scale change and Frobenius conjugation do not assert preservation of a 3-form on \(V\). |
| Fusion \(\mathrm{diag}^*\mathrm{Sat}_{V^{\boxtimes m}}\simeq\mathrm{Sat}_{V^{\otimes m}}\), Lemma 10.12(3) | The separated ordered convolution models extend through collisions. For \(G_2\), \(m=12\), \(V=V_{2\varrho^\vee}\) has dimension \(3^6=729\) by the Weyl dimension formula, far beyond the defining seven-dimensional representation. | A leg space admitting coincidences, Hecke kernels, tensor-compatible specialization to the diagonal, and a corresponding eigenaction. The strictly ordered real-leg chamber in the separate moving-leg model is contractible and excludes collisions. |
| **Projected Chern operator** \(P\,R\pi_*(c_{12}\cup-)=\mathrm{gys}(\mathrm{id}_R\otimes e_\rho)\), (10.9)–(10.10) | This is the missing collision detector. On the highest constituent \(V_{24\varrho^\vee}\) its coefficient is \(28\,252\,663\,971\,840\,000\). A split supported summand makes a nonzero action detectable. | An analogue of the proper chain correspondence, its intermediate evaluation bundle, a cohomology theory with supports, and a specialization cofiber with the established comparison. A scalar endomorphism by itself supplies none of these domains. |
| The comparison (12.48) | Controls a Whittaker total cofiber for an existing Hecke object, with the other branch from §11. | A construction of automorphic data and compatible Hecke or excursion actions from the number-field objects. Neither the local calculation nor a three-form produces that construction. |

A concrete distinction is visible in the oracle. Of the \(2^7\) diagonal signs, eight preserve all seven triples. The scalar \(2I\) acts trivially by conjugation on the image algebra and multiplies the alternating form by 8. This refutes recovering the tensor condition **from conjugation alone**. It is not a proposed global parameter satisfying every axiom. The dilation of the scale index in Axiom 4 is not scalar multiplication on the seven-dimensional representation.

## 8. Verification and limits

[VERIFICATION.txt](VERIFICATION.txt) records the three isolated invocations, the source digest, comparisons of the line extracts, and the complete reference output. R4 passed 3/3 with 4,994 bytes per run and stdout SHA-256 `fdde9cf645c3204dd585c108487296871587e0b9ec2ab0ea0dfcd80e5dbfe76d`. The oracle uses integer and rational arithmetic in the standard library. Its Betti computations take the line, punctured line, trace and localization maps as geometric inputs. Its finite cone calculations test linear identities. The geometric conclusions rest on the proofs above. The three local objections supply no counterexample to Liu's theorem. The remaining number-field comparison is conditional on additional geometry.

# VERDICT: DOOR12_LIU_SHEAF_AUDIT_CERTIFIED
