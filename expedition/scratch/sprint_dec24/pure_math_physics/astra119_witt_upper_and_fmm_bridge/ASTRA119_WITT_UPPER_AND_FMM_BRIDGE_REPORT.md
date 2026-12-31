# ASTRA119 · Witt carry and the lifting of multiplication schemes

## Results and scope

The unrestricted intervals obtained here are
\[
                 16\le L_2^*\le28,\qquad \boxed{13\le L_3^*\le32}.
\]
The ternary lower endpoint improves by one. More strongly, ternary cancellations with two mode dimensions bounded by 3 and 4 lift at every length, and a detected ternary pair of dimensions 4 and 4 has rank at least 9. No new unrestricted upper endpoint is claimed.

* **Order seven.** The binary minimum is **28** for actions nontrivial on each of the three factor spans, even allowing fixed terms. It is also 28 for free orbits. For actions nontrivial on at least one factor span the exact reduction is \(\min(28,L_2^*+6)\). Thus the numerical question with this weaker convention still depends on unrestricted progress. The specific diagonal search singled out by the referee has minimum 28. Sections 4–6 distinguish these statements.
* **Every binary scheme for \(2\times2\) multiplication lifts to the fixed standard tensor modulo four, at every length.** The independent rank-seven enumeration gives 36 unordered schemes. There are fixed-target failures for other tensors already in \(1\times2\times2\) at length one, or \(1\times3\times3\) at length two with a canonical bit target.
* **At rank 23** the Laderman vertex tested here is isolated. A second complete component has 384 vertices. All 385 lift modulo four. This leaves the existence of an obstructed vertex elsewhere undecided. The AlphaTensor binary \(4\times4\) and \(5\times5\) schemes at lengths 47 and 96 fail the fixed test. Section 8 compares larger target freedoms.

The [standalone verifier](verify_witt_upper_and_fmm_bridge.py) contains all new enumerations and all scheme data. The binary lower bound 16 and the earlier binary format exclusions are inputs from the [ASTRA118 report](../astra118_witt_carry_15_28_attack/ASTRA118_WITT_CARRY_15_28_REPORT.md) and [its verifier](../astra118_witt_carry_15_28_attack/verify_witt_carry_15_28.py). Their costly binary census is not rerun. The smaller ternary census, both endpoint constructions and the ternary diagonal test are replayed with code adapted from ASTRA118. I use the characteristic-independent pencil lemma proved in its §2. The [referee verdict](../AUDIT_QWEN119_WITT_CARRY_15_VERDICT.md) motivates §4.

## 1. The relative class

Let \(k=\mathbb F_p,\ R=\mathbb Z/p^2\), let \(V=A\otimes B\otimes C\) over \(k\), and use the corresponding free modules with chosen bases over \(R\). Write \(S=(u_i,v_i,w_i)_{i=1}^r\), \(F(S)=\sum u_i\otimes v_i\otimes w_i=\bar M\). With arbitrary factor lifts define
\[
 K_M(S)=(F(\hat S)-M)/p\in V,\qquad
 J_S=\sum_i(A v_i w_i+u_i B w_i+u_i v_i C).
\]
Juxtaposition denotes outer product. Division is the canonical identification \(pR\simeq k\). Changing the factors by \(p\) times arbitrary vectors adds exactly the image \(J_S\) to the residual, since products of two changes vanish. Thus the exact fixed-target obstruction is \([K_M]\in V/J_S\). It vanishes iff there is a lift with the given ordered reductions. This works for redundant decompositions too. A dual certificate is a form annihilating all three partials at every term and pairing nontrivially with \(K_M\). A failure excludes any integral lift reducing to those factors.

**Target changes.** For allowed displacements \(M+pD\) with \(D\) a linear space, use \(V/(J_S+D)\). For a union of cosets, test each offset separately. In particular the infinitesimal action
\[
 {\cal G}(N)=\{(X\otimes I\otimes I+I\otimes Y\otimes I+
 I\otimes I\otimes Z)N\}
\]
with independent endomorphisms satisfies \({\cal G}(\bar M)\subset J_S\). Coordinate changes reducing to identity buy no freedom. This includes diagonal mode signs at two. General mode changes that keep the given reductions must reduce into the stabilizer of \(\bar M\). For each residue stabilizer element \(g\), pick a lift \(G\) and test the offset \((GM-M)/p\) modulo \(J_S\). This is independent of the lift by the displayed inclusion. If each such element has a lift fixing \(M\), these tests all coincide. Simultaneously changing scheme and target by the same invertible maps always preserves liftability. Internal matrix basis changes lift exactly using inverses, as do the usual index permutations with transposes. Independent signs on individual nonzero standard coefficients at two are a different allowance, with displacement the coordinate space on that support.

**Free target summands.** Suppose \(M=F(P)\) over \(R\) with \(s\) prescribed pure terms. Concatenating \(S,-\bar P\) gives a cancellation of length \(r+s\) with class the image of \([K_M]\) in \(V/(J_S+J_{\bar P})\). A nonzero image implies \(r+s\ge L_p^*\), hence \(r\ge L_p^*-s\). Fixed success implies free success, and fixed failure implies the length inequality if \(J_{\bar P}\subset J_S\) or a detecting form also kills \(J_{\bar P}\). Below the threshold all fixed classes lie in \((J_S+J_{\bar P})/J_S\), of dimension \(\dim J_{\bar P}-\dim(J_{\bar P}\cap J_S)\). The implication from free success to fixed success fails in §7. For matrix multiplication \(s=mnp\). These tests concern one lifting step only.

For binary bit factors the first and second planes of a sum update by \(k\gets k\oplus(m\mathbin{\&}t),\ m\gets m\oplus t\) on adding column \(t\). This computes the actual second plane even when the first plane is nonzero. With target first plane \(m\) subtract its second plane by XOR. In any characteristic a fixed integral form lift gives a local value \(\hat\Phi(\hat u,\hat v,\hat w)/p\bmod p\) on its singular triples. It is independent of factor lifts by the partials. On a cancellation these values sum to the dual pairing, and a form lift change contributes zero in total.

## 2. Pair spaces and the new ternary bound

Minimize length, then dimension sum, within any stated downward-closed caps, passing to actual spans. Projecting out a detector radical preserves detection by factoring the form. Zero terms can be discarded. A proper zero subsum splits the pairing additively, so one piece would suffice. Two proportional pair columns can be merged by absorbing scalars and adding their remaining vectors. Partial vanishing and the divided evaluation persist by linearity with those pair lifts held equal. Thus each pair list has distinct projective entries, and the detector flattenings are injective. A full fiber in a pair span would give a detector radical.

For pair dimensions \(a,b\), pair span \(W\) of dimension \(r\), remaining dimension \(c\), length \(l\), one has
\[
 a+b-1\le r\le l-c,\qquad c\le ab-r.
\]
The \(c\) remaining rows are independent relations, and the detector embeds into \(W^\perp\). For the first inequality use any pure basis and join the indices in the support of each other pure point. Disconnection separates the cancellation into direct summands. For a connected component of \(s\) basis indices the sum of the two factor dimensions is at most \(s+1\). Indeed, when a pure sum joins \(q\) components, the nonzero partial matrices have ranks \(r_j\ge1\). If the two factor dimensions drop by \(u,v\) from their direct sums, concatenating minimal matrix factorizations gives factors of ranks at least \(\sum r_j-u,\sum r_j-v\). Their product has rank at least \(\sum r_j-u-v\), so purity forces \(u+v\ge q-1\). Induct from singletons. This argument also applies to binary tensor circuits in §5, without any detector.

For a pure basis \(P_i\) and each other pure point \(P=\sum s_iP_i\), fix integer product lifts. Put \(T(yz)=yB+Az\). The common system tested is
\[
 \frac{\sum\hat s_i\hat P_i-\hat P}{3}+\sum s_i d_i\in
 W+T(P),\qquad d_i\in T(P_i).
\]
The variables change the basis products. The two spaces on the right allow coefficient changes and changes of the target product. A solution therefore puts every pure point into one lifted free rank-\(r\) span, free by a unit minor. Restore all projective scales. Every remaining row relation can now be corrected by a multiple of three because the used pair columns span modulo three. Consistency excludes all detected tuples using this \(W\).

### Exhaustive cover

The six earlier rows in the order \((a,b,r)=(3,3,5),(3,3,6),(3,4,6),(3,4,7),(3,5,7),(4,4,7)\) use at least three additional pure points. They give respectively 82, 1,964, 808, 64,187, 5,391 and 8,936 consistent systems. The new rows use at least four additional points.

| Pair | Rank | Systems | Zero corrections suffice | Adjusted | Inconsistent |
|---|---:|---:|---:|---:|---:|
| 3,4 | 8 | 27,179 | 23,920 | 3,259 | 0 |
| 4,4 | 8 | 27,871 | 22,756 | 5,115 | 0 |

Counts are covers and can include equivalent spaces. Here are the details needed to check completeness.

1. Among pure bases and coordinate choices minimize the sorted left projective list, also allowing transposition for the new square row. Normalize first nonzero coordinate to one, order by reversed tuples. Successive independent directions must be units since the preceding span can be fixed pointwise. Remove one of each unit. In the code `left3` enumerates sorted extras, marking images under coordinate permutations, sign changes and unit exchanges \(v\mapsto v+x_i v_i(e_i-x)\) for \(x_i\ne0\). This sends \(x\) to \(e_i\) and the displaced unit's image becomes an extra. The first representative is attainable, even if marking uses only a subgroup. Repeated multiplicity \(b\) is excluded by the full-fiber condition. `better3` rejects an exchange of a basis position in a pure sum's support if the new left list in first independent coordinates admits an earlier representative. Such a replacement is a genuine pure basis.
2. For the earlier rows and for all-distinct left directions, `right3` sends successive independent right points to units. Previous dependent columns require diagonal rescalings to agree on the connected components of their supports. A new dependent column may have its first nonzero in each touched component made one, after which those components merge. This covers every ordered projective list.
3. For repeated left directions in rank eight, group equal directions in decreasing multiplicity. Only the right subspace in each group matters. `echelon` gives every subspace basis by omitting the last coordinate or adding a last pivot cleared at previous pivots. `spaces4` keys a space by all its projective points. Start with coordinate transvections. At a group use one representative per orbit under the preceding generators, recording transporters \(h_s\) from the starting space. An edge \(s\to u\) by \(g\) supplies the stabilizer \(h_u^{-1}gh_s\). Keeping up to twelve such generators suffices for coverage, since smaller subgroups only add cases. A basis change within a group preserves both \(W\) and its left list. Right lists of deficient span may be retained.
4. In the new square row the two largest fiber dimensions on either side cannot exceed the two largest left multiplicities lexicographically. Two distinct directions are independent. Bases of those two fibers extend to a pure basis and can be sent to the first two points, transposing if needed. Thus for multiplicities all one, or just one double, the right basis may have at most zero, respectively one, excess occurrence. This is the only early right-repeat pruning.
5. For every projective coefficient vector \(s\) of length eight, use a bit per right list. `planes` tabulates which right combinations are zero for all \(3^8\) coefficient strings by two disjoint sign planes and ternary addition. Each row of the sum has coefficients \(s_i y_{ij}\). Remove zero sums. At the first nonzero row test every later row against zero and both signs of that row. These disjoint tests give the precise left point of every pure sum. Apply exchange exclusions, count pure points by threshold masks, and propagate connectivity along their supports for seven passes. The earlier rows use the same tests with a relation table built by free coordinates. No assumption is made that the new pure basis occurs in the original tuple.
6. `solve3` checks independence and reconstructs each product and divided integer difference. It takes the annihilator of \(W+T(P)\) by descending-pivot elimination and back substitution. The resulting scalar equations share all basis correction variables. The constant occupies bit zero, so a pivot there detects inconsistency. The two sign planes encode \(+1,-1\) and exchange under negation.

### Consequences

The pencil lemma eliminates a mode of dimension at most two. Two dimensions three force \(5\le r\le6\). With those gone the other earlier rows rule out rank at most seven in the indicated caps by minimization. Under caps \(3,4\) this leaves only \(r=8,c=4\), which the first new row excludes. Under caps \(4,4,8\) the only remaining pair has dimensions \(4,4\), \(r=8,c\ge4\), so the second row applies. In both new rows \(l-r\ge4\) justifies the threshold. If \(l\le12\) then the dimension sum is at most 13. Starting with three requires \(3,5,5\), with rank at most seven on the first pair. Starting with four forces the first pair \(4,4\) of rank at most eight. This proves the new unrestricted bound.

## 3. Explicit endpoints

In binary index the seven coordinate positions by nonzero three-bit labels. For every nonzero \(x\in k^3\), let \(I_x\) be the three incident labels \(j\cdot x=0\) and \(m=\sum_{j\in I_x}e_j\). Take
\[
 (x,m,m),\qquad (x,e_j,m+e_j)\quad (j\in I_x).
\]
Their matrix sum is the incident diagonal, and each label sees a line summing to zero. The detector \(\sum_j(x\cdot j)y_jz_j\) has zero partials by incidence, the line relation and the disjoint fillers. The tangent rank is 146 of 147 and the half-dot evaluation is \(9\bmod 2\). Multiplication by a primitive element of \(\mathbb F_8\) on \(x\), with the contragredient permutation on both label sets, gives four free orbits. The verifier checks transport of the whole list.

In characteristic three take eight labels \(v_i=(1,0,-i), d_i=(1,-1,-i)\) for \(0\le i<3\), and \(h_t=(0,1,-t)\) for \(t=0,1\). Use the same diagonal form on these labels. The following table encodes vectors \(a\) in the label coordinates, with subscripts on \(d\) modulo three.

| \(x\) | \(a\) |
|---|---|
| \((i,0,1)\) | \(v_i-d_i-h_0\) |
| \((i,1,1)\) | \(-v_i+d_{i-1}+h_1\) |
| \((0,1,0)\) | \(\sum_i v_i\) |
| \((1,1,0)\) | \(-\sum_i d_i\) |

For support indicator \(m\) include \((x,m,a)\) and \((x,e_j,-a+a_je_j)\) for each supported label. The diagonal sums and the row and column relations prove cancellation and singularity. The one wrapped incidence gives divided value \(-1\bmod3\). The direct tangent ranks are 191 and 192 before and after appending the carry. This rechecks the prior upper endpoints. The non-diagonal ternary search here is the unrestricted small-pair search, without a symmetry assumption.

## 4. Repair of the diagonal order-seven exclusion

For the specific earlier \(4\times15\times15\) form use all nonzero four-bit labels. The action fixes the fourth bit of \(x\) and acts as in §3 on the others. A singular term has both supports in \(x^\perp\). The two moving first-vector orbits are disjoint, one with fourth bit zero and one with fourth bit one. An invariant list below 28 has at most three terms at each moving \(x\). Arbitrary additional terms at the fixed point 8 contribute zero to the divided evaluation.

If no first vector moves, every divided evaluation vanishes. Otherwise the action on the first span is nontrivial. If either label span is pointwise fixed, every vector in it is constant on the two seven-cycles of labels. For moving \(x\), neither whole cycle is incident, so such a vector is supported only at label 8, and then only for fourth bit zero. Every term at that \(x\) has divided evaluation zero. Otherwise the three-span theorem in §6 applies. Thus no such list detects, and §3 embeds with zero fourth bit to attain 28.

No overlap-XOR test was used to retain or discard an orbit. In particular the nonfixed cancellation equations below impose sums across slots. They never require cancellation at an individual first vector. The scope in §4 concerns the length of an invariant list. It does not give an exclusion with an unlimited budget of non-invariant fillers.

For the subset issue, if the detecting form is invariant and the ambient singular support invariant, translate a detected subcancellation and add all seven translates modulo two. Each translate has identical pairing by functoriality, since changing the lift of the form adds a linear functional summing to zero. Seven copies of the pairing give one. Taking parity on each support point leaves an invariant detected subset no larger than the ambient list. Conversely, for an invariant cancellation its tangent is invariant and its class is fixed, by lifting the action and permuting the terms. Summing translates of an arbitrary detector therefore works too. Section 6 constructs lifts directly and needs no invariant-detector hypothesis. These arguments do not justify averaging at even order in characteristic two.

## 5. A marked binary cancellation lemma

This is the interface between the moving and fixed terms. Given up to three binary products, erase zeros, merge equal pairs, and if all products share a factor replace the opposite matrix by a rank decomposition. Repeat until no length reduction occurs. Call the result \(S\), keeping the actual basis choices of `reduce3`. The matrix step expands one side in a basis chosen from its columns, choosing the side of smaller span. With at most three terms, if that span has full column count both sides are independent. Otherwise length decreases. Thus no pair repeats, and for any subset sharing a factor the other two lists are individually independent.

**Lemma.** Suppose \(S\) cancels with at most six further terms. Choose lifts of each of its three factor lists preserving projective coincidences and the rank of every sublist. Then the six or fewer further terms can be lifted to cancel these chosen products up to independent unit signs on the marked products.

First merge repeated pairs of unmarked terms. One can undo this after lifting, by using the same lifted pair and splitting the remaining vector, also for a zero sum. Split the cancellation into minimal nonempty zero subsums, called circuits. Each has length \(n\le9\) and at most six unmarked terms. With no marks or one mark the previous binary length bound gives a lift, and near-identity mode changes can prescribe a single product. When a factor dimension is one, write the two opposite matrices of columns as \(Y,Z\), so \(YZ^t=0\). Lift a basis of the row space of \(Y\), and lift the rows of \(Z\) into the annihilator, which has surjective reduction by a unit pivot minor. The marked columns in both modes are independent, so near-identity changes can prescribe them. The common one-dimensional factors can be matched up to signs.

For all other circuits order dimensions \(a\le b\le c\). The argument in §2 gives \(a+b+c\le n+1\), so \(a=2,3\) and \(a\le b\le\lfloor(n+1-a)/2\rfloor\). The following finite test handles them.

* Enumerate first lists up to full linear changes and reordering. Two directions alone in dimension two split the cancellation. For fixed first list choose the lexicographically first second list under linear changes and permutations within equal first points. The next independent vector is the next unit, it is increasing relative to all previously used directions, and within each block the list is nondecreasing. The recursion allows every old nonzero point respecting this order. Rank of the pair list cannot exceed \(n-b\).
* Use as third rows the **whole kernel** of the pair columns. The original third factors are linear images of these. No column can vanish, and tensor rank of the list of flattened triple columns must be \(n-1\), since projecting sends any relation to a relation of the circuit. These tests explain `circuits`.
* A marked projective prescription survives this enlargement in the following sense. For at most three marked vectors a lifted linear map to prescribed projective images exists if the source and target lifts respect their own sublist ranks. With independent sources use basis extension. For repeats use the same image up to units. For a distinct dependent triple, use two basis vectors. In a two-dimensional image the third line fixes the ratio of two unit scalings, since both coordinates are units. In a one-dimensional image three nonzero distinct-source images are impossible over the binary residue field because the third is the sum. Extend the map on a complementary basis with the prescribed reduction. This argument also allows inclusion into the original ambient spaces after splitting. Thus signs are the only needed flexibility.
* Test all sets of two or three marks leaving at most six others. For each repeated pair in the enlarged list exactly one endpoint must be marked, since equality survives projection and neither list has an internal repeat. Consecutive occurrences suffice as necessary tests. For each marked triple of distinct directions adding to zero in a mode, lift the last as the sum of the first two. Its correction to the high bit plane is their bitwise intersection. Bit lifts suffice elsewhere. Reduce this corrected carry against the product columns (sign changes) and the unmarked derivatives. The projective map argument transfers success to any allowed marked lifts.

In order of increasing \((n,a,b)\), \(5\le n\le9\), the eleven rows give
\[
 56,\ 408,\ 1498,\ 2172,\ 3956,\ 32016,\ 5568,\ 6632,\
 245118,\ 130040,\ 154189.
\]
All **581,653** tests pass. This proves the lemma, including circuits with repeated pairs crossing the two lists.

## 6. The general order-seven calculation

An equivariant list means a multiset preserved by simultaneous linear actions with seventh powers identity. Restrict to the actual factor spans. Write \(h\) for the number of moving orbits counted with multiplicity and \(f\) for the number of fixed terms. Below 28, \(h\le3\).

### 6.1 Moving-block theorem

Project one representative of each moving orbit onto the fixed parts of the three modes, and let \(Q\) be the sum of their products. Suppose the orbit sum is supported on the fixed parts, as must happen in a cancellation. Use up to three slots, padding with zeros. Put the three projected lists in canonical binary row-space coordinates as below. Then the moving terms can be lifted to **every independently signed sum of bit lifts of the reduced products** \(S\) of §5 representing \(Q\). Signs can include the overall minus. Bit lifts preserve the required projective ranks here. In the only nontrivial three-column case the distinct dependent columns in canonical coordinates are \(1,2,3\) in some order. Any shortening leaves at most two products.

Here is a proof with the finite coverage details. Write \(F=\mathbb F_2[t]/(t^3+t+1)\), whose powers of \(t\) in bit coordinates are \(1,2,4,3,6,7,5\). The seven roots of unity are distinct. The weight orbits are \(0,\{1,2,4\},\{-1,-2,-4\}\), so each mode splits as a fixed part and two \(F\)-spaces of signs \(+,-\), acted on by \(t,t^{-1}\). This follows also by factoring the cyclic polynomial into one linear and two irreducible cubics. A sign block is specified up to row operations by its row space in \(F^3\) across the three slots.

On scalar extension each \(F\)-coordinate has linear functions \(x,x^2,x^4\) with the three conjugate weights. They are independent by the polynomial root bound. Summing an orbit kills exactly the nontrivial weights and acts as identity on weight zero modulo two. Thus for a choice of one sign in each mode and exponents \(a,b,c\in\{1,2,4\}\) of signed sum zero modulo seven, the condition is
\[
                   \sum_{i=1}^3 u_i^a v_i^b w_i^c=0
\]
for every choice of rows. It suffices to take \(a=1\) by squaring. Every sign triple admits such a choice. With two moving blocks and a fixed one the signs must be opposite and the exponents equal. Consequently the allowed fixed rows in the other mode are all binary vectors orthogonal over \(F\) to both sets of opposite-sign row products. With one moving block there is no equation.

**Removal of singleton rows.** If a sign row space contains \(e_i\), split off this row and clear its slot in all other rows of the block. Any invariant component involving this row vanishes termwise at that slot. In particular the other two moving parts cannot both be nonzero there, and an opposite sign in one other mode with a nonzero fixed coordinate in the third is impossible. In fact if the opposite sign occurs, the third mode must be entirely zero there, impossible for an original nonzero term. Remove all such rows. They can be restored provided the retained moving blocks that are zero at a slot remain zero there in the lift. This is why `ders` freezes zero blocks, including before fixed-part projection. A projection of fixed coordinates can introduce new zeros without affecting this argument.

For rigor on restoration, the cyclic action itself lifts with order seven. For example lift a generator matrix to \(G\) modulo four and use \(G^8\), since \(G^7=I+2D\) has square identity. Use blockwise lifts, identical on equal summands. An affine solution for the retained terms with fixed target can be made equivariant by averaging the seven translates, taking the affine average of the factor lifts modulo four. The corrections are linear at this order, the denominators are units, and the zero-block constraints are invariant. On a triple of blocks with no invariant weights the sum operator is zero modulo four as well. Indeed the averaging idempotent reduces to zero and hence its square vanishes. Components containing restored rows therefore vanish by the same missing-block tests. Reinsert the singleton coordinates by taking their lifted orbits. This also covers slots that became zero upon removing rows.

**When one mode has only its fixed part left**, say \(X\), choose its canonical projected bit lifts. The 16 binary subspaces of the slot space give \(16^3=4096\) cases. `onefixed` verifies by elimination that the other two fixed parts can give all the required signed sums by changing their factors only at nonzero projected products. The common multiplier seven on fixed products is absorbed in signs. The remaining opposite-sign equations for \(Y,Z\) are independent of these choices. For each sign pairing separately, one must lift a cancellation of at most three products \(x_i y_i z_i\) over \(F\) with these \(x_i\) prescribed. Remove zero products. Two terms are proportional in each mode. For three, at most one mode has nonproportional columns, since a sum of two products equal to a product forces them to share projective factors in two modes. If the varying mode is \(X\), its rank-preserving lifts admit a unit-coefficient dependence lifting the given one by a unit minor. Absorb the coefficients into the other factors. Otherwise the common \(X\) lifts are proportional and the relation can be solved for the final varying vector. For three proportional columns choose two coefficients and solve for the third. These operations work in the unramified lift of \(F\), for instance \((\mathbb Z/4)[t]/(t^3+t+1)\), with a seventh root lifting \(t\) obtained by taking the eighth power. Use multiplication by this root on the positive space and its inverse on the negative. The other conjugate equations follow by the automorphism lifting squaring (the conjugate root is the square, by unique simple-root lifting). The three conjugate coordinate maps still form a basis by reduction. This constructs the required binary lifts with zero moving blocks retained.

### 6.2 Exhaustion when all three modes retain moving parts

A sign space after singleton removal is zero, a line with support mask \(3,5,6,7\), or a plane with all three columns pairwise independent. The latter has rows \((1,0,x),(0,1,y)\), \(x,y\in F^\times\). These are the six types in `configs`. Sort mode pairs and identify simultaneous sign reversal by choosing the inverse generator. For each sign triple intersect supports. Size one is impossible. Size two admits no plane. Size three admits at most one plane, by the three-product observation above. This leaves 249 patterns.

For lines normalize the first nonzero entry to one. Rotating the representative of each slot independently multiplies its sign columns by the corresponding powers or their inverses. The first nonempty block can therefore take all parameters one, including both plane parameters. If only two slots have been touched, the third phase remains free. A new two-slot support joining it to the previous support can again have parameter one. A full support can be taken first whenever present, as in `mov`. The recursion checks every completed triple with all allowed exponent choices. It leaves **13,986** models. No orbit is rejected on a test of its individual contribution to the cancellation.

For each model use the maximal fixed row spaces \(W\) given by the opposite-sign equations. `orbrows` builds the 21 binary terms with rotations \(t^j,t^{-j}\). The verifier checks the low plane against \(Q\). Let \(k\) be the high plane and \(J\) the span of the allowed derivatives. Insert the fixed tensor coordinate units after \(J\), tracking their preimages. Solving \(k+\iota(v)\in J\) and retaining the dependencies gives exactly the possible fixed high planes \(v+N\), where \(\iota\) embeds the fixed tensor space. Each solution makes all other coordinates zero modulo four.

Every actual fixed row space is a subspace \(U\subset W\) in each mode, up to embedding in an ambient fixed space. Test **every** such triple. The bit map \(g:W\to U\) here denotes the tensor product of the coordinate maps expressing the rows of \(U\) in the rows of \(W\). For bit columns \(g_j\) its chosen product lift maps the high plane to
\[
 h=g v+\sum_{j<l:\ Q_j=Q_l=1}g_j\mathbin{\&}g_l .
\]
This second term is essential. Low planes are checked directly. Let \(K\) be the high plane of the reduced product sum in \(U\). Test \(h+K\) and each reduced product for membership in \(gN+{\cal G}(\bar Q_U)\). The gauge directions are available by applying near-identity transformations on the projected fixed modes. `pending` first tries just the gauge directions, and `hard` uses the full space on every pending case. All pass. This proves the moving-block theorem.


### 6.3 Sharp length conclusions

Suppose all three factor spans move nontrivially. At \(h=3\) there are at most six fixed terms, so §5 and the moving-block theorem glue, using the signed products of \(S\) as an intermediate target. For \(h=1\) all three modes would have a moving coordinate in the same slot. A zero-weight sign triple then gives a single nonzero product, impossible. At \(h=2\), \(f\le13\).

* If \(Q\) reduces to zero or one product, the fixed terms with these zero or one marks lift by the input \(L_2^*\ge16\). For a single mark, use a near-identity change to prescribe its lifts. If the two projected products have independent columns in **every** mode, the same proof works with two marks since \(f+2\le15\).
* Otherwise the remaining case has projections \(x y_1 z_1,x y_2 z_2\) with \(x\ne0\) and both other pairs independent. The fixed terms plus these two products lift by the same length bound, possibly with different lifts of \(x\). There is no slot with opposite moving signs in \(Y,Z\). Indeed any such pair must also occur in the other slot by the equation against \(x\). Any moving sign in \(X\) would then be opposite to one of them at its slot, contradicting independence of the two fixed columns in the third mode. Thus the lifted moving sum can be changed by arbitrary separate \(2a_i y_i z_i\) just by changing the fixed \(X\)-component throughout each orbit. The derivative sums to \(a_i y_i z_i\) modulo two precisely because there is no opposite pair. Independent \(Y,Z\) basis changes match their two projected lifts first. This realizes the required negative of the fixed sum.

Hence the minimum is 28 for this convention. For free actions on the term occurrences below 28 there are no fixed terms, \(Q=0\), and §6.1–2 suffice even if entire modes are fixed. The same exclusion holds for any larger symmetry containing such a seven-cycle subgroup acting nontrivially on each span. The Fano construction is equivariant under the entire \(\mathrm{GL}_3(2)\) acting contragrediently on labels, so also attains 28 for the normalizer generated by the seven-cycle and Frobenius.

**If some modes are allowed to be fixed**, there is a useful exact reduction. In the last two-slot case, failure would require the fixed terms to fail lifting to the negative of \(x(y_1z_1+y_2z_2)\) with the common \(x\) and the two independent pairs prescribed. Take a detecting form \(D\) for this relative failure. Since the fixed terms have that sum modulo two, the form kills its gauge derivatives. Thus \(D(x,y_i,-)=D(x,-,z_i)=0\) and \(D(-,y_1,z_1)=D(-,y_2,z_2)=d\). Add fresh directions \(e,f'\) in the last two spaces, extending the form by \(d\,e^*{f'}^*\). Use four terms with first vector \(x\) and the pairs
\[
 (y_1+e,z_1+f'),\quad (y_2+e,z_2+f'),\quad
 (y_1+y_2,f'),\quad (e,z_1+z_2).
\]
The extended partials vanish, and the sum is the desired rank-two slice modulo two. In the lifted form one may lift \(d\) to kill the chosen lift of \(x\) exactly, since \(d(x)=0\). The divided evaluation on these four terms is therefore the evaluation on the two prescribed products. This gives an unrestricted detected cancellation of length \(f+4\). The verifier checks the local pair identity and all trace-zero two-by-two restrictions with the added diagonal.

Consequently a detected two-orbit list below 28 costs at least \(L_2^*+10\). With one orbit, the fixed projection is zero or a single product. The same gluing argument forces \(f+1\ge L_2^*\) and costs at least \(L_2^*+6\). Conversely add an independent moving three-space to one mode of a shortest witness and replace any one term by the seven copies with its first factor translated by the seven nonzero vectors of that space. Projection preserves detection and the new list cancels. The moving span really occurs, by differences. This proves the stated \(\min(28,L_2^*+6)\) formula for actions nontrivial on at least one span. Allowing a trivial action on all actual spans simply recovers \(L_2^*\).

A structural consequence at the binary frontier is that an obstructed two-orbit example of length 26 would force \(L_2^*=16\) with the four-term configuration just displayed. A length-16 example cannot itself have nontrivial order-seven symmetry on its spans. No general elimination of length 16, no shorter binary witness and no determination of the minima for arbitrary order-three, involution, Klein-four, dihedral, symmetric-group or alternating-slice searches without the stated hypotheses is claimed.

## 7. The smallest fixed-target examples

Use positive dimensions and positive numbers of nonzero mod-two products. Factor integers encode bit vectors least-significant coordinate first. In \(1\times2\times2\) take the single product \((1,1,1)\) and as target add twice the coordinate \((0,1,1)\) in zero-based indices. That coordinate misses the tangent and detects. For a nonempty list, a format with two singleton modes already has full tangent from a single term. Thus this is componentwise smallest up to permutation for arbitrary targets, and padding gives \(2\times2\times2\) if all modes must have dimension at least two. If empty lists are admitted, the scalar target 2 with zero terms is the separate vacuous case.

For the **canonical bit target** take the bitwise XOR of the products below.

| Format | Factor triples | Tangent rank | Dual mask |
|---|---|---:|---|
| \(1,3,3\) | \((1,3,3),(1,6,6)\) | 8 | `0x1ff` |
| \(2,2,3\) | \((1,3,3),(3,1,6)\) | 10 | `0x1ff` |
| \(4,4,4\) | same second list | 20 | `0x70077` |
| \(4,6,4\) | same second list | 24 | `0x7000077` |

The coordinate index is \((ib+j)c+k\) in format \(a,b,c\). The carry of two bit products is their intersection. In each row the mask kills every derivative and pairs to one. Both two-term examples have tensor rank two by flattening. One bit product always lifts. In \(1\times2\times n\), if the two-dimensional factors span, varying the last factors gives full tangent. Otherwise all the two-dimensional factors coincide, and a canonical lift follows by lifting their common vector and choosing the remaining vectors with the required sum. In the binary two-cube, at each mode a nonempty intersection of two vector supports is one of those supports. At least two of the three choices come from the same term, placing the product intersection in that tangent. The high plane of any length is the XOR of these intersections. This proves vanishing there, checked also for all pairs. Thus the first two rows give exactly the two minimal sorted formats for bit targets under componentwise order. The embedding in the four-cube separates fixed obstruction from the all-length free vanishing of ASTRA118.

The failure can even be concise. Append \((4,4,4),(8,8,8)\) to the four-cube list and again use its XOR target. Each appended product is disjoint from the earlier support, so the residual is unchanged. The same detector has zero partials on both since their first two modes lie outside its support. All three lists are bases. This gives exact rank four by flattening, the least possible for a concise four-cube. The following supplementary call to the verifier was also run, separately from the default stdout. It returns tangent rank 40, obstruction one and the same mask.

```python
from runpy import run_path
v = run_path("verify_witt_upper_and_fmm_bridge.py")
S = [(1,3,3), (3,1,6), (4,4,4), (8,8,8)]
d = (4,4,4)
m = v["carry"](S, v["op"](d)[0])[0]
v["need"](all(len(v["basis"](u)) == 4 for u in zip(*S)), "concise")
v["need"](v["binary_test"](S,d,m,0,True) == (40,1), "rank four")
```

## 8. Matrix multiplication

Use the trace convention with standard terms
\[
                  e_{ij}\otimes e_{jk}\otimes e_{ki},
 \quad 0\le i<m,\quad 0\le j<n,\quad 0\le k<p.
\]
Here \(p\) in the format denotes a matrix size. The ambient dimensions are \(mn,np,pm\). In particular \(\langle2,3,2\rangle\) is \(6,6,4\), a cyclic rotation of \(4,6,6\). It does not have two four-dimensional modes. The \(4,6,4\) test in §7 is a separate tensor.

### 8.1 Two-by-two multiplication, all lengths

Regroup the six indices into three links \((i,i'),(j,j'),(k,k')\). The target is \(I\otimes I\otimes I\) on the three four-dimensional link spaces. Varying the first mode by an arbitrary endomorphism spans all tensors on its two adjacent links times \(I\) on the opposite link, since the other two indices specify the original basis element independently. Similarly for the two other modes. Thus a detector must lie in \((I^\perp)^{\otimes3}\), a space of dimension 27. Use the basis of trace-zero matrices with masks \(2,4,15\), the three nonzero square-zero matrices. Each is the unique nonzero square-zero map with its given image line. Conjugation permutes them as the full symmetric group on three letters. The three independent internal basis changes on the multiplication tensor act by these conjugations or their duals on the three links. They lift integrally by lifting the binary two-by-two basis matrices (their bit determinants are odd and equal to \(\pm1\)) and using inverse changes. Thus they preserve existence of an obstructed scheme. This use of symmetry moves the detector and the scheme together.

Write a detector in these bases as three nine-bit slices \(a,b,c\). Sort the slices. Enumerate the 36 permutations \(g\) of the remaining two axes acting by independent permutations within each axis. In a lexicographically least sorted triple each slice has minimum image at least \(a\), and \(a\) itself is minimum in its orbit. Every \(g\) fixing \(a\) sends both other slices to at least \(b\), and fixing both sends \(c\) to at least \(c\). The additional rejection in `reps222` requires a transformation sending \(c\) to \(a\) and \(a\) below \(b\), also a strict improvement after sorting. This is a cover, with no assertion of irredundancy.

For each nonzero form take its four ordinary first-mode slices \(H_i\). Tabulate the 225 nonzero pair products and their parity against all 65,536 matrices. For each slice sum \(H(x)\), `sing` requires both kernel equations by testing its rows and columns at every position. `live` requires orthogonality to every \(H_i\). Their intersection gives precisely the singular triples, including zero slice sums with nonzero \(x\). The allowed \(x\)'s must span by conciseness of the target. For each resulting bit column \(u\) append
\[
                q(u)=\lfloor\operatorname{wt}(\Phi\mathbin{\&}u)/2\rfloor\bmod2 .
\]
The same definition applies to the target \(M\) since \(\Phi(M)=0\) modulo two. There is a detected scheme of any length for this form iff \((M,q(M)+1)\) is in the span of these augmented columns. This is the relative divided evaluation of §1 and allows arbitrary multiplicities by parity.

| Representatives including zero | Nonzero passing first-span test | Unobstructed target present among these | Obstructed target present |
|---:|---:|---:|---:|
| 671,469 | 112,767 | 2,521 | 0 |

It follows that **every** binary decomposition of this target lifts modulo four, including all ranks above seven.

### 8.2 Independent rank-seven enumeration

Let \(H\) be the four-space of target slices in the last two factors. The 225 pure matrices project to 198 nonzero cosets modulo \(H\). The span of the pair products in any scheme contains \(H\). For a scheme of length at most six its quotient is at most a plane, generated by pure images. Extend to a plane with such images if necessary. For every pair \(x,y\) of distinct images count the pure points over \(x,y,x+y\) and check that their rank is below six when there are at least six. A lower-dimensional quotient capable of spanning \(H\) would likewise extend to rank six by adding independent pure images. Thus rank at most six is impossible.

For seven terms the quotient is three-dimensional. Try all independent triples of images, deduplicating by the seven nonzero members of their span. There are 8,334 such spaces with at least seven pure points above them. For each independent set of seven pure lifts whose span contains \(H\), the four slice expressions uniquely determine the first factors. None can be zero by the lower bound. This yields 36 unordered schemes. The all-length argument makes it unnecessary to invoke a field-specific uniqueness theorem or to assume that higher ranks lie in the Strassen orbit. The verifier also directly tests the seven-term seed, the schoolbook eight and a split nine.


There is also a short uniqueness check. In the listed `A2` scheme the unique triple of invertible two-by-two matrices has masks \(14,14,14\) (each coordinate list contains 14 once and its other masks have rank one). Its stabilizer under internal basis changes has at most six elements. Indeed, fixing those three invertible matrices determines the next basis matrix from the previous one all around the triangle. This follows from the action \(U,V,W\mapsto P U Q^{-1},Q V R^{-1},R W P^{-1}\) on the coefficient matrices, with inverse-transposes absorbed into the parameters if using dual coordinates. Thus the orbit has size at least \(6^3/6=36\). This already exhausts the enumeration without mode permutations. In particular Strassen's reduction is in this orbit, and the integral inverse changes also give integer lifts of every seven-term scheme.

### 8.3 Full mode gauges for multiplication

For these multiplication targets even changing only the target by arbitrary invertible mode maps cannot rescue a fixed failure. To see why, any residue stabilizer acting on the three modes gives bijective linear maps \(f,g,h\) of rectangular matrices satisfying \(f(A)g(B)=h(AB)\), by dualizing the input modes and using the output identification. The dimensions of the right and left annihilators determine ranks, so \(f,g\) preserve rank. Two rank-one \(A=a b^t\) have the same right annihilator precisely for the same projective \(b\). Thus \(f\) sends the full space with row direction \(b^t\) onto another such space. On the coordinate row directions write \(f(a e_j^t)=L_j a\,r_j^t\). The \(r_j\)'s form a basis by surjectivity. Applying rank preservation to \(a(e_j+e_k)^t\) shows \(L_j a,L_k a\) proportional for every \(a\), hence the invertible \(L_j\)'s are proportional (test a basis and pair sums). Absorb the scalars into \(r_j\). Similarly for \(g\), using column directions. This gives \(f(A)=LAR,\ g(B)=UBV\). Preservation of zero products forces \(RU\) scalar by testing coordinate vectors and their pair sums. Absorb that scalar into \(V\), obtaining \(g(B)=R^{-1}BV\) and \(h(C)=LCV\) since products span. The equations lift by arbitrary invertible lifts of the three basis matrices with their actual inverses. Section 1 now gives the claim. This proof also covers dimension one by omitting empty comparisons.

### 8.4 Data, flips and larger certificates

The embedded `A2,A23,A3,A4,A5` are the respective binary factor tables in [DeepMind's AlphaTensor archive](https://github.com/google-deepmind/alphatensor/blob/main/algorithms/factorizations_f2.npz), with columns packed into triples, row-major within a matrix. The archive read for this work had SHA-256 `70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da`. The signed `LAD` table is the [Lille catalog's Laderman tensor](https://fmm.univ-lille.fr/3x3x3.html) specialized at its parameter \(l=1\). The verifier directly expands all 729 integer entries before using its reduction. All binary data are tested against the indexed target, without trusting archive metadata.

I use the ordinary rank-preserving binary flips of [Kauers and Moosbauer](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers22i.pdf). Vertices are sorted multisets, without quotienting by basis changes. For a common first factor the other pairs change as
\[
                (b,c),(d,e)\ \longmapsto\ (b+d,c),(d,e+c).
\]
Expansion proves the identity. Try every common mode and both orders, dropping results with a zero factor. This gives both choices of direction and is reversible. Each visited vertex is checked against the target and its own tangent, even though the flip preserves the binary sum. A common binary factor need not have equal lifts at the two occurrences.

| Seed or format | Products | Vertices checked | Fixed failures | Scope |
|---|---:|---:|---:|---|
| Laderman | 23 | 1 | 0 | complete component |
| AlphaTensor \(3,3,3\) | 23 | 384 | 0 | complete component |
| \(2,2,3\) | 11, 12, 13 | 1,024 each | 0 | capped per seed |
| \(2,3,2\) | 11, 12, 13 | 1,024 each | 0 | capped per seed |

The Laderman reduction has no pair admitting a flip. Its tangent rank is 545. The second component has 3,216 directed neighbor incidences, and its counts by tangent rank 530 through 539 are \(8,28,41,55,68,69,57,41,15,2\). The rectangular 11-term seed has rank 127 for its tangent. The second format uses a cyclic rotation. Each split replaces the first term by two with first vectors \(e,x+e\) using the first coordinate unit different from \(x\). Breadth-first traversal sorts new neighbors and caps the number admitted. The two rectangular sets may overlap under rotation. The results do not decide the entire rank-23 or rectangular graphs.

| Square size and products | Fixed \(J\) | With arbitrary support signs | With arbitrary standard terms |
|---|---:|---:|---:|
| 4 and 47 | 2,117 fail | 2,135 fail | 3,183 lift |
| 5 and 96 | 6,836 fail | 6,856 fail | 10,561 lift |

Entries give dimensions of the allowed correction spaces and membership results. These are genuine fixed obstructions to integral lifting of the given schemes. Even changing the individual signs on the standard tensor fails, while the enlarged cancellations of lengths 111 and 221 have zero class. These examples therefore do not lower a zero-sum upper bound.

The explicit certificates are reproducible from the embedded lists by `binary_test`. For each failure reduce \(K\) by the tangent basis with highest-bit pivots. Put a one on the leading free bit of its nonzero remainder and zero on the other free bits. Solve for pivot bits in increasing order to annihilate the rows. This pairs to one with \(K\). The verifier emits these masks in hexadecimal and independently checks the pairing and every elementary derivative. The two enlarged spaces are tested by adding the unit columns on the target support and then the standard term derivatives.


## 9. Reproduction and limits

Run from this directory on Linux. The script uses only the Python standard library, with forked processes and exact integer arithmetic. The run here used Python 3.14.8. No downloads, external data, prior scripts or random choices enter the verifier.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_witt_upper_and_fmm_bridge.py
python3 -I -O -B verify_witt_upper_and_fmm_bridge.py
python3 -I -B -W error verify_witt_upper_and_fmm_bridge.py
```

| Mode | Wall seconds, truncated to milliseconds | Exit | Stderr bytes |
|---|---:|---:|---:|
| `-I -B` | 113.683 | 0 | 0 |
| `-I -O -B` | 122.414 | 0 | 0 |
| `-I -B -W error` | 100.708 | 0 | 0 |

Direct byte comparison passed. No bytecode directories or files were produced. Static AST inspection found zero floating or complex constants, true divisions, exponentiation operators or assertions.

* Stdout SHA-256 `ed4dc5034f1a2d6ff82961b3748e13bff9c86a54e1eb2ddf4d3db496527ec425`
* Source SHA-256 `a8c33ecf75db65c34c174e00e098e0ba3fae56064e093ef29140fc75aea2d18c`

The finite computations certify the stated finite lemmas. The proofs explain the reductions to those lemmas. Neither the prior binary census nor the pencil theorem is a new computation here. The bounds leave open both unrestricted minima, including binary length 16. The flip conclusions concern the two components and the six capped runs only. No claim of a global rank-23 lift theorem, of non-liftability at rank 23, or of automatic lifting beyond \(p^2\) follows.

