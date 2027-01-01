# LPI-505 Ring N1 — curvature, finite tests and the first measurable

Phase 1 · 1 January 2027 · Evidence and reproducibility files are in [astra_n1_checks](astra_n1_checks/).

**Two distinctions change the conclusions.** Proposition 44.6 is a sharp auxiliary result *after* the plane theorem. The actual evaluation surface has much stronger restrictions than the proposition assumes. On the set theory side, the missing lower bound is an explicit external theorem in ordinary mathematics. The outstanding issue for V3 is its internal proof. One can say considerably more about what the intersection loses at a measurable.

I use **VERIFIED_EXACT** for source identities, deductions with their input theorems identified, and replayed exact computations. **GAP_OR_RISK_FOUND** identifies a specific failure mode or an unverified dependency. **NEW_THEOREM_CANDIDATE** marks an extension with a proposed proof, without claiming priority or kernel verification. **OPEN_FRONTIER** specifies what still has to be proved. No Lean build, external proof checker, PR draft or Grok run was used.

## A. What the seven-color theorem actually needs

**VERIFIED_EXACT · Scope and dependencies.** I used the two requested maps as leads, then checked the [paper text](raw_t0/n1_chromatic7/text/chromatic7_real.txt) against the [full PDF](raw_t0/n1_chromatic7/chromatic7_real.pdf), the [source tree](raw_t0/n1_chromatic7/oai/lean_src/lean/OAI/Geometry/PlaneColoring/) (abbreviated PC), the standalone [supplement](raw_t0/n1_chromatic7/verification/) and the [generator](raw_t0/n1_chromatic7/oai/generator/lean/scripts/plane-coloring/). The separate small `chromatic7.pdf` is not the evidence for §§43–44. Upstream source references use [openai/math at c2ab1aa](https://github.com/openai/math/tree/c2ab1aacf3956511db957253dc2a81f987ce529a/lean/OAI).

PC/`Erdos508.lean` lines 31–63 and `Main.lean` lines 27–53 target `Erdos508.HadwigerNelsonProblem`, the unrestricted chromatic number on the whole plane at distance one. The lower proof runs by contradiction. Here is the dependency cut that matters.

1. Restrict a putative arbitrary coloring to the countable algebraic plane. Obtain a Borel field with null monochromatic pairs for the relevant product measure. The paper's Theorem 5.1 and PC/`BorelTransfer.lean` give the reduction. The implementation can carry stronger stationarity data forward.
2. The regular cover with persistence, exclusion of sixfold points, parity, census, angular constraints, tagging and reconstruction of maps are substantial intermediate inputs. The Band payoff produces a **valid tag** in this chain. It does not check the spherical angle sums. In the absence of a wheel-5 the limiting contour argument in §42 closes the case separately. A wheel-5 must survive the map construction for the other branch.
3. With a seed, the signed transport in §43 forces coherence. The orbit argument in §§44.1–44.3 forces an infinite, locally finite surface. Lemma 44.4 forbids it. The conclusion of Theorem 1.1 appears before §44.5.
4. The upper bound is independent. Proposition 3.1 proves the stronger closed interval result. PC/`Seven.lean` uses slack for the single distance.

### A1. Transfer under adversarial quantifiers

**VERIFIED_EXACT · Logical audit of the reduction.** See PC/`Transfer/StationaryLabelField.lean` lines 22–124, `BorelTransfer.lean` lines 50–69, 95–98, 136–210, 221–260 and 269–398, and [PlaneSpectrum](https://github.com/openai/math/tree/c2ab1aacf3956511db957253dc2a81f987ce529a/lean/OAI/Analysis/PlaneSpectrum), especially `Representations.lean` lines 59–130, 288–345, 361–401, `SpectralMeasure.lean` lines 228–301, `Ergodicity.lean` lines 339–415 and `RadialEnergy.lean` lines 391–472.

* Start on the closed shift space of proper labelings of the countable dense field \(E=\overline{\mathbb Q}\subset\mathbb C\). Nonemptiness uses restriction only. The compact product and invariant probability construction use the discrete translation group and algebraic rotations, with amenability at each step. No measurability of the initial coloring or strong continuity of this whole representation is available. Taking an ordinary planar convolution of the initial labels would be invalid.
* Write \(f_i\) for the origin indicators and \(P\) for orthogonal projection onto translation-continuous vectors in \(L^2\). This invariant subspace is closed. Real clamping to \([0,1]\) commutes with translation and is 1-Lipschitz, hence preserves the subspace. Clamping a nearest point to \(f_i\) cannot increase the distance. Uniqueness yields \(0\le Pf_i\le1\), and linearity and the fixed constant give \(\sum Pf_i=1\).
* The dangerous step is \(\langle f_i,U_u f_i\rangle=0\Rightarrow\langle Pf_i,U_u Pf_i\rangle=0\). Commuting projection alone gives a sum of two correlations which can cancel. The additional input is vanishing **off zero** for the residual of a rotation-invariant vector. In the spectral measure on the dual of the discrete group, the continuous characters supply continuous vectors. The remaining invariant measure gives zero mass to that part. The proof uses ergodic disintegration of this countable rotation action and the terminal factor argument. A nonzero conditional radial energy at a nonzero radius would give a uniform lower bound at small radii, contradicting the small-parameter estimate for the wild difference law. The exceptional atom at zero frequency belongs to the continuous part. Displacement zero is excluded, which is essential for a nonzero residual to exist.
* The projected orbits extend by isometry and density. Algebraic unit directions are dense, for example by rational circle parametrization. The inner product identities persist on the whole unit circle. Nonnegative product of integral zero gives disjointness almost everywhere at each fixed pair. Joint Borel representatives can be built by Borel choices of dense approximants with summable \(L^2\) errors, taking a pointwise limit with fallback. At each fixed point the error sum is integrable on the probability space. Selecting a positive coordinate then preserves the fixed-pair conclusion.
* The lattice-equivariance repair tests all \(z\in\mathbb Z^2\) in the identity \(C(T_z a,x-3z)=C(a,x)\). The good set is invariant under reindexing, and the bad set gets a common fallback color. Only a countable intersection occurs here. Joint measurability and Tonelli on a countable exhaustion now allow an individual weak coloring. The quantifier is “for each fixed pair, almost every sample” before integration. An intersection over all real pairs would destroy the argument. The standalone `proper_to_borel_weak` is a corollary and should not be confused with the exact main call path.

**GAP_OR_RISK_FOUND · Trust boundary.** I found no counterexample to these quantifier changes or an added mathematical axiom in the inspected transfer sources. The off-zero spectral result is an essential, separately nontrivial input. The above audit and a static scan of its dependencies do not certify the generated object graph. A substitution of arbitrary invariant means on the full plane, or deletion of rotation invariance, would leave a real hole.

### A2. What the missing Band data must prove

**VERIFIED_EXACT · Generated contract.** The [generator README](raw_t0/n1_chromatic7/oai/generator/lean/scripts/plane-coloring/README.md) lines 21–28 and [driver](raw_t0/n1_chromatic7/oai/generator/lean/scripts/plane-coloring/driver/relation_modules.py) lines 8–49 account for the 404. The source module is generated under `.lake/build/plane-coloring`. Its dependency manifest supplies a payload count and a strict predecessor list \(0\le j<i\) for each job \(i\). Payload parts feed the catalog, the relation jobs import their predecessors, the sinks jointly feed column equations, and the last module checks scalar conditions. PC/`Band/Certificate.lean` applies `ra_instance` to `Band/instance` and `ra_claims` to `Band/claims`. In particular a file with the right *name* or four Boolean success flags cannot supply the proof. The [RA front end](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/lean/OAI/Tactic/RelationalAlgebra/Front/Instantiate.lean#L155-L192) consumes the serialized data in the registered environment. Column equations, scalar checks and well-founded claim descent have different jobs.

PC/`Band/Registry.lean` declares 34 parameters, 107 scalar entries, 59 predicates, 202 rules, 11 decreasing measures and 18 named obligations. The named obligations can be checked against lines 102, 261–272, 322–328, 367–369, 396 and 467.

| Group | Required checks |
|---|---|
| catalog | `catalogCheck` covers every catalog input |
| symmetry | `canonTag, canonRep, canonUnique` for normalization tags, representatives and uniqueness |
| capacity | `chargeStart, chargeSweep` with the charging hypothesis, unsigned \(k<14\), initial coverage and the two-token invariant through the angular sweep |
| tree | `treeRoot, treeChildren, treeRootK, treeNode, treeClosureK, treeUpK, treeMasksOK` |
| simultaneous support | `bothStepCheck, bothCtxCheck, bothSlotCheck` |
| auxiliary directories | `leaseCheck, turnsCheck` |

The recursive exclusions are justified by the lexicographic natural-number rank in `Band/Claim/Induction.lean` with predicate priority and registered measures. A cyclic elimination with no strict descent would be circular. PC/`Band/KnotsFromBand.lean` builds the good tree, normalized cosets and capacity, chooses preferred frames, proves completeness for joint support, then uses the following four empty relations. Their exact finite predicates are in [Obstructions.lean](raw_t0/n1_chromatic7/oai/lean_src/lean/OAI/Geometry/PlaneColoring/Band/Payoff/Obstructions.lean). Widths below describe witness fields in bits, before restricting to reachable rows.

Let \(W=5\) or \(10\) according to the flip, \(N=15\mathbin{\mathrm{xor}}W\), \(O_x=16,32\) for \(x=0,1\), and \(M_x\) the corresponding demand mark. Mask inclusion is bitwise, cardinality is popcount, complements are within six bits. `Live(i,z)` requires an index lookup equal to \(z\), a live row there and the exact context backpointer \(i\). The 12-bit slot gives at most 4096 addressable rows. Index correctness on dead contexts is unnecessary.

* **PayNode** \((24,1)\). Every valid leaf \(i\) with `p.node.Has i` must have type different from 1. For type 0 it must be live at its indexed slot and have `d.mark i Mₓ` for both \(x\).
* **PayPipe** \((12,24,12,1)\). At every live context, for each type-0 symbol \(q\) with `p.node.Sym i q` and each \(x\), on and \(N\subseteq P_q\) imply back type 0. If `d.hit Mₓ q` then \(q\) is on, \(P_q\cap15=W,\ O_x\subseteq P_q\), and
  \[
       |(W\cup O_x)\cap g_q(\mathrm{mark}(\mathrm{backtype}(q)))|<2 .
  \]
* **PaySpacing** \((12,24,12,12,4)\). No live context has two type-0 symbols \(q,r\) both supported, both on with back type 0, `Pair i q g r`, \(g\in\{2,10\}\), and exactly one of \(q.l,q.r\) equal to \(N\).
* **PayLink** \((12,12,24,24,7,11,11)\). For live ends, a valid type-0/type-0 spine, stabilizers of 0 at both ends, both transformed pivot symbols supported and `edgeSetup.Has ⟨sp,⟨i,g⟩,⟨j,h⟩,.any⟩`, transform the masks into common spine coordinates by the spine frame composed with the inverse end frame. With \(P_x=W_x\cup N_x\), tip as above and warm the disjunction of the two heat bits, require one of
  * both tips, \(N_x\subseteq P_y,\ N_y\subseteq P_x,\ |N_x\cap N_y|=1\),
  * neither tip, \(W_x\subseteq P_y,\ W_y\subseteq P_x,\ |W_x\cap W_y|=1,\ |P_x\cap P_y|=3\),
  * neither tip, \(N_x=W_y,\ \overline{P_x}=N_y,\ W_x=\overline{P_y}\), \(x\) warm and \(y\) cold, or the reversed condition.

These implications apply under the cover, score, census, atlas and preferred-frame hypotheses. Treating every raw bit pattern as a possible geometric spine gives a false stronger demand.

**GAP_OR_RISK_FOUND · What can be cross-checked.** The missing generated sources include the Band data and jobs under `Pipes/CertRaw`, `Parity/Verified` and `Sixfold/{Cut,TileVerified}`. The local generator fetch log also has 13 unsuccessful entries. `PlaneColoring.json` names exactly the three permitted axioms `propext`, `Quot.sound`, `Classical.choice` and disables Nanoda. This switch removes a check from that configuration. It neither adds a logical axiom nor proves that the final theorem has only the three dependencies. A challenge stub is a statement comparator input, not a proof. The T0 checkout alone does not close the generated-certificate audit.

I tested the translation between the paper supplement and the proof generator at three levels.

1. The generator's local witnesses give \(564,666,513,705\) pipe symbols by type D,P,T,S, 90 spines and 220,593 square tickets, with 216,953 retained and 3,640 excluded. [rebook.py](astra_n1_checks/rebook.py) independently expands the retained tickets into the paper format. The resulting 10,125,306-byte input passes the unmodified standalone `bandtest` to exit 0. It is **not byte-identical** to the recorded paper book. The two SHA-256 values and projection tests are below.
2. [check_payoff.py](astra_n1_checks/check_payoff.py) compares all 556 active D continuations for each of four choices of \(W,O\). The generator hit test and the displayed Lean hit test coincide, 96 hits per choice. The stricter paper test in the normalized orientation selects 60, all hits.
3. Fix \(N_x=10,W_x=5\) by color symmetry. There are \(90\cdot 2^2\cdot4^2=5760\) settings of disjoint ordered two-bit masks at \(y\), two tip flags and two two-bit heats. The two directed Rust signature tests together imply `EdgeGoal` in all cases. Their 322 successes split \(192,128,1,1\) among narrow, wide and the two shafts. **The converse fails four times.** For example \(N_y=48,W_y=10\), neither tip, heat \(1,0\) is warm/cold but the directed hot test requires 3 at the hot end. No assertion is made that this tuple is realizable. Equating the predicates outside the live domain would be an error.

<!-- REPLAY -->

### A3. How the transport can fail, and the exact repairs

**VERIFIED_EXACT · Paper §§36, 43–44.** The antipodal quotient is \(K_6\) because each lifted link lists the five *other* labels exactly once. With pole \(a\), good unordered triples are \(a,r,r+1\) and \(r,r+1,r+3\) modulo five. A bad triple avoiding a chosen pole is a consecutive triple of its link. The orientation of a chosen lift matters throughout.

1. **Degrees and cancellation.** At gate \(ij\) every normal of label \(i\) has a port even if it lacks a \(j\)-neighbor. A center has one port per actual spoke to \(j\). On normals \(B\) is the reflexive symmetric Near matrix, and a center is an isolated \(J-P\) block with opposition \(P\). The Edge–Face Rule (43) compares *arbitrary relevant occurrences* of the two labels on a face with the two ports of an actual edge. It holds even when these two chosen occurrences are nonadjacent. The normal degree \(m\) is signed link winding, including pauses and possible zero. At a coherent center the \(2k\) laps are already represented by ports, so the degree **per port** is the winding sign. Switching the lift reverses the sign.
2. **Tuning.** The equation is \(\lambda X(p)=m(p)(BX)(p)\), with both charge and amplitude zero at incoherent vertices. A nonzero charge forces nonzero degree, hence an actual edge of the required labels by (44). Applying (43) to each such edge makes the amplitude constant on the appropriate side of any face. This forces the face value \(s(F)\). Sum \(\epsilon(F,e)s(F)/\lambda\) over incident **occurrences** as in (46). Signed winding recovers the input. Agreement at opposite ends follows from (43). Local finiteness and bounded comparison range make the sums finite. A zero-winding normal may have nonzero amplitude. Dividing by its degree would be wrong.
3. **Two possible sends.** Use a single sign convention for all faces containing \(i,j\). The two sides of an edge cancel with the same amplitude, including two occurrences on one boundary walk. Bichrome faces cancel at each corner, bad triples contribute zero, and the remaining triangles have opposite boundary sign along \(ij\). This proves equality of the sends before knowing they are voices.
4. **Faults.** A center-supported source sends charges to neighbors shielded along with vertices Near those neighbors. Turn-path differences are center-supported. Faults at a destination thus do not depend on that choice of turns. Across agreement forbids the source label in a fault. The consecutive triple property and the common tuned hexagon propagate it to all three destinations of the triple. Three clean destinations suffice. Sending a clear voice leaves the reverse destination and the other two corners of the incident base triangles clean, proving clarity inductively. This step avoids assuming global coherence in order to prove it.
5. **Seed and dual.** Take the positive lift and put unit charges on all \(2k\) ports of its center. Then \(\lambda=2k-1\). Following actual edges with full turns when necessary propagates nonzero amplitude and proves coherence. Uniqueness of tuning then gives inverse sends and the hexagon relation. Transport a functional by \(\phi\mapsto\phi\circ T^{-1}\). Every skeleton vertex supplies some evaluation in the orbit by following actual edges. Each nonzero functional has only finitely many representatives at its gate, by testing on one finitely supported amplitude. This proves infinitude even before all orbit elements have representatives.
6. **The two spectral cases.** For \(\lambda>1\), project a center block to constants' orthogonal complement. There \(\lambda X_\perp=-mPX_\perp\) and \(|m|=1\), forcing \(X_\perp=0\). Pentagon and hexagon monodromies are trivial, so the filled sphere gives a finite orbit. In the infinite case this excludes *every* center of higher multiplicity by restarting there. For \(k=1\), \(B=I\) on the two-port block. Negative-degree center charges vanish and positive-degree spikes distinguish their ports.
7. **Missing neighbors.** The orbit of a positive spike evaluation has signed mass \(\sum_{\operatorname{ev}_p=\phi}m(p)=1\). The sum is finite and starts at one by spike separation. Turns preserve it. Expanding (44) with the *same* oriented triangle at both ends gives exactly the same signed edge occurrences by invertibility. This supplies representatives even on arbitrary gate paths. Individual representatives need not follow the path. Replacing signed mass by cardinality has no justification.
8. **Surface.** A represented normal returns after five turns. At a positive center one circuit exchanges distinct opposite evaluations. Hence the cycles have length five or ten. Across pairs give edges, and hexagon circuits counted up to start and direction give triangles. Each base edge sees two distinct base faces and each lifted corner has a unique next corner. This proves the link condition even with parallel edges. Every ten-cycle crosses to a five-cycle by the actual center spokes and Proposition 36.3.

**Implementation distinction.** PC/`Skeleton/{CurvatureObstruction,OrbitPropagation,OrbitSeparation}.lean` instead uses a primal orbit of clear rational signals, a signed parameter and a mixed triple moment. Atomicity says that two nonzero diagonal tests \(M_x(y,y),M_x(z,z)\) force \(M_x(y,z)\ne0\). Spikes satisfy this and conservation preserves it. Testing with center spikes yields separation. [DiscreteCurvature.lean](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/lean/OAI/Geometry/DiscreteCurvature.lean) uses a discrete potential and a 2211 bound in its own distance argument. Its `finite_orbit` only needs the abstract permutation identities used below. The paper's spherical calculation is an independent route.

### A4. Exact geometry and the odd link

**VERIFIED_EXACT.** All numeric comparisons here are reproduced by [geometry.py](astra_n1_checks/geometry.py). For normal edges \(s\), spokes \(t=s/(2\sin\theta)\), write \(a=\cos s,\ b=\cos t\). The spherical cosine rule gives the equilateral angle \(A\), center angle \(C_0\), and other isosceles angle \(N_0\) by
\[
 \cos A=\frac a{1+a},\qquad
 \cos C_0=\frac{a-b^2}{1-b^2},\qquad
 \cos^2 N_0=\frac{b^2(1-a)}{(1+a)(1-b^2)} .
\]
The unsquared cosine of \(N_0\) is positive. All sides here are positive, \(s<t\), the triangle inequalities are strict and perimeters are below \(2\pi\). In the table each angle is in the **open interval of width \(0.001^\circ\) immediately below** the entry. Both tests are \(D_c C_0<360^\circ\) and \(4N_0+A<360^\circ\).

| \(s\) radians | \(\theta\) degrees | \(D_c\) | \(C_0\) | \(N_0\) | \(A\) | Both tests |
|---:|---:|---:|---:|---:|---:|---|
| .01 |17|10|34.002|73.002|60.001|pass|
| .30 |17|10|35.452|74.439|60.753|pass|
| .32 |17|10|35.659|74.643|60.858|pass|
| .40 |17|10|36.647|75.606|61.351|fail|
| .20 |16|11|32.677|74.674|60.333|pass|
| .30 |16|11|33.554|75.538|60.753|fail|

These are rational enclosures from Machin's identity, alternating arctangent and sine/cosine tails, monotonicity and outward rounding. The Euclidean limits \(34,73,60\) and \(32,74,60\) do **not** give upper bounds at positive scale. A degree-five normal has a cyclically independent set of at most two center positions, hence at most four expensive corners. Smaller valence costs at most \(4N_0\). This handles repetitions in links.

**Completeness check.** Bounded local valence alone does not bound the intrinsic diameter. The two fixed spherical shapes and bounded incidence give finitely many one-patch gluings, including identifications. A triangle sits inside the union of all triangles sharing a vertex with it. The minimum nonempty patch-boundary distance is positive by finite compactness. Subdivide paths of bounded length plus one at this uniform scale. Closed balls lie in finite unions of compact triangles and are compact in the induced topology. Constant-speed minimizing sequences now have a uniformly convergent subsequence. A shortest path cannot pass through a positive-defect cone tip, since one sector has angle below \(\pi\) and its two radii admit a strict shortcut. If length exceeded \(\pi\), rotate a strictly interior developed semicircle around its endpoints. A finite chain of aligned charts with switches inside overlaps lifts small rotations even if the development overlaps itself. The resulting corner shortens. Thus diameter is at most \(\pi\) and the bounded-ball argument proves finiteness. This justifies using Euler even when the original surface was assumed infinite.

**Parity check.** Use \(C,N\) for counts, \(e\) for all center incidences, \(h\) for the number of 11-centers, \(D=2N-e,\ L=\sum_{\rm normal}(5-\deg v)\). Mark a center-link edge when the other incident triangle contains a center. At a normal with cyclic neighbors \(c_1,a,c_2,b,d\), the two marks at its position in each respective center link differ, even if \(c_1=c_2\). An odd 11-link must have a failure of alternation. A normal with at most one center incidence can pay for at most one failure from \(D\). A lower-valence normal with two can pay for at most two from \(2L\). Consequently
\[
 h\le D+2L,\quad e\le10C+h,\quad
 12\ge 6\chi=N+L+6C-e
 =6C-e/2+D/2+L\ge C+(D+2L-h)/2\ge C .
\]
This uses \(\chi\le2\), with no orientability assumption. Then \(N\le12+e-6C\) gives \(60\) or \(72\) and totals \(72\) or \(84\). At 12 the limiting strict conditions would require simultaneously \(2\theta<30^\circ\) and \(4(90^\circ-\theta)+60^\circ<360^\circ\), impossible. The coned truncation of the hexagonal tiling is an actual infinite counterexample.

[covers.py](astra_n1_checks/covers.py) checks the connected vertex links, incidence, Euler characteristic and independent centers in the coned truncated dodecahedron and the midpoint-subdivided variants. It finds ten choices of four original vertices meeting every pentagon once. Each gives 12 vertices of degree 11 and 72 of degree 5. The 72-vertex example develops across all faces of the icosahedron with degree seven. Thus neither bound admits a strict improvement under the stated local assumptions.

**Isbell endpoints.** For \(\omega^2+\omega+1=0,\ s=\sqrt3/2\) use the index-seven sublattice \((2-\omega)s\mathbb Z[\omega]\). The norm form \(Q=i^2-ij+j^2\equiv(i+j)^2\bmod3\) skips 2. The six shortest same-color displacements have squared length \(21/4\), and the rest at least \(63/4\), giving a gap at least \(\sqrt{63}/2-1>\sqrt7/2\) for the latter. With \(H\) the closed Voronoi hexagon of radius \(1/2\), take
\[
 v=(5\sqrt3/4,-3/4),\quad p=(\sqrt3/2,-1/2)\in 2H .
\]
All six rotations give \(\|v-p\|^2=7/4\) and the maximum of \((v-p)\cdot(z-p)\) over the other five vertices of \(2H\) is \(-1/4\). Thus the unique minimizer is \(p\). Equality would require offsets \(p/2,-p/2\) by extremality. A translation-invariant lexicographic tie rule cannot select both, since the tied nonzero lattice vectors occur with opposite signs. This also excludes the within-cell diameter 1. One need not assume rotational symmetry of the tie rule. The single-distance implementation instead uses spacing \(4/5\), radius bound \(7/15\), \(16/75<(7/15)^2,\ 14/15<1,\ 112/25>4\) and the norm congruence from \((a+3b)(a-2b)+7b^2\).

### A5. The admissible orbit sizes are sparse

**NEW_THEOREM_CANDIDATE · Exact classification and a sharp six-crossing bound.** In a connected triangular surface over the icosahedron as in §44.3, with local degrees 1 or 2 and no adjacent ramification, the only sheet numbers are
\[
                 d\in\{1,2,4,7\}.
\]
The only sizes of a full orbit of lifted gates are \(60,120,240,420\). The graph of turn cycles has diameter at most **six**. Both maxima occur for the abstract transport relations. Realizability of an extremal action by a plane skeleton is a separate issue.

**Proof of the spectrum.** Pull back the base orientation. By finiteness and \(10C\le2N\), \(6\chi=N-4C\ge C\), strictly positive also when \(C=0\). Thus the surface is a sphere. Counting faces, edges, vertices and branch excess gives
\[
 F=20d,\ E=30d,\ V=10d+2,\ C=2d-2,\ N=8d+4,\ d\le7.
\]
Let \(x_i\) count centers above vertex \(i\). There are \(d-2x_i\) normal lifts. Over a face \(ijk\) exactly \(d-2(x_i+x_j+x_k)\) lifts are all-normal, since the forbidden sheets at the three corners are disjoint. These counts sum to \(20d-10C=20\). For odd \(d\) every count is positive odd, hence one. Around each vertex, adjacent pair sums on its five-link are constant, forcing all five entries equal. Connectedness through triangles makes all \(x_i\) equal, so \(d=1\) or 7.

For even \(d\) use
\[
 y_i=d-2x_i-\sum_{j\sim i}x_j\ge0,\qquad
 \sum_i y_i=2(7-d).
\]
Indeed \(2y_i\) is the sum over normal lifts of \(i\) of two minus their center incidences. In degree six there would be at most two base vertices admitting a defective normal (one with at most one center incidence), and at least one such normal exists. Its five-link has at least three consecutive all-normal triangles. Each of the two intervening edges is bordered by two all-normal triangles, forcing its other endpoint defective too, since an ordinary normal sees only one such triangle. The middle triangle would project to three distinct defective bases. Contradiction.

**Classification up to symmetry.** The following table gives maximum distance from a center and the full diameter. Branch multiplicities omit zero entries. These are counts of centers over base vertices, not cycle lengths.

| \(d\) | \(V\) | branch multiplicities and placement | center eccentricity | diameter |
|---:|---:|---|---:|---:|
|1|12|none|—|3|
|2|22|two singles at distance 2|3|4|
|2|22|two antipodal singles|3|3|
|4|42|three doubles|4|4|
|4|42|two doubles and two singles|4|5|
|7|72|twelve singles|6|6|

* The connected double cover branched at two distinct sites is unique by the parity monodromy. Take either nonadjacent pair type. An edge joining the two branch sites would violate independence.
* For degree four, [atlas.py](astra_n1_checks/atlas.py) tests all \(\binom{17}{6}=12376\) multisets of six branch units on twelve vertices. The face and \(y_i\) constraints leave 210 vectors. In every one the singleton sites, if any, induce a connected graph. Here is a way to use just that small enumeration. Choose an embedded tree on those sites and a disk neighborhood missing the doubles. Adjacent simple branch cycles are disjoint transpositions in common sheet coordinates along the edge, since otherwise there is an edge between centers. Root the tree and transport the coordinates along it. Peripheral generators based on paths along a thin thickening of the tree give a generating system for the punctured disk. At each child the transposition must be the complementary pair to its parent's. Choices of side around that parent only conjugate by the parent transposition, which preserves both pairs. Thus all these generators preserve two fixed pairs. With at most one other puncture the sphere product relation forces the last generator to preserve the pairs too, contradicting transitivity.
* Three doubles must occupy an independent triple, unique up to base symmetry (fix a pole, then choose a nonedge of the opposite pentagon). Their three permutations are the distinct nonidentity elements of the regular Klein four group by the product relation. With two doubles the sites must be distance two, since antipodes have no common nonneighbors. The two available common nonneighbors are adjacent and carry complementary transpositions. Their product is one double transposition. The two other double transpositions must occupy the two double sites in either order, exchanged by conjugating with one singleton transposition. These are all the monodromy choices up to sheet relabeling. Both types occur by truncating a cube, midpoint-subdividing four truncation triangles meeting each original face twice and coning the enlarged octagons. The eight selections split 2 and 6.
* In degree seven every normal has two center incidences and lies on exactly one all-normal triangle. Delete the centers and contract these disjoint triangles. Around every deleted center the sides adjoining an all-normal triangle alternate with sides adjoining another center triangle, by the same two-mark argument. The quotient is a cubic spherical map with twelve pentagons. Equivalently, its flag triangles carry the spherical angles \(\pi/3,\pi/5,\pi/2\) at vertex, face and edge centers. The incidence counts \(6,10,4\) remove all cone singularities. The complete simply connected sphere therefore develops isometrically to the round sphere with the dodecahedral flag tessellation (successive flags are forced across each side). This argument with incidence flags also handles initially repeated incidences. Inverting contraction gives exactly the coned truncated dodecahedron. A base development is fixed by one oriented flag. Its monodromy is \(S_7\), since it is transitive and generated by the twelve simple branch transpositions.

**Independent finite check.** Gauge sheet numbers so transitions on a dual spanning tree are identity. Its complementary primal edges form a tree. Work leaves to root. The five-step permutation at a nonroot determines the unique unknown parent-edge transition. Conjugate the first nonidentity permutation to a fixed representative, then range over all allowed involutions at remaining sites. Check the root permutation, transitivity, every across pair and all triangular relations. The surviving labeled runs are \(30+6\) for two sheets and \(40+86\) for four. These gauge-dependent numbers are not isomorphism counts. Breadth-first searches on all survivors and the constructed degree-seven surface give the table. [results.txt](astra_n1_checks/results.txt) records both computations.

**Extension to the exact abstract Lean interface.** Suppose a transitive set has \(r^{10}=s^2=(rs)^3=1\) and at every \(x\), \(r^5x=x\) or \(r^5sx=sx\). Take the orbit of one pair under the diagonal action with the 60 ordinary oriented icosahedral edges. It surjects on each factor. The second coordinate forces edge and face cycles of lengths exactly two and three, turn cycles of length five or ten, and three distinct vertex images per face. Glue the oriented triangles along the paired edges. Vertex links are the turn cycles, and separation lifts because the second coordinate is fixed by \(r^5\). Apply the preceding proof upstairs and project. Even a degenerate original action has at most **420 states**, at most **72 turn cycles** and diameter at most **6** after contracting turns. The four exact sizes listed above apply to honest covers only.

### A6. Effective obstructions before any unit-distance extraction

**NEW_THEOREM_CANDIDATE · A separated-pair test for the skeleton.** Retain the connected §43 skeleton hypotheses, local finiteness, finite-support transport, edge agreement, the metric estimates of §36 and a seed. Omit the infinitude assumption. Every vertex is within six steps of the form “one skeleton edge followed by zero or one Near move” of a seed, with the following choice of seed. If there is any higher multiplicity center, start there. Otherwise start at any center. In particular the diameter in the embedded skeleton coordinates is at most \(48D<96\). Thus **two vertices separated by at least 96 already give a contradiction**, provided the transport identities hold globally.

For a higher multiplicity seed the constant-block norm argument makes all pentagon tours trivial. There is only one orbit state per gate and at most three crossings are needed by the base diameter. For all multiplicities one use the six-crossing theorem. In either case, choose a representative evaluation at the target vertex by actual-edge propagation. Use a shortest path to its turn cycle and adjust the final turn to the precise evaluation. Carry the original **voice** along this short path. The pairing with the endpoint evaluation stays nonzero independent of which long path first produced it. By (46), a nonzero destination charge requires a nonzero summand on an actual edge with nonzero source amplitude. Multiplication by \(B\) can spread that support only by Near or inside the same center. Turns do not spread it to different vertices. Induct on the number of crossings. Each crossing costs at most \(3D+D\) in the plane by Proposition 36.3 and §36.3. The bound is on displacement of **every representative**, so multiplicity of representatives cannot invalidate it.

**NEW_THEOREM_CANDIDATE · A purely local boundary test.** In a compact triangulated surface with nonempty boundary in the component considered, assume distinct triangle corners, independent centers, interior normal valence at most five and interior center valence at most ten. Boundary valences are free. Every vertex is at graph distance at most **10** from the boundary, and every center at most **9**.

Use \(\cos s=a=.94342,\ \cos t=b=.83888\). The same exact angle tests give \(C_0<36^\circ,\ N_0<74.755^\circ,\ A<60.960^\circ\). A shortest intrinsic path to the boundary has length at most \(\pi\) by the interior semicircle argument. Label vertices by graph distance to the boundary. Interpolate affinely on each planar chord triangle and pull back by inverse radial projection. Labels in a triangle differ by at most one. If nonconstant, two coincide and the affine gradient has norm at most \(1/h\) for minimum chord altitude \(h\). Put
\[
 B=2(1-a),\quad S=B\ \text{or}\ 2(1-b),\quad H=S-B/4,\quad
 h^2=BH/S,\qquad \delta^2=1-S^2/(4H).
\]
Here \(\delta\) is the distance from the sphere center to the chord plane. Direct rational comparison gives \(h\delta>.2857>\pi/11\) for both shapes. The inverse projection \(y=\delta x/(n\cdot x)\), for unit plane normal \(n\), has tangent operator norm at most \(\|y\|^2/\delta\) by differentiating. So each complete level costs at least .2857. This alone proves ten.

For a nonconstant triangle let \(u\) be the fractional interpolated level. The total barycentric weights on the two levels are \(u,1-u\), giving \(\|y\|^2\le 1-2(1-a)u(1-u)\) by the chord-distance identity. Integrating the reciprocal, or bounding it by \(1+2(1-a)u(1-u)\), charges at least \(.2857(1+(1-a)/3)\) per complete level. Even using the weaker divisor 6 suffices. From a center the first level requires exiting its star or reaching another vertex, costing at least the spherical altitude \(\arccos(b/\sqrt{(1+a)/2})>.552\). Along any radial side the endpoint costs at least as much. Since
\[
 .552+9(.2857)(1+(1-a)/6)>\pi,
\]
a tenth level from a center is impossible. These estimates are in `geometry.py`. The path argument uses total variation, so excursions back across a level cause no problem.

**GAP_OR_RISK_FOUND.** Neither a 420-state abstract orbit nor a radius-ten patch is a 420-point unit-distance witness. The state relations and the boundary triangulation already assume the output of the analytic, regular-cover and map arguments. An arbitrary truncation of the plane input need not inherit those relations. A finite extraction would need a quantitative passage through these earlier steps.

### A7. A quantitative finite-graph advance by a different route

**NEW_THEOREM_CANDIDATE · Every finite plane unit-distance graph with at most 245,622 edges is six-colorable.** Equivalently, a seven-chromatic witness needs **at least 245,623 edges**, 112 above the minimum forced by Theorem 2 of [O'Neill, Kirkby, Astra and Fable](https://charlesponeill.com/maths-releases/hadwiger-nelson/hadwiger-nelson.pdf). Their Theorem 1 gives the separate 10,690-vertex lower bound. This is an exclusion of small witnesses, in the opposite direction from exhibiting a finite graph that forces seven. The improvement uses their wave and star method, independently of the voice machinery.

**Input and alteration.** Use the pinned [complete wave and code](https://github.com/charlieoneill11/maths-releases/tree/df499d7f102b99d02b0d596fc01eeff966f0b902/hadwiger-nelson/code), specifically `cap22_finite_edge_profile.json`, `cap22_finite_edge.py` and `cap22_finite_star.py`. [edge_bound.py](astra_n1_checks/edge_bound.py) checks all three input digests. The profile has \(x=X/10^{12}\) with \(X=923677693607,\ H=1/2\). The piecewise-affine symmetries, width, slope and half-profile monotonicity tests pass. Corollary 16's 524,288 midpoint calculation with 100-bit Arb, including the rational error \(1/412316860416\), gives
\[
       p_E\le 2038573446989/500000000000000000 .
\]
The new computation separates the first two Fourier-box families from the right-wall family, keeps their two angular tests coupled through the same star, and uses 160 frequencies. This preserves information lost by applying one frequency to the whole union.

**Proof.** Suppose a graph with \(m\) edges is not six-colorable. Translate and rotate uniformly in the wave's period cell and angular circle. Write \(Z\) for the number of monochromatic edges, \(C_v\) for the incident count and \(L_v\) for the indicator that all six colors appear among neighbors. If \(Z=1\), both endpoints are locked, since otherwise recolor one endpoint. For \(Z\ge2\) use \(Z/2\ge1\). Thus
\[
       1\le Z/2+\tfrac14\sum L_v
        =Z-\tfrac14\sum(C_v-L_v).
\]
For degree \(d>0\) and neighbor directions \(\phi_j\), put \(s_k=d^{-1}\sum e^{ik\phi_j}\). At a point in box \(b\), choose a function \(g\le1_{\rm own}-1_{\rm alternate}\) on the unit circle. Then \(C_v-L_v\) dominates the positive part of \(\sum_j g(\theta+\phi_j)\). Using \([u]_+=(u+|u|)/2\) and the \(k\)-th Fourier coefficient to bound the integral of the absolute value gives normalized credit at least \([\widehat g(0)+|\widehat g(k)||s_k|]_+/2\) after dividing by \(d\). A native angular fraction \(f\) gives the separate \([f-1/d]_+\) test. The twelve disjoint copies modulo area \(6xH\) in Lemmas 6 and 23 convert these to integrated lower bounds. Isometries preserve \(|s_k|\).

The original arc routine encloses twice the pointwise difference by center \(v\) and radius \(e\). For the Fourier tests use the *fixed lower function* \((v-e)/2\) on that entire arc, computing its own Fourier coefficients. In particular an unresolved alternate gets value \(-1\), an unresolved native alone gets 0. This is valid because the hypothesis is one-sided. One cannot take arbitrary lower approximations of a function and infer a lower bound on the original Fourier modulus. Here the inequality is applied to the new function itself. Native boxes are computed first with the original positive-arc test. The quadrant parametrization uses \(2\arctan(i/131072)\), rational endpoints for the circle coordinates and outward interval evaluation of the integrals. Seams have angular measure zero.

Use the 14,464 disjoint Fourier rectangles of §3.3 of the cited paper, ordered as in the code. Partition after 4,464. With the native rectangle present, retain only the 14,148 disjoint Fourier boxes outside it. For a group \(G\) let \(z_G\) be its actual normalized integrated credit in units \(10^{-12}\). A row has area \(a_b10^{-12}\) and downward-rounded mean and modulus \(\mu_b,h_{bk}\) in units \(10^{-10}\). For **each group separately** and every \(k\),
\[
 X z_G\ \ge\ 200\sum_{b\in G}a_b[\mu_b+h_{bk}|s_k|]_+ .
\]
Suppose the combined group credit is below \(B\). For a closed interval \([l,r]\) covering the possible \(z_L\), use \(z_L\le r,\ z_R\le B-l\). To get a cap at budget \(b\), take any subset of the group, drop positive parts there and put \(A=200\sum a_j\mu_j,\ D=200\sum a_jh_{jk}\). If \(D>0\), \(A+D|s_k|\le bX\). Round \((bX-A)/D\) upward to the \(1/T\) grid for \(T=10^8\), cap at one, and take the smaller of the two regional caps \(t_k/T\). A negative upper bound already contradicts feasibility. Sorting by activation threshold only chooses subsets. The checker verifies the integer inequality for each nontrivial cap. No floating-point optimization is used to establish it.

The nonnegative Fejér kernel at all ordered pairs of directions, retaining the diagonal, requires
\[
 1+2\sum_{k=1}^{K}(1-k/(K+1))|s_k|^2\ \ge\ (K+1)/d .
\]
For \(K=160\) the certificate bisects \([0,B]\) until every closed subinterval has strictly positive integer slack
\[
 (K+1)^2T^2-d_{\max}\big((K+1)T^2+2\sum_{k=1}^K(K+1-k)t_k^2\big).
\]

| degrees | guaranteed native credit in \(10^{-12}\) | \(B\) | leaves | minimum slack |
|---|---:|---:|---:|---:|
|1–23|0|11720|8|4258105521503236664|
|24|333|11387|18|150849247428063712|
|25–28|1714|10006|23|243945829526594048|
|29 and up|more than 11720|—|—|native test alone|

The 252 native squares give a nondecreasing bound in \(d\). The exact values used and the entire interval partition are in [edge_certificate.json](astra_n1_checks/edge_certificate.json). All cases therefore give \(\mathbb E(C_v-L_v)\ge11720\cdot10^{-12}d\). Isolated vertices contribute zero. Summing and using \(\sum d=2m\) proves
\[
 1\le m\frac{2035643446989}{500000000000000000},\quad
 245622\cdot2035643446989<500000000000000000
 \le245623\cdot2035643446989 .
\]
The proof relies on the cited wave geometry and quadrature error analysis. The new part is the regional inequality and finite certificate, with no claim here to a proof-assistant replay or a literature-wide record.

### A8. A spherical limit theorem

**NEW_THEOREM_CANDIDATE · Single chord, measurable colorings.** Let \(p_k(R)\) be the infimum over measurable \(k\)-colorings of the radius-\(R\) two-sphere of the probability that a uniform point and a uniform point on its unit-chord circle agree. Then
\[
                 \lim_{R\to\infty}p_k(R)=B_{k,2}(\delta_1)
                 =\sup_{G\ {\rm plane\ unit}} b_k(G).
\]
Here \(b_k(G)\) is the minimum monochromatic edge fraction of a finite graph with at least one edge. The second equality and approximation by periodic plane colorings are the unit-segment theorem of [Finite tests for Euclidean distance colorings](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/intro.tex). The first equality is the proposed transfer. In particular **all sufficiently large spheres require at least seven colors even in the weak measurable sense**, with a uniform positive six-color collision probability. This consequence uses the plane lower theorem through existence of a finite obstruction. The lower-limit proof needs only that existence for strict positivity.

**Lower limit.** Let \(B_R\) be unit-chord averaging on the sphere with ordinary area. It is a self-adjoint contraction by rotational invariance and reversibility. For two steps the chord from the start has law
\[
 z=D_R|\sin(\theta/2)|,\quad
 D_R=2R\sin\alpha=\sqrt{4-R^{-2}},\quad
 \cos\alpha=1-1/(2R^2)
\]
with \(\theta\) uniform. Indeed the start and end lie on the same circle about the intermediate point. Spherical annulus area is \(2\pi z\,dz\), giving the two-step density per unit area
\[
 K_R(z)=\frac{\mathbf1_{0<z<D_R}}{\pi^2 z\sqrt{D_R^2-z^2}} .
\]
It integrates to one. This second step removes the singular support of one-step averaging.

In the north chart \(X_R(x)=(x,\sqrt{R^2-|x|^2})\) the area density \(w_R=R/\sqrt{R^2-|x|^2}\) tends uniformly to 1 on every fixed disk. The pulled-back two-step kernels including both Jacobians converge in \(L^1\) on products of fixed disks to the flat kernel \(D=2\). To check the moving singularity, truncate at chord distance \(\eta\) from 0 and \(D_R\). The removed radial masses are uniformly \(O(\eta)\) and \(O(\sqrt\eta)\) by the formula. The bounded truncated kernels converge almost everywhere. Thus for bounded functions \(g_R\) supported on such a disk and tending weak-* to zero in chart coordinates,
\[
           \|B_R g_R\|_2^2=\langle g_R,B_R^2g_R\rangle\longrightarrow0 .
\]
Indeed replace the limiting kernel in \(L^1\) by finite sums of products of indicator functions. Fixed \(L^2\) functions are handled by continuous compactly supported approximation and the contraction bound. For a continuous function the unit circle in the chart converges uniformly on compact subsets to the translated planar unit circle, using a tangent orthonormal frame converging to the horizontal one. This proves local **strong** convergence of the averaged fields along any weak-* convergent bounded subsequence. Multiplication of two weak limits without this step would be invalid.

Take nearly optimal colorings along a sequence realizing the lower limit. For fixed \(M\), rotate each by Haar averaging so the integral over the disk \(D_M\) in chart Lebesgue coordinates of \(\sum_i f_{i,R}B_R f_{i,R}\) is at most \(|D_M|\) times the global agreement probability. Restrict fields to \(D_{M+3}\), harmless for the inner disk. Pass to a weak-* subsequence with limit a probability vector \(f\). Strong convergence above passes the integral to \(\sum f_i B_{\rm flat}f_i\).

Fix any finite plane unit graph inside a disk of radius \(L<M\). Rotate it uniformly, translate its origin uniformly in \(D_{M-L}\), then color its vertices independently with probabilities \(f\) at their locations. The expected bad-edge fraction is at least \(b_k(G)\). For each edge, change the translation variable to the first endpoint and enlarge its integration domain to \(D_M\), using nonnegativity. The direction is uniform after this enlargement. Hence
\[
 b_k(G)\le\frac{|D_M|}{|D_{M-L}|}\liminf_{R\to\infty}p_k(R).
\]
Let \(M\to\infty\) then take the supremum. No common subsequence for different \(M\) is needed.

**Upper limit.** Fix a periodic measurable plane coloring and a large length \(L\). On the sphere take a maximal chord-\(L\)-separated net and its nearest-site cells. Each cell lies in its site's chord-\(L\) cap. The fraction of starting points within intrinsic distance 2 of a cell edge is \(O(1/L)\), uniformly for \(R>10L\). Indeed disjoint chord-\(L/2\) caps have area \(\pi L^2/4\), each site has boundedly many neighbors within \(2L\) by the same packing, and each bisector is a great circle whose portion in the cap has length \(O(L)\). Cover each such arc by \(O(L)\) caps of fixed radius. A unit chord has geodesic length below 2. For pairs away from those boundary strips project the cell onto its site's tangent plane, then use an independent uniform planar rotation and period translation. The projected separation is \(1+O(L^2/R^2)\) uniformly by the cap slope bound. The plane agreement probability averaged over translation and rotation is continuous in length by \(L^2\)-continuity of translations on the period torus. Averaging the random colorings bounds the limsup by the plane probability plus \(O(1/L)\). Let \(L\) grow and then optimize over periodic colorings.

**OPEN_FRONTIER · Unrestricted sphere and space.** For any open distance band containing one, an arbitrary proper spherical coloring would induce a Borel one for the exact chord by assigning each sufficiently fine net cell its representative's color. This gives an unrestricted band consequence. For one exact chord a nonmeasurable coloring has no corresponding Haar average in this argument. Small metric perturbations do not preserve exact edges. The plane's discrete-amenable motion argument does not directly pass to all three-dimensional rotations. The icosahedral quotient works because each link lifts every other label exactly once and the relevant faces and links are two-dimensional. For instance the antipodal quotients of the 24-cell and 600-cell have 12 and 60 vertices with degrees at most 8 and 12, respectively. Neither gives that complete-label rule. I obtain no improved unrestricted bound in \(\mathbb R^3\), no unrestricted single-chord seven theorem and no explicit finite plane witness. The companion's effective constructible search already precludes treating mere enumerability as a new simplification.

## B. What is missing at the first measurable

### B1. Deciding the stated remainder

**VERIFIED_EXACT · Relative to the V3 hypotheses and the published Becker theorem, \(\mathrm{LowerBound}(W)\) and \(\mathrm{NoMeasures}(W)\) both hold.** The status in ordinary mathematics differs from the status in the particular formal environment.

I checked [Further.lean](raw_t0/n1_canonical_det/od_v3/full/lean/V3Main/Further.lean) lines 37–60 and [Review.lean](raw_t0/n1_canonical_det/od_v3/full/lean/V3Becker/Review.lean), then followed the imports at [ordinal-determinacy 945131d](https://github.com/SerafimBatzoglou/ordinal-determinacy/tree/945131d4bd17d50454a94099e61a6e927960883f). The decisive sources are [Becker.lean](https://github.com/SerafimBatzoglou/ordinal-determinacy/blob/945131d4bd17d50454a94099e61a6e927960883f/lean/V3Transfer/Becker.lean#L16-L42), [Least.lean](https://github.com/SerafimBatzoglou/ordinal-determinacy/blob/945131d4bd17d50454a94099e61a6e927960883f/lean/V3Transfer/Least.lean), [Functions.lean](https://github.com/SerafimBatzoglou/ordinal-determinacy/blob/945131d4bd17d50454a94099e61a6e927960883f/lean/Cutoffs/Functions.lean#L13-L24) and the [invariant-intersection proof](https://github.com/SerafimBatzoglou/ordinal-determinacy/blob/945131d4bd17d50454a94099e61a6e927960883f/paper/invariant.tex).

Use \(J_X=N^X,\ H_X=\mathrm{HOD}^{J_X},\ \lambda_X=\omega_1^X\) and \(I_X=I_\infty(X,\varnothing)\). The direction of `Geology.Ground W X` is that \(W\) is a ground of \(X\), including the trivial extension. The intersection is taken over the **interior** HODs of the canonical models in the set-forcing extensions. Ordinary generic HOD is different. `Cutoffs.Measurable D α` asks for an uncountable internal cardinal and \(U\in D\), a nonprincipal ultrafilter deciding the internal subsets and satisfying internal completeness below \(\alpha\). There is no requirement that \(U\) decide new external subsets.

Under `Integration.Joint Ω D K W`, `V3Main.exact_remainder` proves
\[
 \left[\forall X\ \neg\exists\alpha\ \operatorname{Meas}^{I_X}(\alpha)\right]
 \ \longleftrightarrow\
 \left[\forall X\ \forall\alpha<\lambda_X\
                       \neg\operatorname{Meas}^{H_X}(\alpha)\right]
\]
where \(X\) ranges as above. The code makes the boundary ordinal an explicit quantified variable with an `OmegaOne` antecedent. The nontrivial facts available before Becker are
\[
 \begin{gathered}
 J_X\models\mathsf{ZF}+\mathsf{DC}+\mathsf{AD},\qquad
 \omega_1^{J_X}=\lambda_X,\qquad H_X\models\text{“}\lambda_X\text{ is measurable”},\\
 I_X=I_W=:I,\qquad V_{\lambda_X}^{H_X}=V_{\lambda_X}^I\prec I,\qquad
 (\lambda_X^+)^{H_X}=(\lambda_X^+)^I,\qquad
 H_{\lambda_X^+}^{H_X}=H_{\lambda_X^+}^I .
 \end{gathered}
\]
In V3 the AD step uses canonical weak universality and DC. Invariance of sentence truth alone would not imply the displayed rank or hereditary-size agreements.

**The external input is exactly on point.** [Sargsyan, *Hod Mice and the Mouse Set Conjecture*, Theorem 0.2(3), printed p. 3](https://sites.math.rutgers.edu/~gs481/memo1111.pdf#page=12) states under AD that \(\omega_1\) is HOD's first measurable. The \(V=L(\mathbb R)\) qualification in part (1) does not govern part (3). See also [Sargsyan, *Descriptive inner model theory*, Theorem 3.1(3)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/06641B957E4E983C4BE9DD59987658DF/S1079898600009045a.pdf/div-class-title-descriptive-inner-model-theory-div.pdf#page=36) and the attributed [Becker–Moschovakis source](https://doi.org/10.1017/CBO9781139519694.005). I use the published statement, without claiming an independent reconstruction of its proof. Even retaining DC in the background suffices in each \(J_X\).

Apply this theorem **inside \(J_X\)**. Its \(\omega_1\) is precisely \(\lambda_X\). This proves the right side immediately. For a structural proof of the implication, measurability of \(\alpha<\lambda_X\) in \(H_X\) is absolute to its \(V_{\lambda_X}\). The ultrafilter, subsets, sequences of length \(<\alpha\) and witnesses to noncardinality have ranks bounded by \(\alpha\) plus a fixed finite allowance, below the inaccessible \(\lambda_X\) in \(H_X\). Every internal measurable in the cut is also one in \(H_X\). If \(I\) had *any* measurable, the parameter-free existential sentence would reflect to \(V_{\lambda_X}^I\), hence give one below \(\lambda_X\) in \(H_X\), impossible. This argument handles putative measurables far above \(\lambda_X\) without trying to preserve a particular measure through all forcing.

**Smaller sufficient input.** Once the invariant cut theorem holds, it suffices to know the lower half of Becker at just **one** such \(J_X\), for instance \(J_W\). The common \(I\) has no measure by that one cut. Conversely every cut then yields the uniform lower bound by the same absoluteness argument. Thus one instance, the uniform remainder and absence of measures are equivalent in this setting. No extra comparison axiom above \(\mathsf{AD}_{\mathbb R}\) or \(\mathsf{UA}_{\rm Ord}\) is needed to discharge this step. This is a reduction of hypotheses for the remainder. It gives no consistency-strength lower bound for the entire canonical-model construction.

**GAP_OR_RISK_FOUND · Formal scope.** `V3Transfer.BeckerLowerBound` quantifies over every coded `ModelsZF D` satisfying AD, and is explicitly a premise of `V3Main.from_literature`. `first_measurable_candidate` supplies AD, the ordinal match, measurability at the boundary and the equivalence. It does not discharge the general lower bound. `V3Becker.with_opening` has a Vopěnka structure hypothesis, obtains a transitive-model construction, includes `Further` and the Ramsey conclusion, and does not by itself prove the literature premise. An explicit premise is not a hidden axiom. The internal interpretation of a transitive set's HOD matters, especially if the set is countable externally.

### B2. A sharp forcing and rank obstruction

**NEW_THEOREM_CANDIDATE · Exact survival criterion.** In the parameter-free setup fix \(X\), put \(\lambda=\lambda_X,\ H=H_X\), and in the surrounding \(X\) define
\[
 U_X=\{A\in\mathcal P^I(\lambda): A\text{ contains an }X\text{-club in }\lambda\}.
\]
This is an element of \(H\), a normal measure there. For every further set-forcing extension \(Y\) of \(X\),
\[
             \boxed{U_X\in H_Y\quad\Longleftrightarrow\quad
                    \omega_1^Y=\omega_1^X.}
\]
In the preserving case \(U_X=U_Y\). In the raising case **every** old \(H\)-measure on \(\lambda\) disappears from \(H_Y\).

**Proof.** The quasi-club computation in the invariant theorem identifies the internal filter test on canonical sets of countable subsets with containing an exterior club. Push it forward by supremum and restrict to \(H\). On \(\omega_1\) this is just the exterior club test, by the club of countable initial segments. Definability of the restriction in \(J_X\) and hereditary definability of its members place the whole restriction in \(H\). The hereditary agreement gives \(\mathcal P^I(\lambda)=\mathcal P^H(\lambda)\). Normality follows by diagonal intersection of exterior clubs for any \(\lambda\)-sequence in \(H\), and nonprincipality follows from tails. A fixed ground club remains closed and unbounded as an ordinal set. When \(\lambda\) stays \(\omega_1\), the common power set stays fixed by invariance, and either \(A\) or its complement already contains a ground club. Two disjoint clubs cannot occur at the still regular uncountable \(\lambda\). Hence the restrictions coincide. This argument does not assume general stationary-set preservation.

Now any \(H\)-measure \(U\) on \(\lambda\) has rank exactly \(\lambda+1\), since its elements are subsets of \(\lambda\) and it contains \(\lambda\) itself. If \(U\in I\), agreement on subsets and \(I\subseteq H\) give a measure in \(I\), a contradiction. If \(\lambda_Y>\lambda\) then \(\lambda+1<\lambda_Y\). Membership of \(U\) in \(H_Y\) would put it in \(V_{\lambda_Y}^{H_Y}=V_{\lambda_Y}^I\), the same contradiction. In particular intersection over only the \(\omega_1\)-preserving extensions retains the canonical measure as a set. A **single** raising extension suffices to lose it.

**Exact rank and approximation.** More generally let \(\chi\) be any uncountable regular cardinal of \(X\). Collapse below \(\chi\) to obtain \(Y\) with \(\omega_1^Y=\chi\) and set \(H=H_Y\). The invariant theorem still uses the same \(I\). Then
\[
 V_{\chi+1}^H=V_{\chi+1}^I,\quad
 V_{\chi+2}^H\ne V_{\chi+2}^I,\qquad
 H_{\chi^+}^H=H_{\chi^+}^I .
\]
Here \(+1,+2\) are ordinal increments and \(\chi^+\) is the common internal successor cardinal. Indeed \(V_\chi\) is common and of size \(\chi\) in \(H\), so each of its subsets in \(H\) has hereditary size at most \(\chi\). Conversely \(I\subseteq H\). The measure separates the next rank. Full second-order truth about the common \(V_\chi\) with internal relations agrees, while a measure requires collecting subsets one type higher.

For every \(a\in I\) of \(I\)-size at most \(\chi\), \(a\cap U_Y\) is a family of at most \(\chi\) subsets of \(\chi\) in \(H\), so belongs to the common hereditary cut regardless of the rank of \(a\). Thus \(U_Y\subseteq I\) is \(\chi^+\)-approximated by \(I\) in \(H\), yet \(U_Y\notin I\). **The pair \(I\subseteq H\) fails \(\chi^+\)-approximation.** Any proposed descent of this extender fragment by approximation fails at precisely the family whose assembly is needed. This is compatible with a completely different approximation theorem for the pair \(N\subseteq V\) in Goldberg.

