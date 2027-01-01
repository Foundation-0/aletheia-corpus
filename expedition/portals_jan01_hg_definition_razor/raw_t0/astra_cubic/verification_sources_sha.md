# Finiteness of the three-primary Tate–Shafarevich group

**Source and application record · 29 December 2026.** The external input is a theorem verified in Lean. The comparison with the notation of the manuscript and the arguments below are ordinary mathematical proofs. The project accepts Lean-verified theorems alongside the published results permitted by [Protocol A, framework edition 2 with the December amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md#fix-the-target-and-trust-boundary).

| Entry | Scope |
| --- | --- |
| [SHA-01](#sha-01) | Exact theorem and formal objects |
| [SHA-02](#sha-02) | Verification record and allowed axioms |
| [SHA-03](#sha-03) | Local conditions and the mathematical implication |
| [SHA-04](#sha-04) | Textual editions and corrections |
| [SHA-05](#sha-05) | Final twists in the cubic-surface argument |
| [SHA-06](#sha-06) | Plane cubics and the genus-one stopping argument |
| [SHA-07](#sha-07) | Effective finite descent for an elliptic curve over $\mathbf Q$ |
| [SHA-08](#sha-08) | Versions of the applications reviewed |

## SHA-01

**Exact input.** For each number field $k$ and each abelian variety $P/k$, put

$$
\operatorname{Sha}(P/k)=\ker\left(H^1(k,P)\longrightarrow\prod_v H^1(k_v,P)\right),
\qquad X(P)=\operatorname{Sha}(P/k)[3^\infty].
$$

The conclusion used is that $X(P)$ is finite. The [OpenAI family 386 guide, lines 14 and 28](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md#L14-L28) identifies the general theorem. Its fully qualified name is `SAV.AbVar.finite_tateShafarevich`. The [challenge declaration, lines 126–128](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.lean#L126-L128) in namespace `SAV.AbVar` has the following signature.

```lean
theorem finite_tateShafarevich (k : Type) [Field k] [NumberField k] (A : AbVar k) :
    Finite A.tateShafarevich
```

The [solution declaration, lines 106–117](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean#L106-L117) has precisely these arguments. Here `Finite` applies to the entire underlying type of the subgroup. There is no choice of prime, bound on dimension, reduction hypothesis, rank assumption, or conjecture among the arguments.

* [Lines 52–85](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.lean#L52-L85) require a proper geometrically integral group scheme over $\operatorname{Spec}k$ and give its commutative point groups. Every abelian variety in the applications supplies this structure. Number fields and their finite-type schemes admit models in the indicated universe.
* [Lines 87–113](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.lean#L87-L113) give the action of $G_k$ on $P(\bar k)$ by transport of points with the discrete topology. The representation is over $\mathbf Z$.
* [Lines 36–41](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.lean#L36-L41) take the intersection of kernels for the indicated family of fields. [Lines 117–124](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.lean#L117-L124) specialize to degree one, to all infinite places, and to all height-one primes of the ring of integers with their adic completions. This includes primes above three and all bad places.

The challenge imports Mathlib alone. Its `sorry` marks the required proof. The [configuration](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.json#L1-L14) selects a separate solution module and the single theorem named above.

## SHA-02

**Verification evidence.** The checked OpenAI revision is [`25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.lean). Andrew V. Sutherland, [*Verification files for Lean proofs of the weak Birch and Swinnerton-Dyer conjecture and related results*](https://math.mit.edu/~drew/openai-bsd/), MIT, 19 December 2026, updated 24 December at 04:33 UTC, reports eight successful checks for `ShaAV` on 20 December and the same result on 24 December on fresh isolated machines. Each export was byte-for-byte identical across runs.

* The [challenge name list](https://math.mit.edu/~drew/openai-bsd/challenge/names-ShaAV.txt) and [OpenAI configuration](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.json#L4-L13) specify the theorem. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The successful comparison excludes a dependency of this result on `sorryAx`, a postulated finiteness theorem, or another extra axiom.
* The [first comparator log](https://math.mit.edu/~drew/openai-bsd/record/check-shaav/ShaAV-comparator/log) and [repeat comparator log](https://math.mit.edu/~drew/openai-bsd/record/recheck-shaav/ShaAV-comparator/log) record Lean kernel acceptance and exit status zero. The [con-leche](https://math.mit.edu/~drew/openai-bsd/record/check-shaav/ShaAV-con-leche-compare/log) and [con-ron](https://math.mit.edu/~drew/openai-bsd/record/check-shaav/ShaAV-con-ron-compare/log) comparisons name the general theorem. Their count of one justified challenge axiom refers to the proof obligation discharged by the solution.
* The [repeat timeline](https://math.mit.edu/~drew/openai-bsd/record/recheck-shaav/timeline.txt) records the isolated challenge build, the expected single challenge placeholder, the solution hash check, and successful exits for the challenge export, comparator, two further comparisons and four additional kernel runs. Nanoda was run separately even though `enable_nanoda` is false in the comparator configuration.

The source build used Lean 4.34.1 with Mathlib [`d13f23b723b8a846827a245b89c10fc7d3f11612`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The [verification instructions](https://math.mit.edu/~drew/openai-bsd/) specify `lean4export` v4.34.0 built with Lean 4.34.1, the Lean 4.36.0 comparator and the 4.37.0-rc2 comparison tools. The [published SHA-256 manifest](https://math.mit.edu/~drew/openai-bsd/exports/SHA256SUMS) identifies the uncompressed inputs.

| Export | SHA-256 |
| --- | --- |
| `ShaAV-challenge.ndjson` | `fd8db81e3eb0f2c8acaf7bb09a9f2442450db753b890a81a081dc75491381d82` |
| `ShaAV-solution.ndjson` | `deea1ee91dd25e79e9e35595e8e3d24dd0ed5fe3871f19321c8db211500d05fc` |

The comparison can be repeated with the uncompressed published exports and the pinned `ShaAV.json` in the same directory, under the indicated toolchains.

```sh
lake comparator --config ShaAV.json --challenge-from-export ShaAV-challenge.ndjson --solution-from-export ShaAV-solution.ndjson
con-leche --compare ShaAV-challenge.ndjson ShaAV-solution.ndjson
con-ron --compare ShaAV-challenge.ndjson ShaAV-solution.ndjson
```

This record relies on the public theorem, the pinned formal sources and Sutherland’s reported checks. The exports were neither downloaded nor rechecked locally. The hashes above are the published identifiers. No formal verification of the cubic-surface argument is claimed.

## SHA-03

**The local coefficient comparison.** In degree one the homogeneous complex of continuous cochains with discrete coefficients $M=P(\bar k)$ gives ordinary continuous crossed homomorphisms modulo coboundaries. Explicitly, evaluate an equivariant cocycle $b$ at $(1,g)$ to obtain $z(g)$. The inverse sends $z$ to

$$
 b(g,h)=g z(g^{-1}h)=z(h)-z(g).
$$

The cocycle equation is $z(gh)=z(g)+g z(h)$ and a boundary has $z(g)=gQ-Q$. These formulas preserve continuity, commute with restriction and give both inverses by substitution. In the source, [the cycles and quotient are computed as ordinary subgroups and quotients](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaCohomology.lean#L68-L97), with [evaluation and the boundary criterion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaCohomology.lean#L108-L175) and [restriction along a chosen embedding](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaCohomology.lean#L185-L269).

There is a genuine convention to check. Choose $\bar k\hookrightarrow\overline{k_v}$. The challenge uses the identity on coefficients and restricts the group action. It tests for a coboundary with $Q\in P(\bar k)$. The usual local condition permits $Q\in P(\overline{k_v})$. The first implies the second immediately. For the application we need the reverse implication on global classes.

Here is a direct proof, also useful for [SHA-07](#sha-07). Represent a class by $z$. It factors through a finite Galois extension $L/k$ and has values in $P(L)$. Indeed the map to the discrete group has finite image by compactness, and a finite refinement by cosets of a common open normal subgroup makes it constant on those cosets. Enlarge L to contain the coordinates of the image. At a place $w\mid v$ picked by the embedding, let $D$ be the decomposition group and put $K=L^D\subset k_v$. Then $L\otimes_K k_v=L_w$ because the completion at w has degree $|D|=[L:K]$ over $k_v$. Here the completion of K is $k_v$ since it contains the dense subfield k.

A local coboundary witness is fixed by the absolute Galois group of $L_w$, so it belongs to $P(L_w)$. Consider over K the equations

$$
                   \sigma Q=Q+z(\sigma)\qquad(\sigma\in D)
$$

on the restriction of scalars of $P_L$ from L to K. They have a $k_v$-point. Their solution variety is smooth. Indeed after splitting the product over an algebraic closure, D permutes the $|D|$ factors regularly, so one coordinate determines all the others by translations. The crossed homomorphism identity makes all the equations consistent, and the resulting graph is isomorphic to P over the algebraic closure.

On an affine neighborhood defined over K of the chosen local point, select coordinate functions whose differentials form a basis there. The corresponding projection is étale after shrinking. All nearby parameters have local lifts. To see this in local equations $f(u,y)=0$, let $u$ be the parameters and let J be the invertible y-Jacobian at the given point. On a sufficiently small closed ball and for u sufficiently close to the given value, $y\mapsto y-J^{-1}f(u,y)$ contracts by a factor less than $1/2$. This follows by expanding the polynomial differences, whose linear error vanishes at the center. Choose u close enough that the center moves less than half the radius. Iteration in the complete local field then gives the lift. This works at both finite and infinite places. Choose a parameter in the dense field K. Its lifted point is algebraic over K, since the fibre of an étale map is zero dimensional. In the original coordinates this gives a witness in $P(L_w)$ algebraic over k, hence in the image of $P(\bar k)$. The equations and invariance under the absolute Galois group of $L_w$ give the required restricted coboundary. The argument also covers dimension zero.

Thus the challenge kernel and the usual all-place kernel agree. The source’s internal statement independently clarifies the convention. [`Theorem1_2` and localization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Statement/Finiteness.lean#L15-L35) use [the completed coefficient fields](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Statement/Restrict.lean#L86-L103). [`SAV.main`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Finiteness.lean#L33-L45) proves that statement and the [solution comparison](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean#L78-L117) injects the challenge group into this internal group. The reverse implication above is supplied mathematically, so the application needs only the externally compared root. Finiteness of the subgroup $X(P)$ follows from finiteness of the full kernel.

## SHA-04

**Editions and corrections.** The external verification applies to family 386 at the exact revision in [SHA-02](#sha-02). The accompanying preprint is OpenAI, *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields*, 19 December 2026 edition. Its Theorem 1.1, source label `thm:main`, gives the same all-place assertion. Compare [the original definition and theorem, lines 168–179](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L168-L179) with the [corrected edition at revision `0364b3e06d1c3b91010358658966a9ae79491f15`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L168-L179). The [25 December correction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/README.md#L11-L23) concerns a generator count in Proposition 18.3 on p. 479. It leaves the theorem unchanged. Geometric simplicity and a principal polarization occur in the [proof reduction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L313-L342).

The challenge, configuration, solution comparison, `Finiteness.lean` and `Statement/Finiteness.lean` have matching Git blob IDs at the two revisions. This comparison is limited to these files. The check of the dependency closure in [SHA-02](#sha-02) pertains to the earlier revision.

The reference in the working manuscript to OpenAI, [*The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*, 25 December 2026, Theorem 1.1, lines 155–158](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L155-L158), points back to this same finiteness assertion under the citation key `FullSha`. Neither the analytic formula nor verification of the later family 387 is required. The preprints identify the result and its history. The basis for using it here is the verified general Lean theorem.

## SHA-05

**Application to the final twists.** In `family-proof.md` §§10.1 and 11.4, apply [SHA-03](#sha-03) over the final number field $k=K(\mu_3)$ separately to $J(C)$, $B=\ker(\pi_*:J(Y)\to J(D))$ and $A=J(Y)/\pi^*J(D)$. Here $C,Y$ denote the final scalar twists. The ramified covering in §10.1 gives injectivity of $\pi^*$ and hence connectedness of B by duality. Thus B is an abelian variety, and $A=B^\vee$ by the Jacobian polarizations. Any intervening finite extension still gives a number field. No uniform annihilator over the family is needed.

The following check starts from (31), the local hypotheses on both marks, and the actual isogeny Selmer bounds (39). For an isogeny $u:P\to Q$ the cohomology sequence of its kernel, globally and locally, gives

$$
0\longrightarrow Q(k)/uP(k)\longrightarrow
\operatorname{Sel}_{u}(P/k)\longrightarrow
\ker(\operatorname{Sha}(P/k)\xrightarrow{u}\operatorname{Sha}(Q/k))\longrightarrow0.
$$

Indeed a lift of a globally $u$-killed class satisfies the local Kummer conditions precisely when that class is locally zero. Apply this to $\psi:B\to A$. Since $S_U=0$, the map $\psi:X(B)\to X(A)$ is injective.

**Duality and its qualifications.** Use J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), [I §6, p. 73](https://www.jmilne.org/math/Books/ADTnot.pdf#page=81), [Theorem I.6.13(a), p. 82](https://www.jmilne.org/math/Books/ADTnot.pdf#page=90) and [I.6.26(a), p. 92](https://www.jmilne.org/math/Books/ADTnot.pdf#page=100). Take all places and $m=3$, allowed in characteristic zero. Tate cohomology in degree one at infinity agrees with ordinary cohomology. Both kernels of the Cassels–Tate pairing on the dual pair are divisible subgroups, hence zero here by finiteness. It follows that the two finite groups have equal orders, so $\psi$ is bijective on them. The [author’s erratum on §6.12](https://www.jmilne.org/math/Books/add/ADT1986.pdf) distinguishes a local zero-cochain from an invariant zero-cocycle and corrects a missing term in a pairing formula. The second edition includes the term in footnote 16’s display. The application uses the duality theorem and the homogeneous-space definition, without requiring that local zero-cochain to be invariant.

For antisymmetry use Bjorn Poonen and Michael Stoll, [*The Cassels-Tate pairing on polarized abelian varieties*, Ann. of Math. **150** (1999), 1109–1149](https://annals.math.princeton.edu/1999/150-3/p10), [Corollary 6, p. 1121, journal-paginated text](https://arxiv.org/pdf/math/9911267v1#page=13), also checked in the [author’s copy, p. 11](https://math.mit.edu/~poonen/papers/sha.pdf#page=11). It applies to a Galois-invariant Néron–Severi class, including the restricted polarization $\psi$. The [author’s errata, p. 3](https://math.mit.edu/~poonen/papers/errata.pdf#page=3) correct a general description of maximal divisible subgroups. For finite groups both descriptions give zero.

Consequently $E(x,y)=\langle x,\psi y\rangle_{\rm CT}$ is perfect on $X(B)$ even though $\deg\psi$ can be divisible by three. Antisymmetry implies alternation because $2E(x,x)=0$ and the values have three-power order. Use the same construction with the principal polarization for $X(J(C))$. On both groups the involution $c$ and deck rotation $\rho$ preserve E. Indeed in the [homogeneous-space definition, §3.1](https://math.mit.edu/~poonen/papers/sha.pdf#page=6) transport by an isomorphism pulls back the dual argument by its dual map, and the polarizations are preserved. Transport by c also permutes local invariants without changing their sum, since the curves and polarizations descend to K. Thus $\lambda=\rho-\rho^{-1}$ is skew-adjoint, and $c\lambda c=-\lambda$.

On each of these two groups put $D=c\lambda$. Then $D^\dagger=D$, $D^2=3$, and $|\ker D|\le3$. The bound follows for C from $S_C$ and for B from $\lambda_B=\varphi\psi$, bijectivity of $\psi$ on the three-primary groups and the $S_T$ bound for $\varphi:A\to B$. On a finite three-primary group D is nilpotent. Its cokernel has size $|\ker D|$, so the group is generated under D by a single lift x of a generator of the cokernel, by repeated substitution. But $E(D^i x,D^j x)=E(x,D^{i+j}x)$ is symmetric in $i,j$. Antisymmetry and odd order force it to vanish. Perfection gives the zero group. This confirms §11.4 without assuming that a first isogeny kernel itself carries a perfect restriction of E.

The Picard torsor of C is locally trivial and killed by $\lambda$, by the mark description. The norm-p torsor of Y is locally trivial and killed by three, using $\pi^*p$ of norm $3p$. Thus the two degree-one classes are rational. The separate local-points argument in §11.4 removes their Brauer obstructions. This check does not establish the earlier construction of the twists, their local points, or (39).

## SHA-06

**Application to a smooth plane cubic.** In `decision.tex`, hypothesis (E) and the subsection *Plane cubics and a finite excluded set*, take $P=E/\mathbf Q$ the Jacobian of the given plane cubic C. Elliptic curves satisfy [SHA-01](#sha-01). This is a specialization of the same checked theorem. Let $K_3$ be the Kummer subgroup of $H^1(\mathbf Q,E[3])$ and put

$$
I_r=\operatorname{im}\left(\operatorname{Sel}_{3^r}(E/\mathbf Q)
   \xrightarrow{[3^{r-1}]}\operatorname{Sel}_{3}(E/\mathbf Q)\right),
\qquad r\ge1 .
$$

The finite-level Kummer sequences in [SHA-05](#sha-05) commute with this map. Indeed multiplying a division point by $3^{r-1}$ gives a third division of the same rational point. The left vertical map is reduction from the quotient by $3^r$ to the quotient by three, so it is surjective. The right vertical map is multiplication by $3^{r-1}$ on Tate–Shafarevich classes. This proves

$$
K_3\subset I_r,\qquad
I_r/K_3=3^{r-1}\operatorname{Sha}(E/\mathbf Q)[3^r]\subset \operatorname{Sha}(E/\mathbf Q)[3].
$$

If $3^a$ kills $X(E)$, then $I_r=K_3$ for all $r>a$. Such an a exists by [SHA-03](#sha-03). The search does not have to determine it. By [SHA-07](#sha-07) each $I_r$ can be computed, including its embedding in cohomology.

The flex class maps to the class of C up to sign, since the flexes form a translate of $E[3]$ in the E-torsor C. Thus it belongs to $K_3$ precisely when C has a rational point. Searching simultaneously for a rational point and a failed membership test in $I_r$ decides this question. Once an origin is known, the affine question only excludes a finite set. If no torsion point is admissible, equality of $I_r$ with the Kummer image of rational torsion forces rank zero. Indeed $K_3$ lies between those two subgroups and Mordell–Weil identifies $K_3$ modulo the torsion image with an $\mathbf F_3$-space of dimension $\operatorname{rank} E(\mathbf Q)$. In rank zero the equality eventually occurs. In positive rank the search for an admissible point succeeds by infinitude. This uses no effective bound on the exponent of $X(E)$.

## SHA-07

**Computing the Selmer subgroup at a fixed level.** The reference in `decision.tex` is Bjorn Poonen, [*The Selmer group, the Shafarevich-Tate group, and the weak Mordell-Weil theorem*, course notes, §§8–9, (3) and Theorem 2](https://math.mit.edu/~poonen/f01/weakmw.pdf#page=7). The notes sketch computability. The following proof supplies the required case directly. It uses the exact arithmetic and elimination operations of [AF-01](affine.md#af-01).

Let $n=3^r$, $M=E[n]$ with $|M|=n^2$. Fix an integral Weierstrass equation of nonzero discriminant and let S consist of infinity, three and all primes dividing this discriminant. The equations for multiplication compute M, its splitting field and the action on its points.

**Good primes outside S.** For $p\notin S$, multiplication by n on the smooth proper elliptic model is finite étale. Equivalently one can reduce points and lift a division point over a finite residue extension by the invertible differential n. Thus M and local Kummer classes are unramified. Conversely the unramified cohomology group is $M/(F-1)M$, with F arithmetic Frobenius. A cocycle on the procyclic quotient is determined by its Frobenius value, and any value works by taking a multiple of the action order times n as the finite period. This quotient has size $|M^F|$. The kernel of reduction on $E(\mathbf Q_p)$ is uniquely n-divisible by the same invertible differential, and reduction onto the smooth special fibre points is surjective by Hensel lifting. Hence the local Kummer subgroup has size $|E(\mathbf F_p)[n]|=|M^F|$. The two groups agree.

**Finite global list.** For a Selmer cocycle z, the map $g\mapsto(z(g),g|_M)$ is a homomorphism into $M\rtimes\operatorname{Aut}(M)$, of order at most $b=n^6$. At the good primes just considered, inertia acts trivially on M and every coboundary vanishes on inertia. Thus the fixed field L of the kernel is Galois of degree at most b, contains the torsion field and is unramified outside S.

Here are explicit finite bounds for listing all such L. Their absolute discriminants are at most

$$
          D_0=\prod_{p\in S,\ p<\infty}p^{b(1+\lfloor\log_p b\rfloor)} .
$$

Indeed in a completion first pass to the unramified field of residue degree f, obtained by Hensel lifting a generator of the residue extension. If the ramification index is e, a uniformizer $\pi$ generates the remaining extension, of degree e, with Eisenstein polynomial g. The powers up to degree $e-1$ are an integral basis there, since their valuations are distinct modulo e. The derivative terms of $g'(\pi)$ also have pairwise distinct valuations modulo e among nonzero terms, so the valuation is at most that of the leading term, $e-1+e\,v_p(e)$. The power-basis discriminant is the signed norm of this derivative by the Vandermonde identity. The unramified discriminant is a unit by separability of the residue generator. Taking norms to $\mathbf Q_p$ and summing over the completions gives the stated bound, since $\sum ef=[L:\mathbf Q]$.

For each possible degree m choose a positive integer R so large that

$$
       R^m/\sqrt{D_0}>(1+2\sqrt m\, R)^{m-1}.
$$

In the real embedding coordinates with real and imaginary parts for each complex pair, the lattice of integers has covolume $2^{-r_2}\sqrt{|\operatorname{disc} L|}\le\sqrt{D_0}$ by the determinant formula, where $r_2$ counts complex pairs. A translate of a cube of side R contains at least $R^m/\sqrt{D_0}$ lattice points by averaging over a fundamental domain. Distinct lattice points have Euclidean distance at least one by the integral norm. If all these points were in a proper affine subspace, disjoint open balls of radius $1/2$ in that subspace around them would fit inside a ball of radius $\sqrt m\,R+1/2$, contradicting the choice of R. Thus m independent differences give an integral rational basis with all conjugates bounded by $\sqrt m\,R$. Some combination with coefficients in $\{0,\ldots,m^2\}$ separates the m embeddings. Each pairwise equality excludes at most a fraction $1/(m^2+1)$ of the grid, by solving in one coordinate. The resulting primitive integral element has all conjugates bounded by $m^4R$. Enumerating monic polynomials of degree m with integer coefficients bounded in absolute value by $(1+m^4R)^m$ includes its minimal polynomial.

Keep the Galois fields meeting the conditions above. Compute crossed homomorphisms on each finite Galois group and divide by coboundaries. Duplicates and membership can be tested on the common finite compositum by inflation, since a coboundary is determined by one element of M.

**The remaining local tests.** At infinity there is no obstruction for the odd-order module M, by averaging over a group of order two. For $p\in S$ finite choose a prime w over p. The image of the cocycle in $H^1(\mathbf Q_p,E)$ vanishes precisely when the following finite system has a solution in $E(L_w)$.

$$
               \sigma Q=Q+z(\sigma)
                   \qquad(\sigma\in D_w).
$$

Run two searches in parallel.

1. Enumerate finite Galois extensions of $\mathbf Q$ containing L, places over w and algebraic points Q over the extension. Test the displayed equations on the larger decomposition group with z inflated. This is literal finite arithmetic. A solution gives a local witness since the chosen decomposition group acts as the local group on these algebraic points. Conversely [SHA-03](#sha-03) supplies an algebraic witness whenever there is a local one. Its normal closure occurs in the search.
2. Express each equation by the graph of translation by the known torsion point. This is a closed graph on the projective curve, computable by taking the closure of the graph on an open where the addition formulas apply, using elimination. Clear denominators. Test the cubic and all graph equations on integral coordinate triples with at least one unit modulo $\mathfrak p_w^j$, successively for $j\ge1$. The decomposition group acts on each finite quotient. A missing solution rules out a local point. Conversely, if all tests have solutions, the corresponding nested nonempty closed sets of normalized triples in the compact local ring have nonempty intersection. A triple there gives an exact solution. The graph equations need to describe the characteristic-zero graph only, so extra components after reduction at a bad prime cause no error.

These searches decide each local condition. Keeping the classes passing all tests computes the Selmer subgroup with representatives. Applying $[3^{r-1}]$ to their values and comparing modulo coboundaries in a common finite field of definition computes the specific $I_r$ required in [SHA-06](#sha-06). No global rational point or generators of $E(\mathbf Q)$ have been assumed.

The bounds above serve only to prove termination.

## SHA-08

**Reviewed versions.** The following byte hashes identify the two source arguments used for this application check. Section names and equation numbers refer to these versions.

| Source | Locations | SHA-256 |
| --- | --- | --- |
| `family-proof.md` | §10.1, (31), §11.3 (39), §11.4, lines 629–656 and 775–793 | `5672e13c59fd780bc06238e4318f7569722b5dd6b033812744301e53720dfa54` |
| `decision.tex` | (E), lines 9–10, and *Plane cubics and a finite excluded set*, lines 81–125 | `c80f60dc34c5e4b9433e5167ad125dc0edcbf45edc8be301265c80768ddc3a1d` |

The conclusion of this check is that the verified theorem supplies the finiteness required in both places. It adds no extra mathematical postulate beyond the stated Lean foundations. The arguments identifying the conventional groups and applying the theorem are recorded above at the relevant steps.
