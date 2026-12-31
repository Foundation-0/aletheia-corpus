# Batch 2 · Arithmetic lifting and finite obstructions

The main result is a **nonzero Witt carry class for every prime**. A single binary example also refutes the converse asserted in v34. At the very same length and shape the two global loci are both the entire space. In the opposite direction I prove collapse for every three-tensor with one mode of size at most two, at any budget, and for all three-tensors through budget seven.

Independent results include a pencil criterion and ternary count, a five-block distance certificate, and exclusion of **all** group-developed bordered cores at orders 15 and 17. For CLOUD17, the alleged gap is a mistaken objection. Section 6 gives the lower-bound argument with the bookkeeping explicit.

## 1. Verdicts and evidence

These are comparisons to the specified runs, without a publication-priority claim. The labels concern the strongest material finding in each run. A later run that already closed an earlier question is credited separately.

| Run | Verdict | Decisive finding |
|---|---|---|
| v23 | ERROR_FOUND | The same involution pairs the middle self-product. The noncommutative objection fails. The spanning line-all-even bound follows below. |
| v24 | SHARPENABLE | Even extras cost exactly minimum CP rank in the defect coset. Replace separate flattening tests by one simultaneous support and core criterion. The 15 square cells were subsequently resolved by v26/28. |
| v25 | SHARPENABLE | Proved five-block minima 24 at 61 and at least 25 at 127 in both sectors. The original ISD iterations only supplied upper bounds. |
| v26 | SHARPENABLE | The two-extra criterion extends to equality with degree-one reachability through seven extras and at all lengths for pencils. |
| v28 | ERROR_FOUND | Rank-one dual spectrum does not decide coordinate weight. None of the three c3 mode-1 planes even contains a weight-two vector. The rank-two certificates survive. |
| v29 | SHARPENABLE | Closed count of irreducible-pencil exclusions for every prime and all ambient shapes inside the flattening bound. |
| v31 | MISSED_LEAP | Complete two-by-three-by-three pencil criterion, including singular pencils and a triple-root exception. Ternary reachable count 225,949,257. |
| v32 | MISSED_LEAP | Fiberwise separation for every prime. Binary length 28, shape 3 by 7 by 7, tangent codimension one. |
| v34 | ERROR_FOUND | The opening equivalence in FINDINGS is false. A nonzero class is necessary for different unions but insufficient. The dual sieve itself works. |
| Strike 01 | SOLID_NO_UPGRADE | All 35 mixed-covering certificates replay. The 19 strict comparisons are relative to the recorded baseline. |
| Strike 04 | MISSED_LEAP | No bordered BH(15,12) or BH(17,12) core developed over any group, including nonabelian groups. |
| Strike 05 | SHARPENABLE | For the eight K10 pairing hypotheses the nine-line envelope certifies 34.488122110440701212 and fails at the next last-place unit. |
| Strike 06 | SHARPENABLE | Exact Hermitian rank split gives sharp odd fraction at most 9/16 for rank at least two, improving 5/8. No new code-distance record claimed. |

I used the nine local OPUS reports or FINDINGS, READMEs, audit and shipping receipts, the exact witnesses and the mathematical source files. All nine local SHA256SUMS checks passed. The four strike receipts, the earlier Strike 05 status, the scripts behind the certificates and the relevant Lean statements were compared with the local packages. Paths below are relative to the sprint root, using the unique v-number prefixes and the strike numbers under codex_ultra_blitz_dec29. The new verifier reads data locally from v25/26/28 and the staged Strike 05 Lean literals. It imports no prior solver. General arguments below are mathematical proofs, with finite certificates and cross-checks in Python. I did not rebuild the Lean libraries, check remote PR state or re-establish priority against external literature.

## 2. One exact lifting criterion

Use finite-dimensional spaces over F_p. A pure term can be zero. Write J for the linear map obtained by varying one factor at a time and summing. The fiber is over the **factor tuple**, including the choices of factors of a zero term. Let D agree with the integer target T modulo p and put b=(D−T)/p mod p. For a cancelling extra tuple U of length Δ define κ by summing arbitrary integer lifts and dividing by p. Write J_U also for its image when adding subspaces.

Expansion gives the following equivalences.

* With an even-factor restriction at p=2, or a p-divisible factor in each extra term generally, the exact cost is min rank_CP(E) over E in −b + im J_D. Each term contributes a pure residue, and conversely multiplying one factor of any pure decomposition by p realizes it.
* With unrestricted extras the criterion is **−b−κ(U) ∈ im J_D + im J_U for some cancelling U**. Equivalently every functional killing both images must kill b+κ(U) for the chosen U. Changing lifts adds an element of im J_U. Degree-one dual-number corrections omit κ.
* For any flattening of the extras the integer sum is pN. Every minor of size Δ+1 of N vanishes over Q, hence mod p. The same conclusion for the degree-one locus follows by taking the coefficient of degree Δ+1 in the corresponding minor of a polynomial sum of Δ pure products with zero constant sum. Thus all flattenings of one common E have rank at most Δ. The v28 cover for a single mode has an elementary converse. If the affine space misses P tensor the remaining modes, separate −b from the sum of that space and im J_D by extending a basis. Doing this for each P gives a cover.
* The simultaneous test is exact if one also checks the core. Choose spaces P_i of dimension at most Δ, and require **the same** E in the defect coset and their tensor product. Apply left inverses of the inclusions to get a core. Test that core by the cancelling-tuple criterion, with no original scheme perturbations in the core test. Projection and inclusion lift to integer matrices, and both preserve pure products and the congruence pE mod p². These two directions prove the criterion. At Δ=2 use v29, at Δ=3 use v31 or Section 4. This gives no automatic exclusion from separate, incompatible witnesses.

### FMM audit

I checked v24 trackB/verify_mu.py, v26 src/verify_witness.py and small_cases.py, v28 grcover.cpp (especially spectrum1 and pairscan), the Grassmann theorem and verify_witnesses.py, and v29's independent reduction. Rebuilding the binary products, bitwise carries, target, Jacobians and witness fibers from scratch gives 19 valid representatives in 16 cells. These include all 15 square cells plus optf445 mode 1. The square Jacobians have rank 2117 and optf445 has rank 3158. The rank-one exclusions used for the exact μ values come from the earlier exhaustive tests. I did not regenerate every lower-bound stream. In particular the rectangular table is not closed. The v24 Ramsey track is independent of the lift argument.

In v28 the dual spectrum test asks for λ=u⊗Q killing J and detecting b. For fixed u this is equivalent to the contracted b lying **outside** the contracted image. Absence means every such single contraction can be killed separately. A coordinate-containing primal two-plane asks for a different simultaneous restriction. For example v26 f444 mode 1 has the plane containing mask 16 despite v28's zero spectrum for that same cell. In v28 c3 mode 1 the actual nonzero fiber-span weights are (5,5,10), (6,6,10), (6,6,10). These can also be read by taking popcounts of each listed pair and its XOR. Thus the claimed weight-two witnesses in those files are misdescribed. This leaves CP lift budget R+2 open. The canonical representative rejected in v29 cannot decide an entire coset.

## 3. Witt carry

### 3.1 A construction using incidences

Take normals ℓ_j in F_p³ indexed by j=1,…,m. Use the dual trilinear form

    Λ(x,y,z) = Σ_j (ℓ_j · x) y_j z_j.

Take rows (x,a) with a supported on incident normals (ℓ_j · x=0), with Σ_j a_j ℓ_j=0 in each row and Σ_rows a_j x=0 in each column. Let y indicate supp(a). For each row use the terms

    (x,y,a),   (x,e_j, −a + a_j e_j)  for each j in supp(a).

The off-diagonal contributions cancel. The remaining diagonal cancels by the column condition. Every term is singular for Λ. For the first term the x-contraction is the row dependence. For the others the last two supports are disjoint. The other contractions vanish by incidence. Thus Λ kills the full tangent image. With consistent integer representatives the carry pairing is

    Σ_rows Σ_j a_j (ℓ_j · x) / p   mod p,

where each incident dot product is computed before reduction. The filler terms contribute zero. Changing representatives cannot change the pairing.

**Binary.** Points and normals both range over the seven nonzero binary triples. Put a_j=1 on incidences. Each incident triple sums to zero in either direction. There are 7·4=28 terms. Among the incident dot products, six equal two for normals of weight two, and three equal two for the weight-three normal. All others vanish. Pairing 9 is odd. With binary lifts the carry has weight 90. Elimination on every elementary tangent variation gives rank 146 of 147. Thus the two fibers are precisely the two complementary hyperplanes distinguished by Λ. In particular the v34 quadratic functional is nonzero on the relation space for this Λ. The smaller sampled shapes do not rule it out.

**Odd p.** Use integer indices 0 through p−1, with subscripts taken cyclically. The 2p+2 normals are

    v_i=(1,0,−i),   d_i=(1,−1,−i),   h_t=(0,1,−t) for t=0,1.

The table gives a as a signed list of normals.

| x | row |
|---|---|
| (i,0,1) | v_i − d_i − h_0 |
| (i,1,1) | −v_i + d_(i−1) + h_1 |
| (0,1,0) | Σ_i v_i |
| (1,1,0) | −Σ_i d_i |

Row sums and column sums vanish modulo p by Σi=0 mod p and cyclic indexing. For instance the d_i column gives −(i,0,1)+(i+1,1,1)−(1,1,0)=0 modulo p. Every incident integer dot product is zero except d_(p−1) at (0,1,1), where it is −p. Hence the pairing is −1 modulo p. Length is 8p+2(p+1)=10p+2. The verifier expands all products and contractions at p=2,3,5,7. The displayed calculation proves the family for arbitrary primes.

**The quantifier error.** In both constructions Δ≥3m. Every 3 by m by m tensor is a sum of at most 3m pure terms by expanding in the first two coordinate bases. Put a zero in one factor and realize each term in the first derivative, or multiply that factor by p. Pad with zeros. Consequently both global loci are full despite the nonzero class. This disproves the reverse implication in v34 FINDINGS, not any of the one-way v32 Lean implications. A genuine global separation for a different budget remains open. Appending fixed nonzero factors and extending Λ by dual covectors taking value one also yields nonzero classes at every higher order. New factor variations pair to zero since each old term pairs to zero.

### 3.2 A sharp mode threshold for three factors

**Theorem.** If one factor span has dimension at most two then every cancelling tuple has trivial carry, at every length and prime. In particular three is the smallest possible minimum mode dimension of a separating three-factor example.

It suffices to work inside the spans using lifted inclusions. Drop zero terms using zero lifts. To test any Λ perpendicular to the tangent space, view Λ as a matrix pencil M(x) on the first factor. At each term (x,y,z), y and z lie in its left and right kernels. We will lift the pencil so every such right kernel vector lifts at the corresponding lifted parameter. This kills the carry pairing with Λ. Indeed changes of the term lifts pair to zero by singularity, and changes of Λ contribute zero by cancellation. Duality finishes the proof.

Here are details of the simultaneous lifting step, including singular rectangular pencils. Extend the residue field to F_p(t), using the ring of polynomials over Z/p² localized at polynomials nonzero modulo p. Its residue field is F_p(t), and multiplication by p identifies that field with the ideal (p). Nonzero scalar obstructions from F_p stay nonzero there. Choose A=M(1,t) and B=M(0,1). The generic rank r is attained at A, and every original nonzero parameter gives a unit multiple of B−λA for a finite λ. Use the same change in the lifted ring, with any chosen lifts of the original parameters, so the lifted λ's are prescribed.

By constant row and column operations write A with identity r-block and zeros elsewhere. Write B in blocks C,D,E,F. Over the residue field the Schur complement of the top block of A+sB is identically zero since rank cannot exceed r. Expansion at s=0 gives F=0 and EC^jD=0 for all j≥0. In the r-space put

    W = Σ_{j≥0} im C^j D,      H = ⋂_{j≥0} ker E C^j.

These are invariant and W⊂H. A kernel vector (v,w) at λ satisfies Ev=0 and (C−λ)v=−Dw, so v belongs to H and its class in H/W is a λ-eigenvector or zero. Lift a basis adapted to W⊂H, preserving the block zeros of C, im D⊂W and E|H=0. On H/W take bases of the eigenspaces for the distinct relevant λ's together, extend to a basis and lift those eigenvector columns with the prescribed eigenvalues. Equal projective parameters are lifted proportionally. This is possible because eigenspaces for distinct eigenvalues are independent.

Lift (v,w) accordingly. Its residual first equation lies in pW and the second is zero. On W the map [C−λ,D] onto W is surjective modulo p. A left annihilator would be a left eigenvector vanishing on D and hence on all C^jD. Correct (v,w) by p times a preimage with first part in W. Undo all basis changes using lifted invertible matrices. This proves simultaneous lifting, including r=0 and zero-dimensional blocks. For dimension one pad a zero second slice. The verifier independently solves the simultaneous first-order equations for the 2,048 binary 3 by 3 pencils left after normalizing the first matrix to one of four ranks.

### 3.3 Uniform length bound

**Corollary.** For three factors, every carry class vanishes through length seven, independently of dimensions and p. The two unions therefore agree for all those budgets.

Otherwise choose a shortest counterexample, deleting zero terms. Write the terms as x_i⊗M_i with M_i=y_i z_iᵀ. Each factor span has dimension at least three. The rows of the x-matrix are independent relations up to its rank, so r=dim span(M_i)≤7−3=4. Pick r basis matrices among them. Their left and right factors already span all respective factors, so r≥3. If the basis indices split into nonempty parts such that every M_i uses only one part, the original cancellation splits into shorter cancellations by projection. Their tangent corrections add, impossible.

For a pure M_i involving s≥2 basis matrices with all s coefficients nonzero, the rank of the product Y_S diag(c) Z_Sᵀ is at least rank Y_S + rank Z_S − s, by restricting Y_S diag(c) to the image of Z_Sᵀ. Each side has at most one dependence among all r vectors. Thus s≤3. For s=3 both unique dependences are supported within that triple. Any other triple would have to contain their union, of size at least three (otherwise two basis matrices would be proportional). Every possible pair also lies inside that triple since it requires a proportional pair on one side. The fourth basis index is isolated. For s=2 alone there are at most two possible pairs in total, insufficient to connect four indices. When r=3 both sides are independent and no such support occurs at all. This proves the corollary. In particular the binary minimum separating length lies in [8,28]. No claim of exact minimality is needed.

## 4. Exact pencil criteria

Throughout this section q=p. Use the formal homogeneous determinant, including the point at infinity. Evaluating only at field points can miss a nonzero cubic over F₂. Write G_n=∏_{j=0}^{n−1}(qⁿ−qʲ).

### Two extras

In the v29 criterion the rank-two secant means a sum over the ground field, with the tangent included separately. In a 2 by 2 by 2 core the only exclusions are pencils with irreducible binary quadratic determinant. The first slice must then be invertible. Normalize it to I and consider the second matrix. There are (q²−q)/2 irreducible monic quadratics by pairing conjugate roots. A matrix with one such characteristic polynomial is cyclic, hence has one similarity class and centralizer of size q²−1 in GL₂, the units of its quadratic field. This gives

    N₂ = G₂² (q²−q) / [2(q²−1)].

All these cores have full multilinear rank. Any smaller mode inside the flattening bound reduces to a matrix of rank at most two. Thus for arbitrary ambient dimensions n_i the number excluded **inside** the multilinear-rank bound is N₂ times the product over i of

    (q^n_i−1)(q^n_i−q) / [(q²−1)(q²−q)].

Indeed the three minimal supporting planes are the three flattening images and are unique. Counting ordered bases gives the displayed factors. This explains the v29 counts 12 and 864 and gives 84 exclusions inside the bound in binary shape 2 by 2 by 3. For that shape the remaining 2,520 exclusions are already outside the bound, in agreement with the 2,604 total. Characteristic two needs no discriminant convention here.

### Three extras, 2 by 3 by 3

**Theorem.** Put f=det(XA+YB). The pencil is reachable iff either f is identically zero, or f splits into linear forms and at a triple root the evaluated matrix has rank at most one. This applies equally to the two lifting models.

**Necessity.** Apply the v31 branch theorem, in Families.lean and Classification.lean. Three pure terms give constant left and right matrices around a diagonal of three linear forms. A tangent plus a pure term factors, up to constant left and right matrices, through a two-by-two block with entries [a,b] and [b,0] in its two rows, and a scalar block c. Its determinant is −b²c. At a triple root both b and c vanish. In the C family with the pencil mode free the slices are supported on one row and one column, hence singular. In either other C family one nonzero pencil parameter annihilates the shared two-vector, leaving a slice of rank at most one. This forces a double factor by determinant expansion, leaving a linear factor. If all three roots coincide, that parameter is the triple root. Degenerate factors only give the singular or lower-rank cases.

**Sufficiency, singular case.** A common right or left kernel reduces to shape 2 by 2 by 3 or smaller. Every such tensor has rank at most three. Its three two-by-two slices lie in a hyperplane. Up to basis changes a hyperplane is a missing-entry space or the trace-zero space. The latter is spanned by E₁₂, E₂₁ and the rank-one matrix (1,1)ᵀ(1,−1), including in characteristic two. In the absence of common kernels, some slice has rank two, since otherwise the two original rank-at-most-one slices already have common kernels. Set it to diag(1,1,0) and write the other slice in blocks [C,u] and [vᵀ,b]. Coefficient comparison gives b=0, vᵀu=0, vᵀCu=0. Both u and v are nonzero, since otherwise there is a common kernel on one side. In a basis with first vector u, the row vᵀ is proportional to (0,1) and C₂₁=0. Both slices are supported in row one and column two. This is precisely allowed by C with the two-dimensional mode free, using its two basis vectors for the off-corner terms.

**Sufficiency, regular case.** If some rational slice is invertible, normalize the pencil to (I,M). Splitting gives a rational Jordan basis. The rank condition excludes exactly a size-three block. A diagonal pencil has three pure terms. A two-block has form [b,a] and [0,b], which after column interchange is the tangent block above. The remaining one-block supplies the pure term. If no rational slice is invertible, a nonzero split cubic has to vanish on all q+1 directions. The only possibility is q=2 with three distinct roots. For each root choose a right kernel vector. Their images under the two matrices are multiples of a common vector per root. Those three image directions and the three input vectors respectively form bases. To see this, pass temporarily to a field with a nonroot slice, normalize by that slice, and use the distinct eigenvalues. Independence descends. This gives a diagonal pencil over the original field.

**Counting.** Exclusions are of three types. All have invertible slices. Count first with the first slice invertible, giving G₃ choices and a normalized matrix. The three types are cyclic. In a cyclic basis a commuting matrix is determined by the image of the cyclic vector, so its invertible centralizer consists of the units of the polynomial quotient. For the irreducible cubic, irreducible quadratic times linear, and linear cubed with one Jordan block, these sizes are q³−1, (q²−1)(q−1), and q²(q−1). The polynomial counts are (q³−q)/3, q(q²−q)/2 and q respectively. The last two types have one singular direction. Counting marked invertible directions multiplies those first-slice counts by (q+1)/q. The resulting three numbers are

    G₃² (q³−q) / [3(q³−1)]
    G₃² (q+1)(q²−q) / [2(q−1)(q²−1)]
    G₃² (q+1) / [q²(q−1)].

| q | irreducible cubic | quadratic + linear | length-three chain | excluded | reachable |
|---|---:|---:|---:|---:|---:|
| 2 | 8,064 | 28,224 | 21,168 | 57,456 | 204,688 |
| 3 | 38,817,792 | 94,618,368 | 28,035,072 | 161,471,232 | 225,949,257 |

The verifier independently enumerates the normalized matrices at both primes. At two it additionally builds the three v31 families by spanning pure spaces, compares every tensor with the polynomial test, and confirms the 7,056 extra C-only elements. This explains why testing just split determinants would still fail.

## 5. The five-block distance audit

The data are the literal A,h matrices in v25 deliverable/results/witness_codes.json, with the orientation checked against build_codes.py, certify.py and the v23 qc_core.py convention. Independently expanding all rows verifies CSS orthogonality and both ranks 4P. The coordinate involution (j,t) ↦ (j XOR 1,h_j−t mod P) exchanges the sectors and preserves block counts. Thus d_X=d_Z, also when minimizing over all supports of at most a given number of blocks. The three Z witnesses from the full P=61 and the two s5 files have zero syndrome and lie outside the respective Z row spaces, by elimination. They give weights 19,24,36 respectively. No inference of exhaustive coverage is drawn from the iteration counts.

**Theorem for these instances.** In either sector the minimum nonzero weight on at most five blocks at P=61 is 24, attained by a logical. At P=127 the corresponding logical minimum is in [25,36]. This is a lower bound on an entire shortening family. Words using six or more blocks remain possible, as the weight-19 example illustrates.

**Certificate.** Work with binary polynomials modulo t^P+1. The syndrome matrix has entries t^(−s) for an exponent s in A. Reduce further modulo Φ=1+…+t^(P−1). Each residue corresponds to complementary P-bit blocks. For thresholds B=23 or 24 respectively, 2B<P, so only the lighter representative can occur.

1. Compute every four-column determinant m, using the 24 permutations in characteristic two. If d=gcd(m,Φ) and q=Φ/d, the kernel of multiplication by m modulo Φ consists of q times polynomials of degree below deg d. For P=61 all 210 gcds are 1. For P=127 there are 179 units and 31 degree-seven gcds. The shorter representative of every nonzero kernel entry exceeds B, checked by listing at most 127 nonzero elements per minor. The adjugate identity excludes every word on at most four blocks through B, since zero modulo Φ would also require a zero block in this weight range.
2. For each five-subset and each lightest block x of weight w, 1≤w≤4. Its complement minor is m. For each other block y the bordered determinant identity gives m y = a x mod Φ, where a deletes y. Some such a is coprime to d in every tested case, so d divides x. Enumerate all x by cyclic gaps, keeping the lexicographically first rotation. Since P is prime each orbit has length P. The script checks the counts against binomial(P,w)/P.
3. Modulo q, m is a unit (also checked). Compute R=a/m modulo q, form y₀=Rx by cyclic shifts and consider every y₀+qk modulo Φ, taking the lighter complement. Keep the minimum weight at least w for each y. Even ignoring compatibility across the four completions, the sum of these minima and w must be at most B. Prune using w for unprocessed blocks. Every pivot fails this necessary test. There are 11,561,760 and 90,409,728 pivot-orbit tests respectively after the divisibility filter.

The v23 ceiling is a different quantity. For example, the recursion for two missing labels per row permits either (0,2) or (0,3) after the first row (0,1). These prefixes differ only by a permutation of unused labels, and repeating the second row twice gives equivalent complete supports. Its support script generates redundant labelled patterns by allowing unused labels below the largest seen label. Its histogram is over generated patterns, not a count of inequivalent supports. The upper extremum does not require uniqueness of representatives. A permanent sum gives a distance bound only when the resulting word is logical.

## 6. CLOUD17 revisited

The source is astra_blitz2_dec27/CLOUD17_OPEN_ERDOS_OUT.md §§2.1–2.6, compared with v23's a1_ramsey_probe.py and Cloud17Seed.lean. I obtain **8d−O(d^(4/5)) ≤ m_d ≤ 8d+14** for spanning line-all-even sets. Here every direction must have evenly many occupied parallel lines. This is separate from the stronger all-even condition in Theorem B. The proof below spells out the disputed transport and the order of subspace choices.

**The disputed step.** For each ordered good edge choose an involution of [m]² pairing equal cross ratios. Use edges in increasing vertex order. In a monochromatic triangle i<j<k one matched pair (s,t) ↔ (s′,t′) gives, writing D_a(u,u′)=g_{a,u′}g_{a,u}^{−1},

    D_i(s,s′) = D_j(t,t′) = D_k(t,t′) = D_j(s,s′).

The ij, ik and jk equations give exactly these identifications. The common multiplier carries both g_{j,s} and g_{j,t} to their primed partners by left multiplication. Cancelling it gives g_{j,s}^{−1}g_{j,t}=g_{j,s′}^{−1}g_{j,t′}. The original matching on (s,t) is already fixed-point-free. There is no need for an involution on (t,t′). This works in every group. The verifier checks the free reduction and all common-multiplier instances on S₃.

**Quotient and budget.** Assume n≤9d and let T=ceil(d^(1/5)), D=d^(4/5). Minimize the number of nonzero projective directions of the image of S plus T dim K over quotients by K. Then dim K≤n/T and further quotient by one direction loses at most T projective classes. Choose any represented basis in V=R^d/K. A column consists of original points projecting to nonzero multiples of its basis vector. An exceptional pair is a two-coordinate difference support witnessed other than across those columns.

There are O(D²) exceptional pairs uniformly over such bases. A witness involving zero or an axial point and an exterior point gives at most three labels per exterior point by inspecting its support. Retain one edge per remaining label on exterior points. For common neighbors of p,q the two distinct labels have symmetric difference contained in supp(p−q), itself contained in their union. For support three or four this leaves boundedly many choices. Support below two is impossible. For support two, say i,j, labels must be {i,k},{j,k}. For each orientation the neighbor has the form c+λ_k e_k with c fixed by p,q, and λ_k nonzero. Here c≠0 since neighbors are exterior. The k's are distinct. Outside supp(c) these directions are distinct and nonaxial. Inside supp(c) there are at most two exceptions if c has support at most two, and for larger support proportionality for two different k is impossible by a third coordinate. Quotient by c merges each with its existing axial class, forcing O(T+1) neighbors. Double counting length-two paths and applying Cauchy gives O(n^(3/2)√T+n)=O(D²) edges.

**Symmetry and classification.** Generic directions show n even. For any center the unpaired points relative to it span after subtraction of the center. Otherwise translate to center zero and put them in a hyperplane H. Off H the points are opposite pairs. If B=S∩H is symmetric, a direction through a nonzero point gives one fixed occupied line and the rest in pairs. Otherwise choose a generic functional ℓ on H maximized uniquely at e on B△(−B), with ℓ(e)>0. In coordinates (p,z), choose an upper point minimizing (ℓ(p)−ℓ(e))/z and put w=(p−e)/z. Projection along (w,1) gives upper images with ℓ≥ℓ(e), containing e. Together with their negatives they form an even set meeting the symmetric difference only at ±e. Its overlap with B has odd size, contradicting parity since B is even.

Identify ae_i+b with the scalar affine map (a,b) on K, retaining the formal slope even when K=0. For good pairs equal directions are equal inverse products and there are no third points on these secants. Even loss of occupied lines thus gives A⁎B=0 in the binary group algebra, star meaning inversion. If A is left-reflection invariant, factor A=(1+s)C with C of positive slopes. Left multiplication by C⁎ is injective on finite sums by the unique extreme term in the bi-ordered positive-slope group (scale then lexicographic translation), separately on the two sign cosets. Thus sB=B. Good symmetric columns have the same center. If there are many symmetric columns, all but O(D) share one center by counting cross-center bad pairs. Retain up to half the basis from that class and complete it using unpaired points, possible by the spanning fact. Every new column is exceptional against every retained one. The uniform pair bound gives only O(D) symmetric columns.

Odd columns are pairwise exceptional. For each size 2,4,6 the triangle argument and finite Ramsey imply all but O(D) satisfy A⁎A=0. Indeed a set of k failures cannot contain a fixed-size good clique. Counting subsets of that fixed size forces Ω(k²) bad edges. Here are details of the small self-product classification.

* Project to absolute slopes. Extremal products in this ordered group imply even multiplicity at each level. With multiple levels, the extremal ratio gives vanishing cross product and one extreme has size two. A two-element factor forces a finite-order left quotient by permutation of the other finite set, hence a reflection. Symmetry transfers. For three levels all have size two and ratio one forces the middle level symmetric too. Unique adjacent ratios transfer the common center. In geometric progression l,m,u, translate the extreme centers to zero and choose the splitting to make the low translations zero. Write the high translations ±v and middle translations z±w. Cancellation at ratio m/l=u/m matches {(w±z)/l} and {(v−w±z)/m} modulo two. If z≠0 the two-element differences have unequal magnitudes, impossible.
* On one absolute level the two slope signs give translation sets with the same difference multiset modulo two. An empty side or unequal sizes 1 versus 3 or 5 fail by the unique extreme difference. Sizes 2 versus 4 fail by parity of unordered pairs. Equal sizes one or two give reflected translates. For triples a repeated unoriented difference gives an arithmetic progression determined up to translation by the extreme gap. Otherwise ordering by a generic functional identifies the total gap and the two successive gaps up to reversal. Thus the sets are reflected translates or translates. In the latter case change the lift of e_i to get two identical caps X±e_i with |X|=3.

**Accounting for caps.** Put the O(D) unclassified, symmetric and odd columns into an exceptional list. Also list every column of exceptional degree greater than D, only O(D) by the edge bound. Among remaining collinear six-columns take one anchor if available and list its exceptional neighbors too. Form W from the span of the exterior projections and all listed axes **after** these choices. If w=dim W and R counts exterior points, then 6w≤R+O(D). Indeed extend a basis of exterior projections to a represented basis, reapply the preceding uniform classification and charge at least six distinct exterior points per selected exterior direction except O(D) of them.

The span of all vectors in W of support at most three has a basis chosen among those vectors. Their support union uses at most 3w indices. For a six-column i outside that union put H=π⁻¹W and B=S∩H. No collision along a direction in H+Re_i outside H can involve points outside B and the two caps of i. Otherwise subtracting a multiple of e_i yields a vector of support at most three in W containing i, or cancellation of the i coordinate forces the other axis into W. Hence for every a∈H the union B∪(X+a)∪(X−a) has even cardinality by projection along e_i−a. B is even because every column outside is even.

For noncollinear caps normalize X to (0,0),(2,0),(0,2). Write f(a)=|(X+a)∩B| mod 2. Then f(0)=1 and for nonzero a the sum f(a)+f(−a) equals the parity of cap intersections outside B. Summing over opposite nonzero shift pairs forces an odd number of missing cap midpoints since 3|B|−f(0) is odd. On the integral cap plane instead sum over all shifts with weights t^(i+2j) in F₄, t²+t+1=0. Both f sums vanish by the three cap weights, while each missing midpoint contributes t+t²=1. Contradiction.

For a collinear anchor with line direction L, a good partner contributes an even number of occupied L-parallel lines. In the cross-ratio equation fix signed ratio and displacement modulo L. For the positive anchor slope each nonempty partner fiber has a unique extreme longitudinal difference against the anchor triple, so the opposite-slope fiber at opposite displacement must be occupied. Conversely the same holds after reversal. These are distinct fibers paired by sign. The anchor itself contributes two lines. A good collinear six-partner must have parallel cap line. Otherwise the nine cross differences of triples are distinct, so their set must equal its negative by cancellation at positive ratio one. Projection along the partner direction would force central symmetry of the anchor triple. Thus the chosen anchor works for every surviving collinear six-column. Outside H all columns contribute evenly, in disjoint projected fibers, so B occupies evenly many L-lines. Translate the candidate cap line to L. Each nonempty B fiber at nonzero class modulo L forces its opposite by choosing a shift with exactly one extreme cap coincidence. Even line count leaves the zero fiber empty. A longitudinal half-diameter shift now gives one intersection of the two caps and none with B, impossible.

Consequently s, the number of ordinary six-columns, is at most 3w+O(D). Counting gives n≥8d−2s+R−O(D)≥8d−O(D). For the upper bound the verifier tests the 30-point middle layer alone and with one cap pair from Cloud17Seed.lean by direct projected fiber counts for every secant. Use that same pair on each new axis. Horizontal directions add equal contributions in each opposite pair, single-axis directions reduce to the seed plus isolated points, and cross-axis secants pair by exchanging planar offsets and reversing both signs. The 30 middle points span the plane and the caps supply the remaining axes. This proves the asserted upper count. No exact dimension-three minimum or upgrade of Theorem B is claimed.

## 7. Butson cores beyond abelian groups

The strike name refers to **orders 15 and 17 with alphabet 12**, not a matrix with alphabet 17. A normalized bordered group core has first row and column ones and remaining entries c(uv⁻¹), c taking twelfth-root values on a group G of order N−1. With star conjugating and inverting, the conditions in the group ring are

    Σ c = −1,        c c* = N·1_G − Σ_{g∈G} g.

The condition also covers the inverse convention by relabeling. It does not cover all Butson matrices.

**Reduction to abelian halves.** At order 14 the order-seven subgroup has index two. Every group of order 16 has an abelian subgroup K of order eight. In the nonabelian case if the center has size four, adjoin any element of order two modulo the center. A larger center would make the central quotient cyclic. If the center has size two, choose a noncentral x central modulo the center, using the nontrivial center of the quotient 2-group. The conjugacy class then has two elements. Its centralizer has order eight and center of size at least four since it contains x and the original center centrally. A cyclic central quotient implies that this centralizer is abelian. The abelian cases are immediate.

Write c=e+o g for g outside K. Use additive coordinates on K. Conjugation α by g is an automorphism squaring to the identity and h=g² belongs to Fix(α). With convolution on K define R=o α(e*). The exact equations are

    s_e+s_o=−1,    |2s_e+1|²=N,     s_e=Σ e,   s_o=Σ o
    (ee*+oo*)_j = −1                              (j≠0)
    R_j + conjugate(R_(−α(j)−h)) = −1             (all j).

The norm condition follows by applying the nontrivial quotient character to cc*. The identity coefficient is automatic. The cross term is Rg+(Rg)*, since (jg)⁻¹ has coordinate −α(j)−h in the outer coset. This last equation replaces the abelian Fourier filter in explore/core_search.cpp.

**Exhaustiveness.** Enumerate all half multisets satisfying the norm condition, then all words placing one occurrence of a least frequent symbol at index zero (ties broken by exponent). Each half can independently be translated into this form. Left translation of the full c normalizes e, then changing the coset representative normalizes o while updating h by an element of (1+α)K. All fixed h are tested. Keeping just the earlier half from each matched pair loses nothing. Right multiplying c by g⁻¹ swaps the halves using new representative g⁻¹. Identical halves are impossible by the sum equation since −1/2 is not an algebraic integer. Matching uses the sums and autocorrelations at one shift from each inverse pair. Every automorphism is generated by specifying images satisfying the cyclic orders and checking α²=1, so no listing of nonabelian isomorphism types is needed.

Arithmetic uses the integral basis 1,z,z²,z³ with z⁴=z²−1 for z a primitive twelfth root. The verifier packs linear combinations in signed radix 1024, with products of roots handled by exponent differences. Every comparison has coefficient differences bounded by 4·8²+4·8+1+17<1024. Reduction modulo the radix followed by induction therefore makes packed equality exact.

| N | K | ordered half pool before translations | α including identity | normalized candidate pairs | hits |
|---:|---|---:|---:|---:|---:|
| 7 | C₃ | 78 | 2 | 4 | 4 |
| 15 | C₇ | 282,240 | 2 | 0 | 0 |
| 17 | C₈ | 2,657,032 | 4 | 624 | 0 |
| 17 | C₄ × C₂ | 2,657,032 | 6 | 832 | 0 |
| 17 | C₂³ | 2,657,032 | 22 | 2,688 | 0 |

These are loop counts with possible translation duplicates. Hits count surviving (pair,α,h) tests. The positive control guards against a spurious empty complement lookup. This extends the original abelian result with an independent direct group-ring enumeration. The CMS relaxation is separate. The original verifier checks 43 final inequalities exactly and the larger floating separation run cannot itself certify all 459,927 constraints.

## 8. Covering, Landau, Hermitian and Golay checks

**Strike 01.** I replayed verify_ternary_covering_exact.py, including the local profile maxima, tail bounds, fixed-size exclusions, adversarial suite and the 57 explicit small codes. It reports PASS, 1,074 rejections and 70 load-bearing ablations. The 35 files cover a selected set of total-length-14 mixed cells. The printed subtotals 19+3+12 omit the separately labeled exact case (t,b,R)=(13,1,1) from those three buckets. The receipt groups all 16 non-improvements together. I found no defect in the integer lower-bound argument. Its Lean portion proves the generic dual implication and numerical comparisons, while the exact Python replay does the per-cell configuration checking. “Strict” here means against the supplied comparators, without an updated literature survey.

**Strike 05.** The later PR receipt supersedes the partial build status for K9, K11a and GapRows only. In K11a the coset enumeration assumes orthonormal generators, and GapRows checks the normalized polynomial expansion. I inspected tools/gap_slp.py, tools/landau_data.py and the K10 draft. The latter draft still has its memory and post-substitution proof issues. Its data suffice for a stronger *conditional* real inequality.

Let S=a₁+Σ_{k≥2}a_k with a₀ and the higher coefficients nonnegative, a₁=x²a₀, 1≤x≤√2. Use the eight Pairing hypotheses of scratch/K10.lean, meaning a₀M₀+a₁M₁+Σa_k M_k≥0 for each measure. The verifier parses the eight literal lists and knots. For a list of degree d, cap C and atoms (X,w), put

    u_j=((j+1)(d+1−j))²,    h_k=Σ_{j=0}^{d−k} u_j u_(j+k),
    P₀=1,  P₁=X,  P_(k+2)=2X P_(k+1)−2^100 P_k,
    M_k=h_k Σ w P_k(X)/(C h₀ 2^(50k))  through d, and zero thereafter.

All M_k≤1 for k≥2 by direct integer inequalities. Thus S≥a₀[(1−M₁)x²−M₀]. Include also S≥a₀x². For Q=34.488122110440701212 the difference of each active line in x² and Q(x−1)² is concave in x and nonnegative at its two rational endpoints, whose intervals cover the desired domain. This proves S≥Q a₀(x−1)². At zero-based knot 6 **all nine** lines fall strictly below (Q+10⁻¹⁸)(x−1)², so this is the sharp floor at scale 10¹⁸ for this envelope. This upper test is solely about the envelope. It does not give examples saturating the analytic problem or a Lean build of K10.

**Strike 06.** The native verifier replayed the rank-23 Gram, layering and moment checks and all six quaternary Farkas certificates. The rank-23 results and the Hermitian claims have different verification coverage. The latter use the Python branch argument. For a k-dimensional F₄-linear code let m be the rank of its restricted Hermitian form, M=4^k. If the form is nonzero it has a vector of norm one. Otherwise expanding the norm on x+ty for all t gives Tr(tB(y,x))=0 for all t, forcing B=0 by the nonzero trace on F₄. Split off the unit vector and repeat, leaving a radical of dimension k−m. Weight parity is self-pairing, hence the parity of the number of nonzero orthonormal coordinates. Each contributes signed count 1−3=−2 and the radical contributes 4^(k−m). This proves

    #even including zero = M(1+(−1/2)^m)/2,
    #odd                 = M(1−(−1/2)^m)/2.

For m≥2 the exact maxima are 5M/8 even at m=2 and 9M/16 odd at m=3, attained by coordinate spaces at those ranks. Subtract one on the even side when excluding zero. The recurrence is already present in K11a as E_closed. Applying it to the full nondegenerate quotient sharpens Strike 06's odd LP cap. The six original exclusions stay valid by weakening to the original constraints. I make no additional distance claim for [98,16] or [116,7].

## 9. Exact operator bridges

**Seidel.** The Round 4 VECTOR1_FINDINGS uses tr(S³)=n(n−1)(n−2)−12T⁻ for the negative triangle count T⁻. In particular the trace is 2 mod 4 exactly for n=3 mod 4. If n is odd, a further local constraint survives. Write E for the number of negative edges and d_i for their degrees. The parity of the count t_i of negative triangles through i is

    t_i ≡ (n−2)d_i + E−d_i ≡ E mod 2.

Indeed parity of a triangle is the sum of its three negative-edge bits. Therefore **all (S³)_ii agree modulo 8**, and each is n tr(S³) mod 8 since n²≡1 mod 8. This is an anchor-by-anchor cut when using integral moment counts. The script checks all sign assignments for orders 3 through 6 and the cubic trace 20,475 of the rejected 75-point candidate. At 75 the required residue is 2 mod 4. These congruences neither certify the exact continuous relaxation nor prove that a specified SDP is blind. They constrain integer realizations. The operator is the edge-to-triangle incidence matrix over F₂ followed by the vertex-to-triangle incidence transpose. Its rows on edges are identical at odd n. Differences between two anchor rows give explicit annihilators.

**Signed E₆ lifts.** Source coordinates are in portals_dec31_kdv_shtuka_oame/opus77_kdv_shtuka_cubics, synthesis §7 and verify_kdv_shtuka_cubics.py. I used its line-to-slot permutation, reconstructed the 45 coefficients by the cyclic Zorn trace and two alternating determinants, and generated the reflection permutations by the Picard intersection form. For a signed slot multiplier u_{i,a}=1+2b_{i,a} modulo four the polynomial equation

    c_(s_i t) ∏_{a∈t} u_(i,a) = c_t

reduces after subtraction and division by two to Σ_{a∈t} b_{i,a}=(c_t−c_(s_i t))/2 mod 2. A Coxeter word gives zero on the right and counts traversals on the left. This is exactly a first-order lift at the all-ones point of an integer polynomial system. For generators 1,2,3,5 the coefficient and augmented ranks are 102 and 103. In zero-based source notation the left-null certificate consists of

    P(1,0 8 13) P(1,1 8 17) P(2,2 6 13) P(2,3 6 14)
    P(5,0 8 13) P(5,1 6 12) P(5,1 8 17) P(5,3 6 14)
    R(2,1,1) R(2,1,4) R(3,1,3) R(5,1,0)
    R(5,1,1) R(5,2,1) R(5,2,4) R(5,3,3).

Their XOR is (0,1). The obstruction lives in the cokernel of the Jacobian, just as Λ kills J_U but pairs to one with the Fano carry. The common operation is to take a residual divided by p and test it against a left-null vector. This directly transports the verification method. It does not identify the reflection variety with a tensor variety or rule out other forms of descent.

## 10. Reproduction and disposition

Independent script in this directory, run with PYCACHE=0 and bytecode disabled. Use the supplied directory structure for the relative data reads.

```sh
export PYCACHE=0 PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_fallback_batch2.py
python3 -I -O -B verify_fallback_batch2.py
python3 -I -B -W error verify_fallback_batch2.py
```

No bare assertions, float or complex constants, or true division in the verifier AST. File hashes and output parity are recorded in the executive receipt. General proofs use arbitrary dimensions or primes as stated. Finite replay alone is not a universal quantifier. The script checks the new witnesses, all 139 possible short support patterns in the proof's overestimate, the normalized pencil systems and counts, binary family equality, small group identities and the planar and spatial seeds, both shortening searches, the entire stated Butson search, conditional K10 arithmetic, Hermitian recurrence and operator certificates.

Additional native replays passed for the two v24 hypergraph colorings (4,082,925 and 470,155,077 subsets, zero monochromatic), v28 witnesses, v29 independent checker, v31 census and witnesses, v32/34 independent checks, Strike 01, Strike 06 and the linked Albert certificate. I did not rerun the full v34 sieve or regenerate historical Lean logs. Old search claims outside those replays are identified as inherited.

**First PR.** Pair the all-prime carry construction with the pencil collapse proof and the explicit correction to the v34 implication. A small formal target is the 28-term Fano witness, with separate lemmas for cancellation, dual singularity and odd pairing. Keep the full-union argument beside it. Follow with independent submissions for the group-core exclusion and the distance certificates. Open questions include global separation elsewhere, the shortest separating tuple, unrestricted Butson existence, the two full distances, and the local R+2 FMM decisions.
