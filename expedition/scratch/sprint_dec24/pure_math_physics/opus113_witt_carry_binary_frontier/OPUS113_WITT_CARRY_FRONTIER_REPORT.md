# Binary Witt carry — two excluded lengths and the four-cube

## Results

**The unrestricted binary minimum satisfies**
$$
                         15\le L_2^*\le 28.
$$
**Every binary cancellation in $4\times4\times4$ has zero class, at every length.**
The two conclusions use different finite arguments. The length bound uses only the first census below. The four-cube theorem also uses an enumeration of spaces of detector matrices.

All dimensions in the subsequent restrictions refer to actual factor spans, in any order. Write $r_{ab}$ for the dimension of the space spanned by the products in the indicated two modes.

* At any length, a nonzero class with two mode dimensions $4,4$ requires $r_{44}\ge11$. For the pairs $4,5$, $4,6$ and $5,5$ the bound is $r_{ab}\ge10$.
* A nonzero class with two four-dimensional modes would give one in $4\times4\times5$ of no greater length. It requires length at least 16. In the reduced example the $4,4$ pair has rank exactly 11.
* At length 15 the only remaining shapes are $4\times5\times5$ and $5\times5\times5$. In the first shape both $4,5$ ranks must be 10 and the $5,5$ rank is 10 or 11. In the second, all three ranks must be 10.

These results exclude 13 and 14 from the supplied ASTRA96 interval. I found no shorter construction. The unrestricted lengths 15 through 27 remain unresolved here. The report also gives a negative result for an order-seven diagonal construction and a prime-field carry formula.

The prior inputs were the supplied [ASTRA96 proof](../astra96_witt_carry_frontier/ASTRA96_FULL_PROOFS.md) and [verifier](../astra96_witt_carry_frontier/verify_astra96_frontier.py). The thin-mode proof, connected-span argument, simultaneous lifting criterion and Fano example below are included for completeness and credit to that work. The new finite arguments extend the pair-space method and use the dual singular locus directly. The [standalone verifier](verify_witt_carry_frontier_opus113.py) imports only Python's standard library.

## 1. Detection and divided sums

Work in factor-span coordinates. Inclusion and projection back preserve vanishing in both directions for this change of ambient space. Indeed, lift a linear map by an integer matrix and apply it to the lifted sums. Changes of lift contribute tangent vectors by expansion modulo $p^2$, and the map takes old tangents into new ones. We can also discard a zero product by taking its zero factor lift to be zero. Discarding it can only shrink the tangent space.

For $u_i=x_i\otimes y_i\otimes z_i$, a linear functional $\Phi$ annihilates $J_U$ exactly when all three partial evaluations vanish separately at each triple. Linear duality thus identifies nonvanishing with the existence of such a singular detector having nonzero divided pairing. Detection by a fixed form is additive over terms in the following sense. Choose integer representatives for its coefficients. On each singular triple define
$$
h_\Phi(x,y,z)=\widetilde\Phi(\widetilde x,\widetilde y,\widetilde z)/p\pmod p.
$$
The numerator is divisible by $p$. Changes to the factor lifts make no difference by singularity. For a cancellation, $\Phi(K_U)=\sum_i h_\Phi(u_i)$. Changing the form lift adds a linear function of $u_i$ to $h_\Phi$, which sums to zero. Consequently, on the entire finite set of singular triples there is a detected relation exactly when the column span of $(u,h_\Phi(u))$ contains $(0,1)$. Over an odd prime, scalar coefficients of a relation can be absorbed into a factor using lift independence. Over two, the test just uses subsets. Only a shortest witness need be a circuit.

For binary bit lifts write $\land$ for coordinatewise product in the chosen bases. In any coordinate the number of ones $m$ is even, so $m/2\equiv\binom m2\pmod 2$. Thus the requested expression is precisely
$$
 K_U=\sum_{i<j}u_i\land u_j,\qquad
 \Phi(K_U)=\sum_{i<j}\Phi(x_i\land x_j,y_i\land y_j,z_i\land z_j).
$$
The representative depends on the bit bases. This calculation uses no exterior product. The additive $h_\Phi$ test avoids enumerating pairs of terms in the detector search.

### A minimality convention

When imposing upper bounds on length, mode dimensions or ranks of specified pair spaces, take a shortest detected tuple within those bounds, then minimize the sum of the dimensions. The following reductions respect all those bounds.

1. A proper cancelling sublist would partition the cancellation. One part is still detected by the same form.
2. Two equal pair products have the same two factors over the binary field. Replace the two remaining factors by their sum in a single term, deleting a zero result. Singularity persists by linearity, and one can use the sum lift for that factor. All pair spans can only shrink. Thus all three lists of pair products are repetition-free.
3. A mode radical of the detector, meaning the kernel of its map to bilinear forms, can be quotiented out. Detection persists because the detector factors through the quotient, by the map calculation above. Drop any resulting zero products. Thus each detector flattening can be taken injective. In particular no pair space contains an entire fiber $x\otimes Y$ or $X\otimes y$ for a nonzero factor. Such a fiber would force a mode radical.

The qualifier about upper bounds matters. When minimizing under dimension caps, smaller factor spans must be handled as well.

## 2. The thin input and the attained upper bound

Here are details of the binary thin-mode argument used below. Pad a mode of dimension at most three to dimension three, extending a detector by zero. For $x=1,\ldots,7$ in binary notation set $M(x)=\sum_{i:x_i=x}y_i z_i^t:Z^*\to Y$ and let $D(x)=\sum x_j D_j:Y\to Z^*$ represent the detector, with trace pairing. Cancellation puts every coefficient function of $M$ in the orthogonal complement of the three coordinate functions on the punctured cube. This four-space consists of the affine functions, by counting or the test in `thin`. Write $M=M_0+\sum x_jM_j$. Singularity gives $DM=MD=0$ also at zero, and $\mathrm{tr}(D_jM(x))=0$ at each nonzero point. Comparing square-free coefficients gives
$$
 D_iM_j=D_jM_i,\quad M_iD_j=M_jD_i,\qquad
 D_iM_i=D_iM_0,\quad M_iD_i=M_0D_i.                 \tag{1}
$$

On $Y\oplus Z^*$ the diagonal loops $(M_0D_i,D_iM_0)$ commute with every arrow. For positive indices an alternating word is symmetric in those indices by adjacent exchanges. For example
$D_iM_0D_j=D_iM_iD_j=D_jM_iD_i=D_jM_0D_i$ and
$M_jD_iM_0=M_iD_jM_j=M_jD_jM_i=M_0D_iM_j$.
The loops therefore commute. Split successively into their stabilized images and kernels, which are complementary by stabilization of rank and invariant under the arrows.

On a part where loop $t$ is invertible, both $M_0,D_t$ are isomorphisms. Identify by $M_0=I$. Then $M_t=I$, $D_i=D_tM_i=M_iD_t$ and (1) makes the $M_i$ commuting idempotents. Their joint eigenspaces give blocks indexed by nonzero $\ell$ with
$$
 M(x)=(1+\ell\cdot x)I,\qquad D(x)=(\ell\cdot x)D_\ell.
$$
Combine blocks with the same label. On the remaining part all central loops are nilpotent. All two-arrow loops on either side commute by the same exchanges, and $(M_iD_j)^2=(M_iD_i)(M_jD_j)$ for positive indices, with the analogous formula on the other side. Hence all sufficiently long paths vanish. Filter by sums of images of paths of length at least $k$. Using homogeneous bases with deeper levels first makes the arrows strictly upper triangular on the combined space.

For clarity about the divided pairing, within a fixed $x$ all left and right factors lie in the two kernels of the bilinear matrix. Lift bases of these kernels as parts of ambient bases. The sum may be replaced by a lifted rank factorization of $M(x)$ using its actual column and row spaces. Both sums are in the lifted kernel tensor product and differ by twice an element there, whose reduction pairs to zero with $D(x)$. Initial lift changes are harmless by singularity. We can thus work block by block. The triangular part contributes zero, since a strictly upper triangular matrix admits a rank lift preserving that pattern. Scan columns in increasing order, keeping the first independent columns. A column kept at index $s$ has outputs only below $s$ in numerical index, and its coefficient row is supported at indices at least $s$. The lifted product with the strictly triangular detector has trace zero.

On the regular blocks use identity lifts when incident and lift $D_i$ by $\ell_i\widetilde D_\ell$. With $t_\ell=\mathrm{tr}(D_\ell)$ reduced modulo two (zero on absent blocks), the trace equations and pairing become
$$
 \sum_{\ell\perp x}t_\ell\ell=0,\qquad
 \Phi(K_U)=\sum_{x\ne0}\sum_{\ell\perp x}t_\ell
                  \frac{\mathrm{dot}_{\mathbb Z}(x,\ell)}2\pmod 2
$$
where labels are nonzero. Each line of three labels has just one nonempty dependence, and any two labels share a line. Detection forces all seven traces to be one. The half-dot sum is nine. Both other dimensions are at least seven and each first factor occurs, ruling out a proper padded subspace. Each $M(x)$ has rank at least three. With just three terms, each incident block must be one-dimensional and the triangular matrix there must vanish. The factors would be dual bases for the identity on those three coordinates. Each paired coordinatewise product has odd weight by duality and zero label sum by singularity, hence equals $111$. This forces all left columns equal, impossible. There are at least four terms per point.

For equality let $e_j$ be the seven coordinate vectors, $I_x=\{j\ne0:x\cdot j=0\}$ and $m_x=\sum_{j\in I_x}e_j$. Use
$$
 (x,m_x,m_x),\qquad (x,e_j,m_x+e_j)\quad(j\in I_x).
$$
Their matrix sum at $x$ is the incident diagonal. Each label sees a line summing to zero. The form $\sum_j(x\cdot j)y_jz_j$ is singular by incidence, the line relation and disjoint filler supports. The divided pairing is one. The verifier independently counts every tensor coordinate, checks the unordered-pair formula and computes tangent rank 146 in dimension 147.

## 3. A pair-space obstruction

Use two selected modes of dimensions $a,n$, with remaining dimension $c$. Write $W$ for the span of their pair products and $r=\dim W$. In the minimality convention of Section 1,
$$
                 a+n-1\le r\le L-c,\qquad
                 c\le an-r.                                  \tag{2}
$$
The middle bound uses the $c$ independent relation rows from the remaining factor. The last bound uses the injective detector map into $W^\perp$.

For the first bound, take a basis of pair products from the list. Make a hypergraph on those basis positions using the supports of expressions for the other products. It is connected, since otherwise projecting the cancellation into the direct summands would give a cancelling partition. This condition still holds for the family of **all** pure points of $W$ in any pure basis. A disconnected such basis would split all the original products into direct summands, each used since they span.

Starting with singletons, a component on $s$ basis products has sum of its factor dimensions at most $s+1$. To see the invariant, merge $k$ components along a support. The nonempty partial sums have ranks $q_i\ge1$ by independence. Factor them minimally and concatenate. If the dimension losses on merging the full left and right spans are $u,v$, the concatenated factors have ranks at least $\sum q_i-u$ and $\sum q_i-v$. This follows by restricting the addition maps on the direct sums of the component spaces. The resulting matrix has rank at least $\sum q_i-u-v$ by the dimension inequality for a composition. It is pure, so $u+v\ge k-1$, proving the invariant. The final factor spans are full because every pure product in the span has both factors in the corresponding basis-factor spans.

### Simultaneous lift test

Let $P_i$ be a pure basis and let $T(yz^t)=y\otimes\mathbb F_2^n+\mathbb F_2^a\otimes z$. For every nonsingleton support $S$ with pure sum $P$ define
$$
 k_S=(\sum_{i\in S}\widetilde P_i-\widetilde P)/2\pmod2.
$$
Use bit lifts and seek **one** family $d_i\in T(P_i)$ satisfying
$$
      k_S+\sum_{i\in S}d_i\in W+T(P)\qquad\text{for all such }S.          \tag{3}
$$
Expansion modulo four shows that $d_i$ gives exactly the allowed first-order change in a lifted basis product. On the right we can change its expression coefficients for the target by even increments and lift the target factors separately. This proves the equivalence with lifting all pure points into the same free rank-$r$ span of lifted pure basis products. Freeness follows from a unit minor.

Consistency forces zero carry for any tuple using these products. In the lifted basis each old relation row has even residual. Correct it by twice a vector solving the reduced residual equation, possible because the used products span $W$ modulo two. This lifts the remaining factor coordinates so the tensor sum is zero modulo four. Even if a new pure basis was chosen outside the original list, the used products still span, which suffices.

The routine `lift` scans all subsets. From low and second bits $(w,k)$ adding $u$ gives $(w\mathbin{\mathrm{xor}}u,k\mathbin{\mathrm{xor}}(w\land u))$. For a pure sum the second bit is $k_S$. It first tries zero corrections. On failure it projects **all** equations to quotients by $W+T(P)$ using descending pivots. It assigns a variable to every tangent generator at every basis point, allowing redundant generators. Binary elimination uses bit zero for the constant. A residual row equal to 1 is exactly inconsistency.

## 4. Covering the pair spaces

The key computational savings come from treating a repeated left factor as a single right **subspace**, and from testing each possible basis exchange up to a new change of left coordinates. Here and below the census counts are sizes of covers. No uniqueness of representatives is needed.

### 4.1 Left lists and exchange tests

Encode vectors by integers, with successive units $1,2,4,\ldots$. Among all pure bases of $W$ and all left coordinate changes minimize the sorted left list lexicographically. In square format include the option of interchanging the modes before minimizing. The first successive independent vectors in sorted order must be the units. Otherwise one could fix the prior span pointwise and move the next independent vector to the least integer outside it, improving the sorted list.

Remove one copy of each unit. The resulting extra list is still ordered lexicographically among lists being compared with the same units removed. Function `lefts` visits the multisets of extras in this order. It marks equivalent normalized lists by adjacent coordinate permutations and the following basis exchange. For unit $p$ and extra $x$ containing that bit, the map
$$
                 y\longmapsto y+y_p(x+p)
$$
exchanges $x$ and $p$ while fixing all other units. After transforming the other extras, retain $x$ as the image of the former unit. Each operation is reversible and preserves equivalence. The lookup table stores an attainable representative, so even partial orbit reduction by these operations would be safe.

A multiplicity $m$ of a left factor requires $m$ independent right vectors. Multiplicity $n$ would give an entire fiber, excluded in Section 1. In square format, if all left factors are distinct, the right factors must be distinct too. If the only repetition on the left is a double, there is at most one repetition on the right. A triple could be moved to value 1, and two distinct doubles could be moved to 1 and 2. Either would improve the left list after transposition. These tests apply to every choice of bases within the tied groups.

If a new pure sum on $S$ has left factor $v$, replacing **any** basis element indexed by $S$ by this sum gives a pure basis. Function `forbid` precomputes the positions at which replacing the left entry by $v$ admits a strictly better list. It expresses the modified list in its first independent coordinates, sorts the extras and looks up the attainable representative. A sum hitting any forbidden position is impossible. A replacement losing full left span cannot arise in a true basis exchange and needs no rejection for coverage.

### 4.2 Right subspaces

Group equal left entries in decreasing multiplicity, breaking ties by their integer value. For a group of multiplicity $m$, any basis of its right $m$-space gives the same product subspace. These groups remain independent as subspaces of the tensor product under all such replacements. Thus the right problem is to cover ordered tuples of subspaces up to one global change of coordinates.

Suppose the preceding right span is $H$ of dimension $d$, already in the first $d$ coordinates, with a known subgroup $G$ of its automorphisms preserving all preceding groups. A new space $R$ of dimension $m$ increases $d$ by $t$. Its intersection $B=R\cap H$ has dimension $m-t$. The routine `subs` gives all reduced bases for such intersections. It either omits the last coordinate or adds a last pivot whose earlier pivot positions are cleared. Function `flags` keeps one intersection per orbit under $G$ and records the subgroup fixing it. By choosing lifts of a quotient basis in $R$ and extending to an ambient basis, one may now take
$$
                   R=B\oplus\langle e_{d+1},\ldots,e_{d+t}\rangle.
$$
The old span can be held fixed in this step. For continuing the recursion use the stabilizer of $B$ on $H$, invertible transformations of the $t$ new directions, and all maps from these new directions to $B$ as shears. They preserve the previous groups and $R$. For $t=5$ only the identity is used on the new quotient, which can only increase the cover. The bounds on $t$ enforce $0\le t\le m$, $m-t\le d$, $d+t\le n$ and enough remaining columns to reach dimension $n$. Starting at zero proves coverage of `rights` by induction.

### 4.3 Testing many right lists together

In batches of at most 65,536 lists, `wh_table` packs one bit per list. Its entry for mask $s$ says whether the corresponding right columns sum to zero, by XOR of the selected bit planes. If $Y_j$ is the mask of left columns having bit $j$, the rows of the matrix on support $s$ are the right sums on $s\cap Y_j$. All zero signals dependence. Otherwise purity means that every nonzero row equals the first nonzero row. Equality is a zero test on the symmetric difference of masks. It suffices to try the first nonzero row among the distinct nonempty masks. Actual nonzero row flags give the left vector used for the exchange test.

A minimal witness has at least $r+4$ distinct pair points by Sections 1–3 whenever the remaining mode has dimension at least four. A descending threshold counter intersects the mask for at least $j-1$ previous successes with the current pure mask and adds it by union to the mask for at least $j$. Four successes beyond the basis are required. Finally propagate reachability from basis position zero along pure supports for $r-1$ passes. This includes every reachable position, since a shortest connecting path never needs to revisit a vertex. The verifier rechecks independence and point count for the surviving bases.

### 4.4 Exact counts and consequences

| Pair | $r$ | Left lists | List pairs before masks | Fixed lifts suffice | Adjusted lifts |
|---|---:|---:|---:|---:|---:|
| $4,4$ | 7 | 26 | 20,657 | 58 | 0 |
| $4,4$ | 8 | 56 | 284,466 | 938 | 143 |
| $4,4$ | 9 | 109 | 3,505,642 | 7,931 | 1,694 |
| $4,4$ | 10 | 200 | 41,432,616 | 64,968 | 15,872 |
| $4,5$ | 8 | 62 | 722,327 | 202 | 6 |
| $4,5$ | 9 | 127 | 21,860,961 | 4,545 | 665 |
| $5,5$ | 9 | 162 | 41,860,717 | 1,465 | 163 |
| $4,6$ | 9 | 133 | 9,238,078 | 32,219 | 30 |

All **130,899** surviving systems are consistent. Of these, 18,573 require a common adjustment for the chosen basis. The stronger pruning and different right bases change the counts from the supplied verifier.

To obtain the all-length pair-rank claims, suppose a detected tuple satisfies one of the following sets of caps on two dimensions and their pair rank, allowing mode interchange:
$$
           (4,4,10),\quad(4,5,9),\quad(5,5,9),\quad(4,6,9).
$$
Minimize within this union. If either capped mode shrinks to at most three, the other capped mode is too small for Section 2. The same section rules out a remaining mode of dimension at most three. After any shrinkage the actual pair dimensions and rank therefore fall in the table by (2). All hypotheses of the search apply, and (3) contradicts detection. This argument does not assume that a shortest tuple in a fixed exact shape stays in that exact shape under projection.

For the global lower bound suppose $L\le14$ and take a shortest example, ordering dimensions $a\le n\le c$. Section 2 gives $a\ge4$ and (2) gives $a+n+c\le15$. For $4,4$ we have $r\le10$. For $4,5$ or $5,5$ we have $r\le9$. No other two smallest dimensions fit. This proves $L_2^*\ge15$ independently of the next census.

## 5. All-length vanishing in the four-cube

Assume there is an example with all dimensions at most four. Minimize as in Section 1. Section 2 forces dimensions exactly four. In one mode identify the detector with its four-dimensional image $H$ in the space of $4\times4$ binary matrices. This loses only a choice of basis of that mode. Use the ordinary entrywise pairing on matrices. For a pure matrix $P=yz^t$ put
$$
 \mathcal S(H)=\{P\ne0\text{ pure}: P\perp H,\ H\cap T(P)^\perp\ne0\}.
$$
Indeed the singular triples are all $(x,P)$ with $P\perp H$ and $0\ne M(x)\in H\cap T(P)^\perp$, where $M$ is the slice isomorphism. The two required tests from the preceding sections are
$$
           |\mathcal S(H)|\ge15,\qquad
           \dim\langle\mathcal S(H)\rangle\ge11.               \tag{4}
$$
The first uses distinct pairs and the global length bound. The second uses the $4,4$ pair-rank result. We now cover all $H$ that could pass, and solve the augmented-column problem on their entire singular loci.

### 5.1 A flag of matrix spaces

Choose a nonzero $A$ of minimal rank $t$ in $H$. Independent invertible row and column operations put it in the first $t$ diagonal positions. Rank four as minimum leaves no singular triples. If $t=3$, each nonzero slice admits at most one pair, since both kernels have dimension at most one. All fifteen slices must have rank three for (4) to hold.

Choose $B$ outside $\langle A\rangle$ minimizing the sorted pair of ranks on its coset modulo $\langle A\rangle$. Within the coset take the lower rank, then the lower integer on a tie. Set $Q=\langle A,B\rangle$. Choose $C$ outside $Q$ minimizing the sorted four ranks on $C+Q$. Set $E=\langle A,B,C\rangle$. A fourth direction $D$ is a nonzero coset modulo $E$. The choice of each minimum is lexicographic. The tests in `nets` compare the two new pairs to the chosen pair, and those in `extensions` compare the four remaining pairs and two remaining four-element cosets to the respective minima. They also check the minimum single rank. For $t=3$ the early full-rank rejection is used on $E$. Retaining some extra final extensions is harmless.

Here are the orbit reductions in detail. The action on a rank-one **matrix of coefficients** is $uv^t\mapsto (gu)(hv)^t$, extended linearly. The dual coordinate changes on factors preserve the problem, including divided detection by Section 1. In `generators`, within the first $t$ positions use paired inverse-transpose transvections. A shear adding a coordinate outside those positions into any other coordinate fixes the first $t$ units and can be used on either side alone. These operations preserve $A$. Starting from each still unseen normalized $B$, traverse its orbit modulo $A$ under these generators, normalizing after each step.

For a traversal with starting coset $b$ record a transporter $h_x$ from $b$ to each visited coset $x$. On an edge $x\xrightarrow{g}y$ to a visited coset, $h_y^{-1}gh_x$ fixes $b$. The code keeps up to 16 such nonidentity elements for the next stage. It traverses the $C$ cosets modulo $Q$ with these operations, marking all four representatives of each visited coset, and keeps up to ten further stabilizing elements for $E$. The final action on the quotient by $E$ is obtained by reducing transformed coordinate vectors by descending pivots. The verifier checks the indicated stabilizations. Subgroups suffice throughout. Every marked alternative is equivalent by an actual invertible map preserving the earlier flag, and the rank comparisons are invariant on its cosets. These counts therefore need no group-order or complete-stabilizer assumption.

### 5.2 The fourth-direction filter

Choose the 13 nonpivot coordinate units of $E$ as a complement. The 8,191 nonzero masks label all extensions. For each of 225 pure points orthogonal to $E$, consider the evaluation map
$$
                 T(P)\longrightarrow E^*,\qquad
                 u\longmapsto(e\mapsto\langle u,e\rangle).
$$
If its rank is less than three there is already a nonzero element of $E$ killing $T(P)$. The sole remaining condition is $D\perp P$. If the rank is three, restriction of $E$ to $T(P)$ is injective. A nonzero combination in the extended space kills $T(P)$ exactly when the restriction of $D$ lies in the restricted image of $E$. Equivalently
$$
                       D\perp(T(P)\cap E^\perp).
$$
This includes $D\perp P$ since $P$ lies in that intersection. Function `orthogonal` eliminates the evaluations of the eight tangent generators, carrying along their preimages to span the kernel. Each required orthogonality is a bit mask of extensions, computed by restricting to the 13 complement coordinates. The threshold counter now requires fifteen successful points. Traverse extension orbits among these candidates and impose the flag rank comparisons.

### 5.3 Direct singular-point test

The code recomputes singular points from the actual matrix slices. The table `zero[M]` records the pure points pairing to zero with $M$. To test $Mz=0$ it places each row of $M$ into **each** possible row position and intersects the zero masks. This tests $y_i(Mz)_j=0$ for all $i,j$, which suffices since $y\ne0$. The column test is the transpose version. The intersection is `sing[M]`. Intersect this for a given slice with the common annihilator of the four basis matrices, then take the union over nonzero slices to recover $\mathcal S(H)$. Check its count and discard spans below eleven.

For each remaining singular triple compute $h_\Phi$ using binary lifts of the four basis matrices. If their integer sum selected by $x$ has low and second bit matrices $w,k$, the correct bit is
$$
          \left\lfloor\frac{\mathrm{wt}(w\land P)}2\right\rfloor+
                         \mathrm{wt}(k\land P)\pmod 2.
$$
The low-bit weight is even by singularity. Eliminate the 65-bit columns with $x\otimes P$ above the low bit $h_\Phi$. A pivot equal to 1 would be detection on some subset of the full singular locus.

| Minimum rank | Pencil representatives | Three-spaces retained | Extensions failing span | Augmented tests |
|---|---:|---:|---:|---:|
| 1 | 12 | 618 | 38,447 | 5,754 |
| 2 | 25 | 6,809 | 175,362 | 895 |
| 3 | 16 | 2,035 | 482 | 0 |

All 6,649 augmented tests exclude the pivot 1. This rules out the putative minimal example and proves the four-cube theorem. The table covers the required flags with possible duplication. It is not a count of isomorphism classes of trilinear forms.

### 5.4 The remaining shapes

Given two four-dimensional modes, minimize under these two dimension caps and the original length cap. Neither capped mode can shrink. The remaining dimension $c$ satisfies $c\le16-r_{44}\le5$ by (2), and $c\le4$ is now impossible. Hence $c=5$, $r_{44}=11$, and $L\ge16$.

For $L=15$ the sum of ordered dimensions is at most 16. Two fours are excluded. The cases $4,5,6$ and $5,5,6$ would have smallest-pair rank at most nine, as would $4,6,6$. These all fail Section 4. In the remaining cases the rank conditions in the opening statement follow directly from the pair bounds and $r_{ab}\le15-c$, applied in each order.

## 6. A structured upper-bound search

Consider the diagonal form on $4\times15\times15$
$$
          \Phi(x,y,z)=\sum_{j=1}^{15}(x\cdot j)y_jz_j.
$$
Take $g$ on the first three binary coordinates to be multiplication by the residue of $T$ modulo $T^3+T+1$ in the power basis, fixing the fourth coordinate. It has order seven, with nonzero orbits represented by $1,9,8$ of sizes $7,7,1$. Act on labels by $g^{-t}$, permuting both other coordinate sets. This preserves the form.

**Restricted exclusion.** No list detected by this form consists of at most three complete orbits with moving first factor and arbitrary additional singular terms with first factor 8. In particular this excludes detection by the given form for invariant lists of length below 28.

For each moving representative $x$, singularity forces both other vectors to be supported on the seven labels in $x^\perp$. Their overlapping support must have label XOR zero. Enumerate the two nonempty seven-bit supports $u,v$ with this property. Transport the labels around the orbit, summing the pure tensors by XOR to obtain $w$. Sum the local divided evaluations to obtain $q$, using
$$
           h_\Phi(x,y,z)=\sum_{j:y_jz_j=1}\mathrm{dot}_{\mathbb Z}(x,j)/2\pmod2.
$$
For $x=8$ singularity requires both vectors supported on labels 1 through 7, and the divided evaluation is zero. Thus we may erase all coordinates of $w$ in $8\otimes\langle e_1,\ldots,e_7\rangle^{\otimes2}$, even allowing arbitrary filler there. Pack $q$ below the remaining bits. The 5,220 distinct original signatures give 5,204 projected keys. A detecting cancellation needs XOR equal to 1. The key 1 is absent, no two keys differ by 1, and for each pair of distinct keys $a,b$ the key $1\mathbin{\mathrm{xor}}a\mathbin{\mathrm{xor}}b$ is absent. A repetition cancels in pairs. This proves the exclusion. It places no restriction on an unrelated detector or general nonsymmetric lists.

## 7. Prime fields and later lifting steps

Write $\odot$ for coordinatewise multiplication, with zeroth powers taken as the all-ones vector. For any prime $p$, a representative of the carry class is
$$
 -\sum_{\substack{m_1+\cdots+m_L=p,\ m_i\ge0\\
                   \text{at least two positive}}}
 \frac{1}{p}\binom{p}{m_1,\ldots,m_L}
             \bigodot_i u_i^{\odot m_i}\pmod p.                  \tag{5}
$$
Indeed choose the coordinatewise $p$th powers of integer factor lifts as new lifts, valid by Fermat's identity. The lifted products are then the corresponding powers of the old lifted products. In each coordinate the $p$th power of their **old** sum is divisible by $p^2$. Expand that power and move the mixed terms to the other side. Every displayed multinomial coefficient is divisible by $p$ before division, so mixed terms may then be reduced modulo $p$. This proves (5), with the binary expression of Section 1 as its first case. At $p=3$ it reads
$$
       -\sum_{i\ne j}u_i^{\odot 2}\odot u_j
          +\sum_{i<j<k}u_i\odot u_j\odot u_k .
$$
For a fixed partial lift cancelling modulo $p^s$, $s\ge1$, divide its sum by $p^s$ and reduce modulo $p$. Changes to factor lifts by $p^s$ times arbitrary corrections translate that residual by precisely $J_U$, since terms with two corrections are divisible by $p^{s+1}$. Thus extension by one step is equivalent to vanishing against every original singular functional. For $s>1$ this obstruction is relative to the chosen partial lift. No improved odd-prime minimum or compatibility across different partial lifts is claimed.

## 8. Reproduction

From this directory, with Python 3.10 or later, run

```sh
python3 -I -B verify_witt_carry_frontier_opus113.py
python3 -I -O -B verify_witt_carry_frontier_opus113.py
python3 -I -B -W error verify_witt_carry_frontier_opus113.py
```

The program constructs its own finite sets, group operations, bit planes, annihilators and linear systems. It reads no saved enumeration. Checks use explicit exceptions and remain active under optimization. The calculations use integers only. Sections 1–7 give the mathematical reductions and general identities. The finite counts and witness checks are recomputed by the program.

All three commands passed under Python 3.14.8. Each exited 0 with empty stderr, byte-identical stdout by direct comparison, and zero bytecode cache artifacts in the work directory. The common stdout SHA-256 was `e654dc7c1d441ae634008063e6f513e535d25322d524d8937fa20c830dbb0e78`. The verifier SHA-256 was `f2039ed2bd5541b6a08e498ac00033656dcf900c5d527575fabecd80c8b0f3e8`.
