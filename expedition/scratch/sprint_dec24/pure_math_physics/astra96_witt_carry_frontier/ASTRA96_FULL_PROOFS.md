# Binary Witt carry and the seven-label projector test

## Results and scope

* **Binary length.** The certified interval is **[13, 28]**. The lower bound combines a structural result with a finite calculation. Among shapes with a mode of dimension three the minimum is **exactly 28**, and each other mode needs dimension at least seven. This rules out every proposed smaller three-dimensional format, at every length. The unresolved lengths 13 through 27 require all three dimensions at least four.
* **Global unions.** There is strict separation in binary shape **28 by 28 by 28 at length 28**, with explicit tensors in each set difference. More generally, at a fixed length over a prime field, a nonzero class in some shape is equivalent to unequal unions in some shape. The cube of side the length suffices. This change of ambient dimensions is essential to the quantifiers.
* **Seven labels.** Both the ordinary and the marked six-label laws extend. The strengthened four-anchor projector test passes, retaining the impossible Seidel trace 20475. This is a finite relaxation result.

The inputs are Sections 2, 3 and 4 of `../astra92_fallback_witt_mod4/ASTRA92_BATCH2_FULL_REPORT.md`, its companion `verify_fallback_batch2.py`, and the first section of `PROOFS.md` with `anchor_moments.py` and `projector_blocks.py`. The anchor files here are under `../vibe_swarm_hodge_grothendieck_r4/scratch_work/pre_sealing_scratch/astra_pingpong/`. The verifier imports none of those files. We use the source's cancelling-factor convention, in particular its individual zero factors and its distinction between a pencil or a small core and the entire ambient locus.

## 1. Definitions

Over the prime field let $U=((x_i,y_i,z_i))_{i=1}^L$ have zero sum of pure tensors. Write $X,Y,Z$ for the factor spans, $W_X=\langle y_i\otimes z_i\rangle$ and cyclically. Write $A,B,C$ for the ambient spaces. With tensor factors ordered as usual put
$$
J_U=A\otimes W_X+B\otimes W_Y+C\otimes W_Z,\qquad
K_U=p^{-1}\sum_i\widetilde x_i\otimes\widetilde y_i\otimes\widetilde z_i\pmod p.
$$
The tildes denote any integer representatives. Changing lifts adds exactly $J_U$, by expansion modulo $p^2$. The class is $[K_U]\bmod J_U$. A trilinear functional $\Lambda$ annihilates $J_U$ iff all three partial contractions vanish at each term. Call this singularity. The degree-one and Witt unions are respectively $\mathcal D_L=\bigcup_U J_U$ and $\mathcal W_L=\bigcup_U(K_U+J_U)$ over **all** cancelling tuples. The first is the linear coefficient over the dual numbers, the second the divided sum modulo $p^2$.

Projection and inclusion commute with the class in the sense of sending representatives to representatives modulo the receiving tangent space. Lift the linear maps to integer matrices to see this. We can work inside the factor spans. For a shortest nonzero class we can drop zero products, using zero lifts. A partition into two shorter cancellations is impossible since the two corrections add. A tensor of ordinary rank at most $L$ belongs to both unions by setting one factor of each product to zero and varying it, or by multiplying it by $p$.

## 2. Sharp theorem with a binary mode of dimension three

**Theorem.** In characteristic two over the prime field, if $\dim X\le3$ and the carry is nonzero, then $\dim X=3$, $\dim Y,\dim Z\ge7$, and $L\ge28$.

Pad the first mode to three, discard zero products and choose a detecting functional. Put $V=Z^*$, $M(x)=\sum_{i:x_i=x}y_i z_i^t:V\to Y$ for the seven nonzero $x$, and write the dual matrix as $D(x)=\sum x_i D_i:Y\to V$ (here $i$ indexes coordinates). Pair by trace. Cancellation says every entry of $M$ is orthogonal to the three coordinate functions. The functions $1,x_1,x_2,x_3$ are independent and orthogonal to the coordinates on these seven points, by counting. Thus
$$
M(x)=M_0+\sum_i x_i M_i.
$$
Singularity gives $D(x)M(x)=M(x)D(x)=0$ and $\mathrm{tr}(D_i M(x))=0$ for every $i,x$. Here the trace constraints are for nonzero $x$. The first two products vanish also at zero. Comparing square-free coefficients on the Boolean cube gives
$$
D_i M_j=D_j M_i,\quad M_i D_j=M_j D_i,\quad
D_i M_i=D_i M_0,\quad M_i D_i=M_0 D_i. \tag{1}
$$

### 2.1 Splitting the two spaces

On $Y\oplus V$ take the block diagonal operators $T_i=(M_0D_i,D_iM_0)$. They intertwine every arrow $M_j,D_j$, including $M_0$. Indeed alternating words of positive indices are symmetric in their indices by adjacent exchanges in (1). In particular $D_iM_0D_j=D_iM_iD_j=D_jM_iD_i=D_jM_0D_i$. Similarly $M_jD_iM_0=M_iD_jM_j=M_jD_jM_i=M_0D_iM_j$. This also proves that the $T_i$ commute.

Split successively into stabilized kernel and image of each $T_i$. These are complementary by rank stabilization and are preserved by the arrows. On a piece where $T_t$ is invertible, $M_0,D_t$ are isomorphisms. Identify by $M_0=I$. Then $M_t=I$, $D_i=D_t M_i=M_i D_t$, the $M_i$ commute and $M_i^2=M_i$ by (1). Splitting these idempotents gives blocks indexed by nonzero $\ell\in\mathbb F_2^3$, combining equal indices. On each,
$$
M(x)=(1+\ell\cdot x)I,\qquad D(x)=(\ell\cdot x)D_\ell
$$
with $D_\ell$ invertible. Absent blocks have size zero.

On the remaining piece every $T_i$ is nilpotent. All loops $M_i D_j$ on $Y$ commute by (1) and symmetry of positive-index words, including the central loops with index zero on $M$. For positive indices $(M_iD_j)^2=(M_iD_i)(M_jD_j)$, a product of commuting nilpotents. The same argument works on $V$. Sufficiently long paths therefore vanish, since every long even path is a product of loops from a finite commuting nilpotent family. Filter by the sum of images of paths of length at least $k$. Each arrow sends level $k$ into level $k+1$. A homogeneous basis adapted to this filtration makes every arrow strictly upper triangular on the combined space, ordering deeper levels first.

### 2.2 Computing the divided pairing

In the contribution for one $x$, we may replace the original sum by any lifted rank factorization of $M(x)$ using its column and row spaces. Here is the justification, important when terms in a group cancel. All original left and right factors lie in the two kernels of $D(x)$, as do the column and row spaces. Choose lifts of bases of these kernels extended to ambient bases. Lift all factors into the corresponding free submodules. Altering such lifts by multiples of two has zero effect on the divided pairing by the two kernel conditions. Two sums reducing to the same matrix now differ by twice an element of the lifted kernel tensor product, which pairs to zero after division and reduction. This works also for empty groups. Use the original $x$ lifts throughout. Changing the integer lift of the dual has zero total effect by cancellation.

On the nilpotent piece one may choose a strictly upper triangular rank lift. Scan columns in increasing order, keeping independent columns. In the rank decomposition, a column first kept at index $s$ has output only at indices below $s$ in numerical value, and its coefficient row is supported at indices at least $s$. Preserve these zeros on lifting. Both lifted arrows are strictly upper triangular, hence their trace pairing vanishes. The same triangularity eliminates this piece from all the undivided trace equations.

On a regular block lift the incident identity as an identity and lift each $D_i$ there as $\ell_i\widetilde D_\ell$. Write $t_\ell=\mathrm{tr}(D_\ell)$ modulo two. We obtain
$$
\sum_{\ell\perp x}t_\ell\ell=0\quad(x\ne0),\qquad
\langle\Lambda,K_U\rangle=
\sum_{x\ne0}\sum_{\ell\perp x} t_\ell\frac{\mathrm{dot}_{\mathbb Z}(x,\ell)}2\pmod2.
$$
Each line consists of three nonzero points with unique dependence their sum. Every two points share a line, so all seven traces agree. Detection requires all seven to be one. The integer half-dot sum is nine. In particular there are at least seven dimensions on each side, and every $M(x)$ has rank at least three. All seven first factors occur.

If a group has just three terms, its rank is exactly three. Its three incident blocks each have size one and the triangular piece of $M(x)$ is zero. The factors then give dual bases of the incident three-space since their matrix sum is the identity there. For any paired columns $y,z$, singularity requires $\sum_{\ell\perp x} y_\ell z_\ell\ell=0$. The three products are equal and sum to one by duality. Thus all three equal one for every pair, forcing every $y$ to be the all-ones column. This contradicts independence. Each group costs at least four, proving the theorem. The seven-point calculations and all 168 dual bases on a representative line are checked in the verifier.

## 3. The lower bound in unrestricted dimensions

**Connected-span inequality.** For a shortest counterexample with factor dimensions $a,b,c$, put $r=\dim W_X$. Then
$$
 b+c-1\le r\le L-a.
$$
This argument is valid over every prime field. The upper bound uses the $a$ independent rows of the first-factor matrix as relations. Choose $r$ basis products in $W_X$. Each other product is a combination supported on a subset of this basis. The hypergraph of these supports is connected, since otherwise projection onto its direct summands partitions the cancellation.

Start with singleton components. Maintain that the sum of left and right span dimensions within a component of size $s$ is at most $s+1$. When a support merges $k$ components, the partial sum in each touched component has rank $q_i\ge1$ by independence. Factor each partial sum minimally and concatenate these factorizations. If the losses in left and right span dimensions under merging are $u,v$, the concatenated factors have ranks at least $\sum q_i-u$ and $\sum q_i-v$. Indeed the kernel of addition on subspaces has dimension at most the kernel on the full component spaces. The product has rank at least $\sum q_i-u-v$ by the dimension inequality for a composition. It is pure, so $u+v\ge k-1$. This preserves the bound. Finally all factors of products in the span lie in the two basis-factor spans, proving the inequality.

For $L\le12$, Section 2 forces every dimension at least four and the inequality gives $a+b+c\le13$. The two smallest dimensions must both be four. Use those for $Y,Z$. Then $r=7$ or $8$. In particular the bound through ten needs no matrix census.

### 3.1 What is checked in the finite step

For each connected rank-one generated subspace $W\subseteq\mathbb F_2^{4\times4}$ of dimension seven or eight with full factor spans we check **simultaneous** lifting of all its rank-one matrices into a common free rank-$r$ module mod four. This suffices for any number of terms using that space. In fact express the lifted products in the lifted basis. Each row of the original $X$ matrix is a relation mod two. Lift that relation mod four by correcting its basis coefficients, possible because the coefficient matrix has unit basis columns. This gives a zero lift of the entire sum. For repeated products use the same lifts, which is possible because nonzero binary pure factors are unique.

Write $P_i=y_i z_i^t$ for the chosen basis. For each nontrivial support $S$ with $P=\bigoplus_{i\in S}P_i$ pure, let
$$
 k_S=(\sum_{i\in S}\widetilde P_i-\widetilde P)/2\pmod2
$$
using bit lifts. For $P=yz^t$ write $T(P)=y\otimes Z+Y\otimes z$. The exact simultaneous linear system in the common basis corrections $d_i\in T(P_i)$ is
$$
 k_S+\sum_{i\in S}d_i\in W+T(P)\quad\text{for every such }S.
$$
Indeed the right side allows separate changes of coefficients and separate changes to the product factors. Conversely any solution supplies all lifts by first-order expansion. The verifier first tests zero common correction. If that fails it reduces all equations, including those that initially passed, modulo their respective right sides and solves them together over the binary field. The low bit is the augmented constant, so a pivot consisting of that bit alone is exactly inconsistency. The recurrence for $k_S$ adds the bitwise intersection of the previous low bit and the new product to the second bit.

### 3.2 Exhaustion and safe basis choices

For the basis chosen below the hypergraph may use **all** pure products in $W$. Connectivity persists after a basis change to any other pure basis. Indeed if the products partition into independent summands for one such basis, every pure basis selected from them separates along the same summands. In particular the original connected family could not span $W$. No connectivity assumption on the individual lists of basis factors is needed.

Encode a four-vector by an integer from 1 to 15 with basis $1,2,4,8$. Among all pure bases and all changes of left coordinates, minimize the sorted list of left factors lexicographically. The first four successive independent factors in sorted order must be the four coordinate vectors. At each step one can fix the previous span pointwise and send the next independent vector to the least integer outside it. All smaller entries would be fixed. Put one copy of the four coordinate vectors first and sort the remaining multiset.

* The function `first` enumerates these remaining multisets in increasing order. It skips lists already reached from an earlier one by coordinate permutations or exchanging a coordinate vector $p$ with an extra vector $x$ having that bit set. For the exchange apply $y\mapsto y+(y_p)(x+p)$ and place the transformed old basis vector among the extras. These operations preserve equivalence. Removing a fixed multiset of four entries preserves lexicographic comparisons of equal-size sorted lists. Thus no required minimum is skipped.
* For a pure sum on $S$ its left factor is at least the largest left factor on $S$. Otherwise replacing a maximizing term by the sum gives a smaller basis list. For fixed left list minimize the right list in **position order**, allowing changes of right coordinates, permutations within ties and all bases with these left entries. The first new independent right vector at each step must again be the next coordinate vector. Function `echelon` allows every nonzero choice in the preceding span as well. For tied positions $i<j$, the right vectors $a,b$ must satisfy $a<b$ and $a,b<a\mathbin{\mathrm{xor}}b$, since one can exchange them or replace either by the sum without changing the left list.
* For all right lists in parallel, `wh[s]` records whose columns sum to zero on $s$, computed from a kernel basis. The four rows of a sum on $S$ are right-column sums on the four restricted left bit masks. The sum is zero exactly when all four rows vanish, and has rank at most one exactly when all nonzero rows coincide. For the latter test choose a possible first nonzero row, impose zero before and zero or equality after it. Remove zero sums, reject any dependent basis, and read the pure left vector from the nonzero row flags. Propagate reachability from index zero along pure supports for $r-1$ rounds. Each step here is necessary for the minimizing basis. Extra representatives do no harm.

| $r$ | Left lists | Right lists | Surviving pairs | Fixed basis lifts suffice | Require common adjustment |
|---|---:|---:|---:|---:|---:|
| 7 | 27 | 7,870 | 1,090 | 1,073 | 17 |
| 8 | 63 | 122,861 | 37,723 | 35,752 | 1,971 |

Each surviving pair contributes one test, so an isomorphism class can contribute several times. Every system is consistent. This proves universal binary vanishing through length 12. The finite argument does not extend that conclusion to odd characteristics.

## 4. Global separation at the same length

**Theorem.** Fix $p,L$. The following statements are equivalent.

1. Some three-factor shape admits a nonzero carry at length $L$.
2. In shape $L\times L\times L$ there is a tensor in $\mathcal W_L\setminus\mathcal D_L$.
3. The unions differ in some shape.

Only the first implication needs construction, since triviality of every class implies fiberwise equality. We give a more precise criterion along the way.

### 4.1 Saturation

Arrange that every term has nonzero factors. Delete zero products. To restore length split a term $(x,y,z)$ into $(x+e,y,z),(-e,y,z)$ with a fresh direction $e$. Under projection the added zero product contributes only first-mode variations already present at the old term. Thus the projected tangent is the old tangent, and a zero class upstairs would contradict detection downstairs.

In factor-span coordinates, the rows of the first factor matrix are in the kernel of the matrix with columns $y_i\otimes z_i$. Extend them to a basis of that kernel by adding new first coordinates. Repeat as needed in the three modes. Cancellation persists and projection to the old coordinates preserves detection. Each strict step increases a dimension, each bounded by $L$, so at termination
$$
 a+\dim W_X=b+\dim W_Y=c+\dim W_Z=L. \tag{2}
$$
In fact a mode already filled stays filled, since projection shows its opposite pair rank cannot decrease. Call such a tuple saturated.

### 4.2 Forcing the pair spaces by slices

Take $A=X\oplus X'$, $B=Y\oplus Y'$, $C=Z\oplus Z'$ each of dimension $L$. For each primed space choose a basis and match it bijectively with a basis of the opposite pair space. Form the sum $H$ of the three resulting tensors, for example the first part is $\sum_j e'_j\otimes w_j$ with $w_j$ the basis of $W_X$. Thus $H\in J_U$. Put $E(Q)=H+Q$ for any core $Q\in X\otimes Y\otimes Z$.

The first slice map of $E(Q)$ sends $(X')^*$ bijectively onto $W_X$. A functional nonzero on $X$ gives nonzero blocks in **both** $Y'\otimes Z$ and $Y\otimes Z'$. Indeed the $X$ support of each of $W_Y,W_Z$ is all of $X$, since the original products are nonzero. The $Y'\otimes Z'$ corner is zero. Such a matrix has rank at least two, by a two-by-two minor using the two nonzero blocks. This proves full first flattening rank $L$ and shows every pure slice lies in $W_X$. The other modes satisfy the same conclusions.

Suppose any length-$L$ tuple $V$ represents this tensor in either model. Denote its spans and pair spaces by subscripts $V$. The carry representative may be chosen inside its core by lifting inclusions. Its first slice space lies in the sum of $W_{X,V}$ and at most $a_V$ additional matrices, since all other terms are supported on $X_V$ in the first mode. Therefore
$$
 L\le\dim W_{X,V}+a_V\le L.
$$
The last inequality uses just cancellation. Equality forces $W_{X,V}$ into the slice space. Its pure generators must consequently lie in $W_X$. Repeat cyclically. A term with two zero factors would contribute neither carry nor tangent and could be deleted, contradicting full rank by the same bound at length $L-1$. Thus every nonzero factor occurs in some nonzero pair, so $X_V\subseteq X$ and likewise for the other modes. By (2) the span and pair-space inclusions must all be equalities.

In particular $J_V=J_U$. Write $J^0$ for the tangent in the original core, the intersection of $J_U$ with that core by projection. We have the exact tests
$$
\begin{aligned}
 E(Q)\in\mathcal D_L &\iff Q\in J^0,\\
 E(Q)\in\mathcal W_L &\iff [Q]\in\{[K_V]: V\text{ cancels at length }L
 \text{ in the core with the same three pair spaces}\}.
\end{aligned}
$$
Sufficiency holds since all those tuples supply the same tangent, including $H$. Take $Q=K_U$ for the claimed separation. The conclusion persists in larger ambient dimensions by projection. For fixed small dimensions there need be no separation. For example the original binary Fano core has ordinary rank ceiling 21, so both unions there are full at 28. The theorem also applies to the all-prime examples of the input report, at their respective lengths.

### 4.3 Two explicit opposite witnesses

All vector and tensor bits below are in increasing coordinate order, starting at bit zero, with the last tensor index varying fastest. The construction specifies the tensors without a large coordinate list.

1. List $x=1,\ldots,7$ as binary triples. For each $x$, let $I_x$ consist of the seven-space coordinate vectors $e_j$ with $1\le j\le7$ and $x\cdot j=0$, in increasing order of $j$. Let $m=\sum_{e\in I_x}e$. Output $(x,m,m)$ followed by $(x,e,m+e)$ for $e\in I_x$. These are the 28 input Fano terms. Each group leaves the diagonal on its line and each column sums to zero. The form $\Lambda(x,y,z)=\sum_j(j\cdot x)y_jz_j$ is singular at all terms by incidence, line dependence and disjoint filler supports. The divided pairing is nine modulo two. The small tangent has rank 146 of 147. This attains the minimum in Section 2.
2. Extend the seven $Y$ rows to a basis of the kernel of the $XZ$ columns. For reproducibility scan columns in order, reducing by previously stored highest-bit pivots and tracking the subsets used. On reduction to zero append the resulting relation if independent of the rows already retained. This gives a $3,14,7$ tuple $U$ with pair ranks $25,14,21$ respectively. The dual ignores the added coordinates. With bit lifts $K_U$ has weight 145 and the core tangent rank is 293 of 294.
3. Use the first coordinates of three 28-spaces as the core. Use the residual nonzero pivots in insertion order from the same elimination on each pair list as the $w_j$ in Section 4.2. Match to the remaining coordinate vectors in increasing order. Then $H+K_U$ of weight **541** is Witt-only, while $H$ of weight **396** is degree-one-only.

For the last claim we prove uniqueness up to term permutation. In every competing cancelling tuple with the same pair spaces and spans, the $X$ row code is the **whole** relation space of $YZ$, and cyclically by (2). Its minimum nonzero weight is at least six, since contraction of $W_Y$ by any nonzero first functional has dimension at least six in $Z$. Likewise the $Z$ row code has minimum weight at least two by contracting $W_Y$ into $X$. These dimensions are checked over all 7 and 127 choices. Thus there are no zero or repeated $YZ$ columns (which would give relations of weight one or two), and no zero $XY$ columns. All factors are nonzero.

The verifier intersects $W_X$ with $Y\otimes z$ for every nonzero $z$ by solving binary linear systems, finding **29** nonzero pure products in total. Testing all seven nonzero $x$ against the other two pair spaces leaves exactly the 28 distinct triples in $U$. Distinct $YZ$ columns now force every one of them to occur. The attainable Witt classes in the displayed test therefore form the singleton $\{[K_U]\}$, which excludes zero. This proves incomparability. The verifier constructs both tensors and rebuilds the Witt lift using the pivot combinations as first-order changes. It checks the slice blocks and ranks on $H+K_U$. Removing the core leaves the cross blocks, zero corner and primed slices unchanged, so the same rank argument applies to $H$.

## 5. Seven-label extension of the four-anchor projector test

**Finite theorem.** The exact six-label laws of the source, including the optional marked perturbation, have consistent positive extensions through seven labels for which all four-anchor projector blocks with arbitrary label and attachment-type coefficients are positive semidefinite. The extension also satisfies the conditional cubic identity compressed to five anchors. Hence the six-label Outcome II example survives this strengthened test.

### 5.1 Determining the new moments

Use $S$ with zero diagonal and signs off diagonal on 75 labels. Reduce edge powers by parity. Odd-degree vertices give moment zero. On Eulerian graphs use the source table $M$ on at most six vertices of positive degree, keyed by sorted positive degrees and triangle count. For the marked version add $1/10^6$ to each 4-regular graph on exactly the distinguished six vertices, even when the graph is viewed on a larger set. Keep these numbers unchanged. On seven active vertices use the same key convention as an ansatz, permitting coincident values for nonisomorphic graphs.

Here is an exact rule for the new coefficients. Put
$$
 f(S)=S^3-14S^2-38S+763I.
$$
On five anchors take all 64 Eulerian graphs $G$, obtained by arbitrary edges away from vertex zero and the unique completion to even degrees. For $j=0,\ldots,4$ impose
$$
 E[\chi_G\,s_{0j} f(S)_{0j}]=0,
$$
where $\chi_G$ is the edge product and the multiplier $s_{00}$ in this formula alone means 1. This spans the conditional identities because the multiplier makes the off-diagonal entry switching invariant and the characters span all functions of the switched anchor event. Permutations give all starting vertices. Any term using a sixth label has an outside vertex of degree at most two, so the marked correction is absent.

Expand the paths, toggling edges of the initial graph with the multiplier included. A loop gives zero. Each fresh outside label has 70 choices, two distinct ones have $70\cdot69$. Only a length-three path with two fresh labels can require a new value. Thus each equation either is already determined or sets a single key to minus the old contribution divided by 4830. The verifier checks every determined equality and all agreements between repeated prescriptions. This specifies 15 keys. For precision the resulting table is

| Degrees | Triangles | Moment |
|---|---:|---:|
| 2222222 | 0 | 152968589/1984829850000 |
| 2222222 | 1 | −106983881/192969568750 |
| 2222224 | 0 | 59766413/496207462500 |
| 2222224 | 1 | −991710031/9262539300000 |
| 2222226 | 3 | 5115289223/27787617900000 |
| 2222244 | 0 | 460387553/5557523580000 |
| 2222244 | 1 | 86183497/2315634825000 |
| 2222244 | 2 | 184119007/3969659700000 |
| 2222244 | 3 | 1494409451/9262539300000 |
| 2222246 | 4 | −3017873041/27787617900000 |
| 2222444 | 3 | −1694460283/83362853700000 |
| 2222444 | 4 | −8285437847/83362853700000 |
| 2224444 | 5 | 110302789/5210178356250 |
| 2244444 | 7 | −257936699/27787617900000 |
| 2244446 | 11 | 19/4025000 |

Additionally give the complete graph $K_7$ moment $-1/1000$. All other new keys are zero. This last free choice changes the Walsh masses without entering the cubic or the new projector calculation, since a path through an additional vertex uses it only twice.

Switch the first label positive. Each free edge monomial has exactly one Eulerian completion by edges to the first label. Inverting the $2^{15}$ characters on seven labels gives total mass one and respective minima
$$
 \frac{16165909}{867185393664000},\qquad
 \frac{1656287497}{86718539366400000}
$$
for ordinary and marked laws. Uniform independent vertex switches restore the unswitched laws. Fourier coefficients depend only on the active graph and the specified marking, so every deletion is consistent, including deletion of a marked vertex. The code also sums over final-label extensions directly. Every local $7I+S$ is positive definite by strict diagonal dominance. All earlier checks using only the original marginals persist.

### 5.2 Projector computation and exact ranks

Fix one of the eight switched four-anchor patterns. Each outside label has eight possible attachment types, with first sign positive. For a fixed switched pattern $D$ on $h$ labels write $w(D)$ for its joint mass and $D+u$ for adjoining one attachment vector. Use the unnormalized moment triple
$$
 \left(w(D)\delta_{ij},\ w(D)D_{ij},\
 w(D)(D^2)_{ij}+(75-h)\sum_u w(D+u)u_i u_j\right).
$$
This counts the intermediate label in $S^2$. The added label has degree at most two in that summand, so it cannot complete the marked graph. Thus the multiplicity $75-h$ applies even with marking. For two outside labels the last term uses seven labels. For instance the event on the first six can carry characters touching both outside vertices and all four anchors, to which the fresh two-edge path adds the seventh vertex.

Use these triples for anchor-anchor $J$, anchor-type $K$, same-label $U$ (diagonal in type) and distinct-label $V$ (sum both mutual signs). Only if the anchors are all marked is there a distinguished outside pair with a different block $C$. Indeed any other way of completing the marked support would need the additional intermediate label. The code checks $C\ne V$ for every pattern.

For ordinary contrasts use $U-V$. The ordinary constant sector is
$$
 \begin{pmatrix}J&71K\\71K^t&71(U+70V)\end{pmatrix}.
$$
For a distinguished pair add its contrast $U-C$, keep $U-V$ for the remaining 69 labels, and use the constant sector
$$
 \begin{pmatrix}
 J&2K&69K\\
 2K^t&2(U+C)&138V\\
 69K^t&138V&69(U+68V)
 \end{pmatrix}.
$$
This is the decomposition of all label coefficients into their group means and zero-sum parts, componentwise for each attachment type.

For each resulting triple $(I_*,S_*,T_*)$ form
$$
 P=(T_*-21S_*+109I_*)/305,\quad
 A=I_*-P,\quad B=2S_*-21I_*+35P.
$$
Test $P$ and $R=\left(\begin{smallmatrix}A&B\\ B&5A\end{smallmatrix}\right)$. Rescale the second coordinates by $1/\sqrt5$ and take sums and differences to recover both conjugate projectors up to positive factors. Clearing denominators and eliminating with positive row scalings gives the following results in **each** of the eight patterns.

| Sector | $P$ rank / size | $R$ rank / size |
|---|---:|---:|
| Ordinary contrast | 8/8 | 16/16 |
| Ordinary constant with anchors | 8/12 | 16/24 |
| Pair contrast | 8/8 | 16/16 |
| Two groups with anchors | 16/20 | 32/40 |

All nonzero pivots are positive. A zero pivot is allowed only for a zero residual row. The integer elimination maintains a positive row scaling of the symmetric Schur complement, so the signs and zero-row test are exact.

Finally $E\operatorname{tr} S^3=75\cdot74\cdot73\cdot273/5402=20475$. A single sign matrix would have trace $405150-12T^-$ for an integer number $T^-$ of negative triangles. The residues modulo four are 3 and 2. Thus the strengthened relaxation still admits a trace impossible for a single matrix. No global law, higher-order feasibility or geometric realization is claimed.

## 6. Reproduction and remaining boundary

Run from this directory with Python 3.10 or later.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_astra96_frontier.py
python3 -I -O -B verify_astra96_frontier.py
python3 -I -B -W error verify_astra96_frontier.py
```

The verifier uses integer bitsets and rational arithmetic. It checks the finite steps, including the lift systems, the full global targets and all switched patterns. The general structural implications are proved above. The unrestricted binary upper bound remains the original witness. Exploratory searches did not produce a shorter one and play no role in any exclusion. By Section 4 the open minimum also equals the first length at which a global difference is possible when the shape is allowed to vary.
