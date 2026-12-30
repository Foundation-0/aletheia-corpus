# Door 14 · Split \(G_2\) legs and finite three-form tomography

| Question | Exact result |
|---|---|
| Split three-form | \(123+2(567)+145+246+347\) in the stated Witt order. The Gram determinant is \(1\) and inertia is \((3,4)\). |
| Rational stabilizer | The scalar-fixing split-octonion action agrees with the three-form stabilizer on \(\mathrm{GL}_7(\mathbb Q)\). Every preserver has \(d^9=1,\ d=1,\ P^\top JP=J\). |
| Diagonal classification | Exactly \(T(a,b)\) for nonzero rational \(a,b\). Strict exponent lattice \(\mathbb Z^2\), with 7 standard weights, 14 adjoint weights and Weyl group of order 12. |
| Compact support in the fixed apartment | Equivalent to zero total type for ordered nonzero legs with the band map. All seven coordinate sums vanish. |
| Five additional independent equations beyond \(\mathrm{SL}_7\) | **Refuted.** Five independent equations in \(\mathbb Z^7\) give **four** more after trace zero. |
| Signed \(\mathrm{SO}(7)\) | \(322\,560\) matrices, \(1\,344\) stabilizers, **240** forms with the identical Gram matrix \(I_7\). |
| Signed \(O(7)\) | \(645\,120\) matrices, same stabilizer, **480** forms. The other 240 have Gram matrix \(-I_7\) in the fixed orientation. |
| Minimum fixed basis queries | **15**, attained by an explicit ternary code. A counting bound proves optimality. |
| Door 7 link | An exact observation diagram for all integral \(2\times2\) matrices. Its lift uses the kernel count. |
| Verification | 235 named theorems on Lean 4.33.1 and 4.36.0. Both fresh replays returned 0. Exact oracle R4 3/3. |

The partial-falsification label records the independent constraint count. All five original blade equations remain valid. The strict split torus, both orbit counts, and the reconstruction theorem pass. All coordinates in this report are **one-based**. The [standalone Lean source](SplitG2TorusShtukaTomography.lean) and [independent oracle](verify_door14_split_g2_tomography.py) use \(0,\ldots,6\). The Lean namespace is `Door14`.

## 1. Which form is recovered from the Witt model?

Write \(ijk=\theta^i\wedge\theta^j\wedge\theta^k\) in the coframe dual to \(e_1,e_2,e_3,e_0,f_1,f_2,f_3\). The middle vector \(e_0\) occupies slot **4**. Use volume \(\theta^{1234567}\) and set
\[
\varphi_s=123+2(567)+145+246+347,\qquad
6 B_\psi(x,y)\,\mathrm{vol}=(\iota_x\psi)\wedge(\iota_y\psi)\wedge\psi.
\]
The ordered deletion calculation counts both orders in each contraction pair, so the Lean raw wedge is divided by \(24\). The oracle instead orders each pair and divides by \(6\). Both give
\[
J=\begin{pmatrix}0&0&I_3\\0&-1&0\\I_3&0&0\end{pmatrix},\qquad
g(x,y)=x^\top Jy.
\]
`Split.iw_table` certifies 49 raw entries and `Split.Hitchin_split` extends them to arbitrary vectors. `symm`, `involution` and `nondegenerate` verify symmetry and trivial radical. `det_J` uses a sparse Laplace expansion proved equal to the alternating determinant. `signature` proves a bijective rational change of basis with columns \(e_i+f_i,e_0,e_i-f_i\), grouped in that order. The resulting diagonal is \((2,2,2,-1,-2,-2,-2)\).

### Composition algebra and stabilizer

The explicit cross product in `Split.cross` satisfies
\[
g(x\times y,z)=\varphi_s(x,y,z),\qquad
g(x\times y,x\times y)=g(x,x)g(y,y)-g(x,y)^2.
\]
On \(\mathbb Q\oplus\mathbb Q^7\) use
\[
(r,x)(s,y)=(rs-g(x,y),\,ry+sx+x\times y),\qquad N(r,x)=r^2+g(x,x).
\]
`unit_laws`, `composition` and `isotropic` give the two-sided unit, norm multiplicativity and a nonzero isotropic element \((0,e_1)\). This supplies the split composition algebra directly. `extends_iff` characterizes multiplicativity of \((r,x)\mapsto(r,Px)\) by preservation of the pairing and cross product. `stabilizer_iff` identifies that group with the three-form stabilizer for surjective \(P\), hence on \(\mathrm{GL}_7\). This is the split-octonion realization of \(G_2\).

The alternating top-degree argument adapted from Door 9 proves for every rational matrix
\[
B_{P^*\varphi_s}(x,y)=d B_{\varphi_s}(Px,Py),\qquad d=\det P.
\]
With strict preservation, taking determinants gives \(1=d^7d^2\). `Split.det_ninth`, `ninth_one` and `G2_subset_SO` prove the ninth-power equation, rational uniqueness by two applications of the cube-root lemma, and the exact matrix identity. The inclusion needs no prior inverse.

### Diagonal equations and ranks

The five nonzero blades force
\[
d_1d_2d_3=d_5d_6d_7=d_1d_4d_5=d_2d_4d_6=d_3d_4d_7=1.
\]
Multiplying the last three gives \(d_4^3=1\). The rational conclusion \(d_4=1\) leaves precisely
\[
T(a,b)=\operatorname{diag}(a,b,(ab)^{-1},1,a^{-1},b^{-1},ab).
\]
`Split.diagonal` and `torus_iff` prove both directions, deriving nonvanishing. For \(D_u(t)=\operatorname{diag}(t^{u_i})\), `cocharacter_group` checks multiplication. `cocharacter_iff` tests preservation for **every** \(t\in\mathbb Q^\times\), using \(2^k=1\Rightarrow k=0\) for necessity. The strict condition sets the five blade exponent sums to zero. `rank_two`, `strict_lift`, `lift_plus` and `coordinates` give inverse additive coordinates
\[
(m,n)\mapsto(m,n,-m-n,0,-m,-n,m+n),\qquad u\mapsto(u_1,u_2).
\]
The Lean lattice consists of diagonal monomial cocharacters. For the usual algebraic interpretation, a coordinate of a morphism from the multiplicative group to itself is a unit in \(\mathbb Q[t,t^{-1}]\). The difference of its highest and lowest exponents adds under multiplication, so a unit has width zero. Its value at 1 fixes its coefficient at 1. This last Laurent-polynomial identification is the external interpretation of the exponent model. Door 9's compact Fano basis has a different support whose incidence matrix has rank seven, as the oracle checks.

Let \(s=\sum_j u_j\). `trace_and_four` identifies exactly the same integer lattice by
\[
s=0,\quad u_4=0,\quad u_1+u_2+u_3=0,\quad u_1+u_5=0,\quad u_2+u_6=0.
\]
`onto_constraints` gives a preimage of every right-hand side \((s,a,b,c,d)\), namely \((0,0,b,a,c,d,s-b-a-c-d)\). Thus even integrally these five equations have independent outputs. Among the original five blade rows the trace equals the first two sums plus \(u_4\), where \(3u_4\) is the sum of the final three rows minus the first two. Each blade test has content on the trace-zero hyperplane, but only four additional constraints can be independent there.

### Weights and Weyl group

In character coordinates \(A=(1,0), B=(0,1), C=(-1,-1)\), the standard ordered weights are
\[
(A,B,C,0,-A,-B,-C).
\]
The first variation on the 35 increasing triples is
\[
\varphi_s(Xe_i,e_j,e_k)+\varphi_s(e_i,Xe_j,e_k)+\varphi_s(e_i,e_j,Xe_k)=0.
\]
`Split.build` displays the entire solution matrix with 14 free rational entries. `build_lie`, `lie_build`, `read_build` and `lie_linear` prove linear parametrization and both inverse identities. The two diagonal directions are the Cartan space. `root_spaces`, `eigen` and `adjoint` verify the nonzero entries of each unit direction have the specified row-minus-column weight and transform by that character. The weight multiset is
\[
0,0,\quad \pm A,\pm B,\pm C,\quad
\pm(1,-1),\pm(2,1),\pm(1,2).
\]
The root metric is \(\left(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\right)\). The short and long squared lengths are 2 and 6. For simple roots \(a=A,b=B-A\), the convention \(2(\alpha_i,\alpha_j)/(\alpha_j,\alpha_j)\) gives
\[
\begin{pmatrix}2&-1\\-3&2\end{pmatrix}.
\]
The reflections are \(S(x,y)=(y-x,y)\) and \(H(x,y)=(y,x)\). With \(R=SH\), \(R^6=1\) and \(SRS=R^5\). `simple`, `cartan_matrix`, `root_system`, `dihedral`, `left_step`, `weyl_normal`, `generated` and `weyl_twelve` give the two root orbits and the twelve distinct attainable word actions \(R^iS^\epsilon\) for \(0\le i<6\). Here \(D_6\) denotes the symmetry group of the hexagon.

## 2. Leg modifications and the Door 10B comparison

### Objects and classification

Fix the displayed Witt basis throughout. A vertex \(p\in\mathbb Z^2\) denotes the decreasing jet filtration
\[
F_p^n=\left\{v:\mathbb Z\to\mathbb Q^7\ \middle|\ v_k(j)=0
               \text{ whenever } k<n+\langle w_j,p\rangle\right\}.
\]
Every member has a lower bound on its nonzero degrees. `Legs.threshold` reads each threshold using a single coordinate monomial, and `faithful` recovers the vertex. Thus vertex-valued maps encode filtration-valued maps faithfully. The based vertex is zero. Relative position from \(p\) to \(q\) is the **signed** difference \(q-p\). `compatible` proves the coordinate difference formula and strict three-form conditions on both the vertex and the difference. `Split.cocharacter_iff` converts the exponent tests to three-form invariance.

`Legs.Scale` abstracts the ordered dilation properties used in the proof. It has a neutral stride, points on either side, increasing positive steps, monotonicity in the point, arbitrarily small displacements and cofinal iteration of each positive step. On positive reals use \(o=1,\ \mathrm{step}_t(x)=tx\). In log coordinates use \(o=0,\ \mathrm{step}_t(x)=x+t\). Lean proves the theorem parametrically and constructs the latter instance over `Rat`, including cofinality. The real interpretation uses the usual Archimedean property of the reals externally. No real-number library is imported.

For a dense set of allowed strides \(\mathcal T\), let \(l=((a_i,\lambda_i))\) be ordered strictly by cut, with all types nonzero. `Legs.ShtukaCondition` requires that order, local left constancy, support in a bounded interval, and the following law for all sufficiently small positive allowed strides. At most one cut lies in \([x,\mathrm{step}_t(x))\) and
\[
T(\mathrm{step}_t(x))-T(x)
   =\sum_{x\le a_i<\mathrm{step}_t(x)}\lambda_i.
\]
Density is the explicit `hd` argument of the classification and balance theorems. It suffices for any dense subgroup. The half-open interval is the Door 10B convention. The value at a cut is its left value.

`Legs.classification` proves
\[
\text{ShtukaCondition}\quad\Longleftrightarrow\quad
\text{ordered nonzero legs},\quad\sum_i\lambda_i=0,\quad
T(x)=\sum_{a_i<x}\lambda_i .
\]
Here the right side is a conjunction. For the forward implication subtract \(T\) from the displayed band sum. `jump` makes the difference invariant under one sufficiently small allowed stride. Iterate into the upper exterior ray. The difference there equals the total type. On the lower exterior ray it is zero. This proves both balance and uniqueness. Conversely `bounds`, `left_band`, `separate` and `jump` verify every axiom. `balance` also proves \(\sum_i\langle w_j,\lambda_i\rangle=0\) for all seven \(j\). The five ambient equations above are constraints on **each leg**. The closed-chain balance law itself has two independent coordinates.

### Examples and the role of Weyl symmetry

* `Split.separation` uses \(u=(1,-1,0,0,0,0,0)\). It has zero trace. At \(t=2\), the \(145\) coefficient doubles, so preservation fails. Pairing this type with its opposite also gives a balanced trace-zero path that fails at each leg.
* `Legs.triangle_shtuka` takes \((1,0),(0,1),(-1,-1)\). The successive vertices are \(0,(1,0),(1,1),0\). `example_three` realizes it at log cuts \(0,1,2\). The same theorem applies to any three strictly ordered cuts on any admissible scale.
* The short **characters** \(A,B,C\) live in the dual lattice to the leg types. Their coroots under the stated inner product are \((2,-1),(-1,2),(-1,-1)\). `Legs.short_triangle` separately verifies this triangle at the same log cuts and proves rational three-form invariance for every leg. The two short roots in the triangle are independent, and they differ from the short/long simple-root pair used in the Cartan calculation.

`independent` and `order_only` establish independence of \(\mathcal T\) and transport under moving ordered cuts with the same type list. Since the solution for prescribed signed types is unique whenever it exists, inverse transport follows by the same result with the lists exchanged. There is no extra cut parameter or Weyl choice inside this fixed apartment.

The dual short reflection sends \((m,n)\) to \((-m,m+n)\). `dual` and `simultaneous` check the pairing and additivity. `local_representatives` starts with \((1,0),(-1,0)\) and changes only the first representative by that reflection. The new sum is \((-2,1)\). Consequently raw vector balance depends on a common choice of apartment and representatives. No such vector sum is intrinsic to independent Weyl orbits. This suite concerns framed diagonal modifications. It makes no classification claim for arbitrary \(G_2\) bundles, affine Grassmannian modifications or varying flags.

## 3. Compact three-form tomography

Return to Door 9's oriented form
\[
\varphi=123+145+167+246-257-347-356.
\]
`Hitchin_Fano` gives \(B_\varphi=I_7\). A signed frame sends basis vector \(e_i\) to \(\sigma_i e_{\pi(i)}\), with pullback action. `Orbit.column`, `product`, `orientation`, `orthogonal`, `faithful` and `ask_eq` link the finite encoding to actual rational matrices, the alternating determinant and basis evaluations. Hence
\[
B_{P^*\varphi}=(\det P)I_7 .
\]
The ordinary matrix Gram \(P^\top P\) remains \(I_7\) in both sectors. The fixed-volume cubic construction changes sign under a reversal.

### Exhaustion of the signed group

1. `lifts_check` checks 168 distinct underlying permutations with explicit stabilizing signs. `flips_check` checks eight diagonal sign choices. `stabilize` extends verification on the 35 increasing triples to equality as rational trilinear maps. `stab_count` proves their product has \(168\cdot8=1\,344\) distinct elements.
2. `reps_check` validates 240 signed frames of determinant \(+1\). Their distinct query signatures imply distinct pullbacks. Products of stabilizers with these representatives give \(322\,560\) distinct positive frames by `positive_count`. Right composition by one fixed reflection is an involution reversing determinant.
3. `pool_length` and `pool_covers` bound the number of possible frames by successively choosing a sign and an unused coordinate. The recurrence \(c_0=1,\ c_{k+1}=2(k+1)c_k\) gives \(645\,120\). `saturation`, `full_count` and `exhaustive` prove coverage. `proper`, `stab_exact`, `signed_matrices` and `diagonal_eight` identify exactly the positive sector, stabilizer and diagonal subgroup. This avoids assuming the order of a Fano automorphism group.
4. `so_orbit`, `so_count`, `o_orbit` and `o_count` give duplicate-free lists with membership equivalences for the **forms**. `blind` proves equality of the entire recovered bilinear functional for all 240 positive images. Every corresponding determinant is \(+1\). The 480-element signed orthogonal orbit consists of two disjoint sectors. These counts describe the signed-permutation part of the homogeneous space.

### An optimal fixed query set

Evaluate \(\psi(e_i,e_j,e_k)\) at the following one-based triples, in this order.

```text
123 124 125 127 134
135 137 145 147 237
247 267 347 367 467
```

`Orbit.measure_iff` and `tomography` identify the integer signatures with the rational measurement problem. `distinguish_check` proves uniqueness via ternary encoding. Given the 15 answers, choose the unique representative with that signature and pull back \(\varphi\). Every word has three nonzero entries. The exact oracle checks that each support meets the query set in three lines. Their positions identify the support and their signs distinguish its eight possibilities.

For optimality, the certificate groups the 240 candidates into 30 blocks of eight, each with one underlying permutation. A query outside a block's support is zero there. Within the support there are at most two possible signs. If \(r_b\) queries meet block \(b\), at most \(2^{r_b}\) words are possible on it. Thus \(r_b\ge3\). `incidence_check` bounds the number of blocks touched by any ordered basis triple by six. For \(q\) queries,
\[
90=30\cdot3\le\sum_b r_b\le 6q .
\]
`words_cover`, `words_length`, `lower_per_block`, `lower_cost`, `upper_cost` and `minimal` prove the bound including repeated indices and repeated tests. The minimum refers to a fixed set of coordinate triples. Adaptive decision trees and evaluations at arbitrary rational vectors are different problems.

### The exact Door 7 observation diagram

Reimplementing only the bounded definitions of `GramControl.lean`, let \(O(M)=(a^2+c^2,ab+cd,b^2+d^2,ad-bc)\) and \(K(M)=|\ker(M\bmod 5)|\). `Bridge.ranks` proves the only counts are \(1,5,25\) by reducing all entries modulo five. Define \(F(M)\) by these three cases.

| \(K(M)\) | Signed frame used to pull back \(\varphi\) | \(F(M)_{145}\) |
|---:|---|---:|
| 25 | Identity | \(+1\) |
| 5 | Flip signs 1 and 2 | \(-1\) |
| 1 | Swap 2 and 4, negate 1 | \(0\) |

`Bridge.lands` and `diagram` prove for every integral \(M\)
\[
F(M)\in\mathrm{SO}(7)_{\rm signed}\cdot\varphi,\qquad
 B_{F(M)}=\mathrm{forget}(O(M)),\qquad \mathrm{read}(F(M))=K(M).
\]
Here `forget` is constant at the Euclidean pairing and `read` decodes the last column. For \(5I_2\) and \(\left(\begin{smallmatrix}3&-4\\4&3\end{smallmatrix}\right)\) the common observation is \((25,0,25,25)\), with kernel counts 25 and 5. `gram_witness`, `no_factor` and `no_reconstruction` transport the obstruction. This is a typed reduction of observation problems. It discards the Gram data and **uses** the kernel count to pick a form. It supplies neither a natural group homomorphism nor a way to extract the missing count from Gram data alone.

## 4. Kernel audit and reproduction

[VERIFICATION.txt](VERIFICATION.txt) contains the complete 235-row dependency inventory, toolchain commits, compiler and replay return codes, three oracle hashes and exact stdout. The source imports only `Init`, disables implicit variable creation and uses kernel reduction for finite certificates. It contains no proof holes, custom axioms or native decision calls.

| Exact dependency set | Lean 4.33.1 | Lean 4.36.0 |
|---|---:|---:|
| None | 4 | 4 |
| `propext` | 17 | 13 |
| `propext`, `Quot.sound` | 21 | 16 |
| `propext`, `Classical.choice`, `Quot.sound` | 193 | 202 |
| Total named theorems | **235** | **235** |

The four axiom-free theorems on both versions are `Split.weyl_twelve`, `Legs.local_representatives`, `Orbit.valid_comp` and `Bridge.gram_witness`. The inventory covers 65 shared or compact-form results, 66 split results, 24 leg results, 74 orbit results and six bridge results. The formal code uses no Python output at run time.

The independent oracle uses integers and `fractions.Fraction`. It computes pullbacks by minors, recovers both metrics by wedge shuffles, checks covariance on invertible and singular rational examples, performs row reduction on the 35-by-49 tangent matrix, checks root actions and samples leg laws. It exhausts all \(7!\cdot2^7\) signed frames, recomputes metrics from each of the 480 distinct tensors and checks the incidence lower bound and the separating code. It also verifies the mod-five range on all 625 residue matrices. The finite examples supplement the universal Lean results.

From this directory run [check_door14.sh](check_door14.sh) with the two named elan toolchains installed under `$HOME/.elan/toolchains`, then check the [manifest](SHA256SUMS).

```sh
./check_door14.sh
sha256sum -c SHA256SUMS
```

The script builds each version in its own directory under this folder with `-DwarningAsError=true`, invokes the matching `leanchecker --fresh`, validates all printed dependencies, rejects bare Python assertions and floating literals, and compares raw stdout from `-I -B`, `-I -O -B` and `-I -B -W error`. All three runs returned identical bytes with stdout SHA-256 `924c6ee49d83b62fa1cfa00d159d40c91db1f80e52dd57b537de2a48aef78fa1`. The manifest covers the source, oracle, script, audit and this report. It excludes the running session log and the manifest itself.

### Grounding and scope

The alternating determinant, compact form and wedge argument adapt bounded portions of [Door 9's Lean file](../door9_logdet_g2_unification/LogDetG2ConeUnification.lean), following [its report](../door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md). The classification uses the ordered-cut and left-value conventions of the [Door 10B report](../door10b_classification_ext_lean/DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_REPORT.md). The bridge reimplements the Gram observation and kernel count from [Door 7](../door7_cross_repo_convergence/checks/GramControl.lean). None of these files is imported or modified. The result makes no historical priority claim.

# VERDICT: DOOR14_PARTIAL_FALSIFICATION
