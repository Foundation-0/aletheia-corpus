# Door 10B — Classification, trace duality and extension data

**Both Lean 4.33.1 and Lean 4.36.0 accepted all 125 named theorems.** The source imports only `Init`, disables automatic implicit variables and compiles with warnings treated as errors. Each compiler reports seven theorems free of axioms. The union of dependencies is exactly `propext`, `Classical.choice` and `Quot.sound`. There are zero proof holes and zero custom axioms. All three exact-rational oracle runs returned identical bytes.

The mathematical starting points are Chapters 3, 4 and 6 of the Door 5 forward theory and the accompanying Lean target statements. The standalone declarations live in `Door10B`. The theorem names below are relative to that namespace.

## 1. Classification

### Scale, modifications and chains

`OrderedScale` is a densely ordered, Archimedean multiplicative abelian group, written entirely in positive coordinates. The file constructs its instance on `Qpos`, the strictly positive elements of Lean's rational field. For \(t>1\) the proof of cofinality uses
\[
 x t^n\ \geq\ x+n x(t-1).
\]
This assumption matters. In a non-Archimedean group, iterating a small dilation need never leave a proper convex subgroup. On the other hand, connectedness of intervals would exclude the rational example.

A leg is a pair of a cut and a modification type. A finite ordered list stores the cuts and types together. `Geometry` specifies the base filtration, zero type and relative position with \(\operatorname{pos}(p,q)=0\iff p=q\). The modification law uses \(x=\mu/t\) and \(y=xt\). Cancellation and strict order preservation give
\[
 a<\mu\le ta \quad\Longleftrightarrow\quad x\le a<y.
\]
An upper bound \(e>1\) on the dilation plays the role of \(1+\varepsilon\). Compact support means vanishing outside some closed bounded interval, as in the target statement. This definition does not require rational closed intervals to be topologically compact.

`Path` starts at a specified vertex, consumes one successor per type, checks every relative position and ends at the base. `Chain` supplies the base as the initial vertex and identifies the entire map with the evaluation of that list by `band`. Evaluation advances only past cuts strictly less than the argument. Thus a cut itself takes the value on its left.

### Why the forward implication works on rational bands

Fix \(x\le y\) with no cut in \([x,y)\). Choose \(w<x\) so that \((w,x]\) has constant value and has no cut strictly below \(x\). Finiteness of the list gives the latter restriction. Density supplies a single subgroup element \(1<t<\min(e,x/w)\). Descend from \(y\) by division by \(t\). Archimedean cofinality bounds the number of steps. Each step stays above \(x\) or lands in \((w,x]\), and crosses no cut. The off-window law transports the value, and left constancy finishes the last step. This is `constant_on_bands`.

For the jumps, `separate` gives a common bound guaranteeing \(ta_i<a_j\) whenever \(a_i<a_j\). Taking the pair \(a_i,ta_i\) reads off the prescribed type. `extract_path` proceeds through the ordered legs, restricting to the open ray after each cut. Compact support fixes both exterior vertices. Conversely `band_step` checks the zero-crossing and single-crossing cases under separation. The half-open convention gives left constancy, and the two endpoint conditions give support.

| Lean theorem | Conclusion |
|---|---|
| `shtukaCondition_iff_chain` | Equivalence with density, ordering, nonzero types and a finite closed chain |
| `no_legs_trivial` | The empty list forces the constant base map |
| `independent_of_dense_subgroup` | Every dense subgroup accepts the same chains |
| `unique_band`, `move_preserves_vertices`, `order_only_bijection` | The vertex list is unique. Transport preserves it and moving back is an inverse |
| `Split.left_const_necessary_counterexample` | Removing left constancy admits an explicit two-line example outside the classification |
| `multiparameter_constant_type_no_solutions`, `multi_trivial` | For coordinate dilations in at least two directions, a genuine wall is impossible and every solution vanishes |
| `simultaneous_box_no_walls`, `simultaneous_box_trivial` | The same obstruction for simultaneous two-coordinate dilations, even leaving strip intersections unrestricted |
| `idelic_galois_constant`, `idelic_untwisted_constant` | The auxiliary coordinate disappears for the twisted and independent actions described below |

### Sharpness and product hypotheses

The rational subgroup in `Split` consists of odd-over-odd ratios. Given \(x<y\), choose a positive odd integer \(b>2/(y-x)\), then an odd integer \(a\in(bx,bx+2]\). This proves density. The number 2 lies outside the subgroup. On \((1,2]\), assign the horizontal line to members and the vertical line to nonmembers. Assign the base elsewhere. Multiplication by a subgroup member preserves the choice of line. Both lines have identical entry and exit types, and small dilations cannot cross both cuts. Members approach 2 from below with a different value from the one at 2. The proof establishes failure of left constancy and excludes any representing chain.

For a constant wall type, put one coordinate in its window and another beyond both the support box and all the other cuts in that direction. Both values are the base, forcing the zero type. With no walls, repeated simultaneous dilation eventually leaves the box.

For an independent action the hypotheses are dense orbits, invariance and local constancy in the auxiliary coordinate. For twisted dilations every neighbourhood of the target must be reachable from the source by arbitrarily small allowed twists. Local constancy holds on a neighbourhood times a left interval. The proof chooses a twist landing in that neighbourhood without crossing a cut. These hypotheses cover the intended finite-quotient formulation. Density alone, without regularity in that coordinate, permits functions on distinct dense orbits.

### Moduli and degrees

`Plane.W` models the one-step jet filtration with \(W^0=\mathbb Q^2\), \(W^1\) a line or zero, and \(W^j=0\) for \(j\ge2\). A line is represented by \((1,s)\) or \((0,1)\). The relative position is the sorted weight difference in an adapted basis. `Plane.pos_self_iff` and `Plane.degree_compatible` verify the zero and degree laws for this model.

The four successive lines have slopes \(0,\infty,1,t\), followed by the base. The five types are \((0,1),(-1,1),(-1,1),(-1,1),(-1,0)\). `Plane.family_solutions` realizes the family for any ordered rational cuts of these types. An invertible matrix carrying the first two lines to themselves is diagonal. Preserving the third forces equal diagonal entries, and the fourth then forces equality of parameters. `Plane.cross_ratio_moduli_n2_m5` proves inequivalence for distinct \(s,t\in\mathbb Q\setminus\{0,1\}\). `Plane.infinite_moduli` specializes to the sequence \(n+2\). This exhibits a rational parameter of distinct orbits. No topology on an orbit space is assumed.

`abel_boundary` retains the initial boundary term in its induction. With zero endpoint degrees, `rk_band_sum_formula` gives, over any commutative coefficient ring,
\[
 \sum_{i=1}^{m-1} d_i(w_{i+1}-w_i)
   =-\sum_{i=1}^m(d_i-d_{i-1})w_i.
\]
`rk_formula` substitutes the type degrees for the jumps of an actual solution under the degree compatibility hypothesis. The choice \(w_i=\log a_i\) gives the requested rank expression algebraically. The separate measure-theoretic identification with a real Lebesgue integral from Door 5 lies outside this pure-Init calculation.

## 2. Trace duality and extension data

### All positive block sizes

`Blocks.P p q` stores the three freely variable rational matrices \(A,B,D\) in \(\left(\begin{smallmatrix}A&B\\0&D\end{smallmatrix}\right)\). Multiplication is the block matrix formula using finite coordinate sums. A functional preserves every rational linear combination of two inputs.

For \(q>1\), right multiplication sends a strict block \(B\) to \(BD\). A vector in the kernel of one scalar functional on \(B\) need not stay in that kernel under arbitrary \(D\). The general argument instead uses two families of rank-one matrices.

* For the right kernel write \(u\in\mathbb Q^p\) and \(v=(v_0,v')\in\mathbb Q^{p+1}\). Use the top row of blocks \((u(v')^\mathsf{T},v_0u\mathbf1_q^\mathsf{T})\) and set the bottom row to zero. Left multiplication replaces \(u\) by \(A_z u\).
* For the left kernel write \(u\in\mathbb Q^q\) and \(v=(v_0,v')\in\mathbb Q^{q+1}\). Take \(B=v_0\mathbf1_p u^\mathsf{T}\) and \(D=v'u^\mathsf{T}\). Set \(A=0\). Right multiplication replaces \(u^\mathsf{T}\) by \(u^\mathsf{T}D_z\).

Composing either family with the functional gives a bilinear form with one extra coordinate in the second variable. `Linear.bilinear_kernel` eliminates one equation at a time by constructing an injection into its kernel. It supplies a nonzero \(v\) that works for every \(u\). Taking \(u\) all ones gives a nonzero matrix in each case. `Blocks.block_parabolic_no_frobenius_form` proves both kernel statements for arbitrary \(p,q\ge1\).

`Blocks.kummer_upper2_no_frobenius_form` and `Blocks.selmer_parabolic3_no_frobenius_form` specialize the result. The explicit witnesses in `Blocks.kummer_witness` and `Blocks.selmer_witness` use respectively \((X,Y)=(E_{12},E_{22})\) and \((E_{13},E_{23})\) with one-based indices. Use \(X\) if \(\tau(X)=0\), and otherwise use \(\tau(Y)X-\tau(X)Y\). Right multiplication scales these witnesses by the final diagonal entry. The Selmer witness is always strictly upper-block.

### Standard trace and the Jacobson radical

`Blocks.strict_square_zero` proves that any two strict blocks multiply to zero. `Blocks.dieudonne_nilpotent_trace_zero` proves both trace vanishings. Matrix-unit tests give the converse in `Blocks.trace_radical_exact`, so the trace radical is precisely the strict block. `Blocks.all_blocks_trace_zero` extends the two vanishings to any finite ordered block arrangement. `Blocks.extension_trace_blind` shows that replacing only the extension block preserves the trace and both trace pairings against every test element.

The file also proves the implication needed for semisimplicity in general finite rational matrix representations. `Linear.nilpotent_trace_zero` eliminates an image coordinate by projection along a vector in the kernel and image. The projection preserves trace and nilpotence and strictly reduces the allowed image coordinates. For a represented unital algebra closed under rational linear combinations, `MatrixRepresentation.Jacobson` is the left-inverse criterion for every \(1-zx\). A dependence among \(v,fv,\ldots,f^nv\), where \(f\) represents \(zx\), forces an iterate to vanish. Otherwise a left multiple would fix a nonzero vector, contradicting that criterion. The resulting uniform bound is \(f^{n+1}=0\). Thus `MatrixRepresentation.jacobson_trace_zero` proves \(J\subseteq\operatorname{rad}(\operatorname{tr})\). The converse for arbitrary represented algebras is outside this claim.

### Where discreteness enters

`ShtukaAlgebraInterface` records boundedness of zero and the equivalence
\[
 \mathrm{Vec}(x,b)\iff\forall z,\ \mathrm{BddAt}(z,\tau(zx),b).
\]
`axiom7_trace_duality_radical_collapse` gives every integer exponent for each right-radical element. Discreteness separately requires some excluded exponent for every nonzero element. Together these give `discrete_trivial_radical` and, for the standard trace, `MatrixRepresentation.discrete_standard_trace_jacobson_zero`. Vanishing of the Jacobson radical is the semisimplicity criterion for a finite-dimensional unital algebra.

`block_parabolic_unsatisfiable`, `kummer_unsatisfiable` and `selmer_unsatisfiable` rule out a discrete interface for **every** rational linear functional on the specified algebras. The direction matters because Axiom 7 tests \(\tau(zx)\). The proof supplies that kernel directly. The arithmetic interpretation assumes the stated full image algebra. Deriving that image from a Galois representation, proving discreteness of a geometric lattice, or computing arithmetic Selmer groups is separate from the formal algebraic result.

## 3. Replay and independent checks

Run `./verify.sh` in this directory. It uses the installed Elan binaries directly, requires 4.33.1 and also runs 4.36.0 when present. It validates each named theorem's compiler record, rejects unexpected dependencies, compares the three Python outputs as bytes, and rewrites `axioms.txt` and `VERIFICATION.txt` on success. The latter includes the compiler commits and input hashes.

For the symbolic determinant test, the \(E_{ij},E_{kl}\) entry of the Gram matrix is zero when \(j\ne k\), and otherwise the indeterminate \(\tau(E_{il})\). The \(q(p+q)\) rows with \(j\) in the lower block can use only \(q^2\) columns. Every determinant permutation therefore includes a zero entry. The oracle checks that zero rectangle and every variable label for each block size. The resulting rank bound \(p^2+q^2\) is attained by the trace. Removing the strict units gives a nonsingular control.

| Exact check | Result |
|---|---|
| Symbolic determinant certificates for \(1\le p,q\le4\) | 16 |
| Gram evaluations, including all ternary coefficient assignments in the two small algebras | 2,438 |
| Distinct rational parameters and transformed cross-ratio checks | 87 and 2,088 |
| Telescope chains and independent formal coefficients | 128 and 1,244 |
| Odd-quotient modification checks and left counter-witnesses | 12,622 and 256 |
| Simultaneous wall contradictions | 348 |

The three invocations use `-I -B`, `-I -O -B` and `-I -B -W error`. All three stdout streams have SHA-256 `245cb325c7676f92ae81655fdefdb564573ec1f44db55d43316e52dfe1b277d7`.

# VERDICT: DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_CERTIFIED
