# Door 4 · Extremal rigidity and dilation legs

**Certified scope.** Two standalone finite operators, with an `Init`-only Lean proof and a rational Python oracle. The first operator turns preservation of an extremal predicate into exact symmetries. The second turns a compactly supported dilation problem into a finite matching problem. Both have concrete positive examples and sharp failure cases.

| Question | Result |
|---|---|
| Can uniqueness alone supply the extra laws? | No. In a saturated predicate the exact missing condition for each transform is feasibility of the transformed optimum. A one-dimensional strictly convex example already fails. |
| Can low height and short generators genuinely force all the laws? | Yes. In the matrix filtration model four short matrix units per phase and a trace budget determine the unique object. The two phases differ, and conjugation interchanges them. |
| What happens for Hilbert norms? | A constrained $M_2$ problem has a unique self-dual, submultiplicative optimizer of height $25/2$. The unit has squared norm 2. No Hilbert algebra norm on a real algebra with a nontrivial idempotent can also put the unit in the closed unit ball. |
| Which leg lists occur? | Exactly those that can be arranged into $n$ integer walks, each with nonnegative partial sums and final sum zero. Every feasible list has a rational coordinate representative. The full space can have several incidence strata. |
| How strong is total degree zero? | Necessary. The three legs $(0,2),(-1,1),(-2,0)$ even admit a zero-sum Hermitian realization but fail the jet test. |

## Replay and evidence

Run `./verify.sh` in this directory. It sets `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`. The receipt is [VERIFICATION.txt](VERIFICATION.txt). It contains file hashes, resource readings, all group and matrix results, parity and the Lean axiom audit.

* [verify_extremal_rigidity_engine.py](verify_extremal_rigidity_engine.py) uses only the Python standard library. Python 3.14.8 gave **3/3 byte-identical** runs with `-I -B`, `-I -O -B` and `-I -B -W error`. An AST check found zero bare assertions and zero floating-point literals. Rational elimination, inequalities, determinants and exact polynomial identities replace numerical tolerances and numerical logarithms.
* [ExtremalRigidityShtuka.lean](ExtremalRigidityShtuka.lean) **compiled** with Lean 4.33.1, the local `math0/lean/lean-toolchain` version, and `-DwarningAsError=true`. Only `Init` is imported. No `sorry`, added axioms, native decision procedure or external proof objects. The abstract fixed-point and rigidity theorems use no axioms. Other audited declarations use at most `propext`, `Quot.sound` and `Classical.choice`.
* [verify.sh](verify.sh) uses a disposable directory and plain Lean. The recorded run had an idle GPU, no compute PID and more than 12 GiB available memory. No Lake build or package cache was needed. The script exits with code 3 and records `uncompiled_source` if a future run misses the guard.

**Provenance.** The local [challenge](../../raw/mit_gln_challenge.lean#L28665) at lines 28665–28690 lists `low`, `short`, `unique`, `frobenius` and `algebra` as distinct fields of `ShtukaOf`. Deriving the last two from uniqueness requires extra arguments. In particular, generic sameness at truncations needs a bridge to local membership before it can be used as equality there. For the second operator see the [PI transcript](../PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md) and the [jet definitions and dilation windows](../raw_shtuka_src/Results_Clauses_Shtukas_Defs.lean#L221), especially lines 14–20, 60–68 and 221–235. These files are reading references only. The verification loads none of them. No implication between the two original theories, arithmetic existence theorem, or priority claim is made.

## N1 · Exactly what uniqueness buys

Let $P(Y)$ mean low and short. Fix $P(Z)$ and assume $P(Y)\Rightarrow Z\sim Y$. For any endomap $\Phi$, the one assertion $P(\Phi Z)$ implies $Z\sim\Phi Z$ by substitution. In particular preservation of $P$ suffices. If $P$ is saturated under $\sim$, the converse holds by applying saturation to $P(Z)$. This is an **if and only if at the optimizer**. No group law, invertibility, convexity, trace or even transitivity is used for the forward implication. A monoid action is handled one element at a time. In Lean these are `fixed_of_unique` and `fixed_iff_feasible`.

For a minimization problem, a useful independent way to prove preservation is to send feasible points to feasible points without increasing height. A minimizer then goes to a minimizer. Existence must be established separately. Strict convexity on a convex feasible set gives at most one optimum, by applying the strict inequality at the midpoint of two putative optima. Strict convexity alone supplies neither existence nor invariance.

### Four tests on families

Write $Y_{s,a}$ for membership at scale $s$ and additive grade $a$. Assume equivalence identifies the membership predicates being compared. The specialization `Family.rigidity` uses pointwise equivalence, integer grades, and arbitrary scale, element and action types. For each row the test is that the transformed family still satisfies $P$.

| Transform | Consequence of fixedness |
|---|---|
| $(M_gY)_{s,a}=C_g(Y_{\delta_g s,a})$, evaluated by inverse image under $C_g^{-1}$ | $x\in Z_{\delta_g s,a}\iff C_gx\in Z_{s,a}$ |
| Insert $1$ at grade zero at every scale | $1\in Z_{s,0}$ |
| For $x\in Y_{s,a}$ replace $Y_{s,b}$ by $Y_{s,b}\cap\{y:xy\in Y_{s,a+b}\}$ at that scale | $x\in Z_{s,a},\ y\in Z_{s,b}\Rightarrow xy\in Z_{s,a+b}$ |
| $(DY)_{s,a}=\{x:\forall b,\ z\in Y_{s,b}\Rightarrow \operatorname{test}(a+b,z,x)\}$ | Exact trace duality when the test is the scalar bound on $\tau(zx)$ |

For the first row use $\delta_g s=p^j s$ and $C_g=\operatorname{Ad}(F^j)$ with $F$ invertible. For the displayed membership implication Lean needs only $C_g^{-1}C_g=1$. Two-sided transport follows for an actual inverse. Multiplication requires a separate unit test. The cut uses a preimage under left multiplication even for a nonunit $x$. If candidates are required to be filtrations or submodules, use the generated unit enlargement, or include admissibility in $P$ as in Lean. An arbitrary insertion or cut can fail admissibility.

For the polar, a perfect symmetric bilinear pairing $B(z,x)=\tau(zx)$ and closed reflexive candidates make polarity an involution in the standard models below. The fixed-point argument itself only needs a defined map and preservation. For literal equality and a saturated $P$, each test at $Z$ is also necessary for the corresponding law by reversing the membership calculation. This separates a logically exact condition from useful sufficient ways of checking it.

## N2 · A finite trace criterion and an extremal matrix family

Take a finite-dimensional unital associative algebra over $\mathbb Q$ or $\mathbb R$ with perfect symmetric trace pairing. Use increasing integer filtrations over the trivially valued field. Thus
$$
(DY)_a=(Y_{-a-1})^\perp,\qquad
\operatorname{test}(a+b,z,x)\ \Longleftrightarrow\quad
(a+b<0\Rightarrow \tau(zx)=0).
$$
All filtration assertions below apply separately at each scale. Choose spanning vectors $g_i$ with integer budgets $d_i$, and put $W_a=\operatorname{span}\{g_i:d_i\le a\}$. Shortness means $g_i\in Y_{d_i}$. Use the low condition $Y\subseteq DY$.

**Trace criterion.** Assume $\tau(g_i g_j)=0$ when $d_i+d_j<0$ and
$\dim W_a+\dim W_{-a-1}=\dim A$ at every cut. Only finitely many jumps need checking. The pair test gives $W\subseteq DW$, and the rank test gives equality. Shortness and reversal of inclusion by polarity now give
$$
W\subseteq Y\subseteq DY\subseteq DW=W .
$$
This proves existence, uniqueness and exact duality. With this calibration the other laws have finite necessary and sufficient tests.

1. The unit test is $\tau(g_i)=0$ for $d_i<0$.
2. The product test is $\tau(g_k g_i g_j)=0$ whenever $d_k+d_i+d_j<0$.
3. For transport from phase $s'$ to $s$, test $\tau(g_k^s C_g g_i^{s'})=0$ whenever $d_k^s+d_i^{s'}<0$. Check the reverse map too, or use invertibility and equal filtered dimensions.

Indeed membership in $W_c=DW_c$ means vanishing against precisely the span at complementary grade $-c-1$. Apply this to $1$, each $g_i g_j$, and each transformed generator. Linearity, bilinearity and monotonicity extend the tests to all elements. Conversely, membership of those elements forces the displayed scalars to vanish. This needs no semisimplicity. Pair and rank tests alone do not imply the triple test.

**Matrix family.** Index $0\le i,j<n$ and $s\in\mathbb Z/n$. Let $u_s(i)=(i+s)\bmod n$ with values in $[0,n-1]$, and set
$$
d_s(i,j)=u_s(i)-u_s(j),\qquad
W_{s,a}=\operatorname{span}\{E_{ij}:d_s(i,j)\le a\}.
$$
The trace-dual basis interchanges $i,j$, with opposite degrees. All diagonal units have degree zero. A nonzero matrix-unit product $E_{ij}E_{jk}=E_{ik}$ has exactly the sum of the two degrees. For the permutation $C e_i=e_{i+1\bmod n}$ one has $d_{s+r}(i,j)=d_s(i+r,j+r)$ with indices modulo $n$. Hence $\operatorname{Ad}(C^r)$ maps $W_{s+r,a}$ onto $W_{s,a}$ for every integer $r$. To realize positive scales, fix $p>1$, take phase $\lfloor\log_p s_{\rm real}\rfloor\bmod n$ and dilate by $p^r$. This is a genuine change of phase. Already $E_{01}$ at grade $-1$ is present in the first phase of $M_2$ and absent in the second.

There is also a convex height realization. Use real grades and span the units whose entry thresholds $b_{ij}$ are at most the grade. In these coordinates vector shortness is $b_{ij}\le d_s(i,j)$. Minimize $-\sum b_{ij}$. Every positive slack raises the objective, so the unique optimum is $b=d_s$. On arbitrary integer filtrations with fixed outer cutoffs, minimizing the sum of the dimensions at all cuts gives the same unique optimum since every short filtration contains $W$. The trace criterion gives a third certificate without restricting to diagonal competitors.

**Lean witness.** `Matrix2` uses actual integer entries and ordinary matrix multiplication. `short_of_generators` reduces shortness to four units for submodule filtrations. `lower` adds four supported entries. `upper` reads a forbidden entry by pairing with the transposed matrix unit. `budget` proves existence. `move_preserves` proves transport stability directly from the constraints, `flip_inner` identifies conjugation by the swap matrix, and `witness` supplies the preservation proofs to `Family.rigidity`. `all_minimizers` and `distinct_scales` give the laws and a strict distinction between phases. The general field and arbitrary-$n$ proofs above use the same entry computation. The oracle checks all basis indices, cuts and shift residues for $n=2,3,4$.

## Exact variational tests on positive definite forms

Let $H$ be a positive definite symmetric Gram matrix in a fixed rational basis of dimension $d$. Write $\|x\|_H^2=x^T Hx$. Real optimization is certified by identities whose inputs and witnesses here are rational. A vector budget is $v^THv\le c^2$. An operator budget is $F^THF\preceq c^2H$. These constraints have different scale behavior. An operator bound alone never fixes the global scalar of $H$. For the real-indexed norm balls $Y_a=\{x:\|x\|_H\le e^a\}$ use the test $|\tau(zx)|\le e^{a+b}$. Taking a supremum over the ellipsoid gives
$$
H^\tau=B^T H^{-1} B,\qquad
H=H^\tau\iff B^T H^{-1}B=H,\qquad
C \text{ is isometric}\iff C^T H C=H .
$$
The supremum follows from Cauchy–Schwarz applied after the change of variables $H^{1/2}z$. In the rational model extend first to the reals, or take the supremum over a dense rational set. With invertible symmetric $B$, polarity is involutive. An operator has the same bound on the dual forms if its $B$-adjoint $B^{-1}F^TB$ has that bound on the original forms. Thus closing the constraint list under $B$-adjoints suffices for dual feasibility. Height must be checked as well. On algebra elements the adjoint of left multiplication is right multiplication by the same element, by cyclicity.

### Strict trace height and determinant certificates

Consider
$$
J_k(H)=\operatorname{tr} H+k^2\operatorname{tr}H^{-1},\quad k>0.
$$
Both traces are nuclear norms of their positive arguments. The exact gap above $2kd$ is $\sum_\ell(\lambda_\ell-k)^2/\lambda_\ell$ for the positive eigenvalues of $H$. Hence the free minimum is uniquely $kI$. When $B=kP$ with $P$ symmetric orthogonal, $J_k$ is invariant under polarity. For a nonconstant positive-definite geodesic $H(t)=S\exp(tX)S^T$ with $X$ symmetric nonzero and $S$ invertible, diagonalize $X$. The height becomes a sum of positive multiples of $e^{t x_i}$ and $e^{-t x_i}$ with at least one $x_i\ne 0$. Its second derivative is strictly positive. On ordinary affine lines in the cone the inverse trace has second derivative $2\operatorname{tr}(H^{-1} V H^{-1} V H^{-1})>0$ for nonzero symmetric direction $V$, by writing it as a squared Frobenius norm. This also proves uniqueness on ordinary convex feasible slices.

For a minimum-volume enclosing ellipsoid, minimize $-\log\det H$ subject to $H_{ii}\le w_i$ on every basis vector, with $w_i>0$. The determinant is the squared volume of the column parallelepiped of $H^{1/2}$. Successive orthogonal projections give $\det H\le\prod H_{ii}\le\prod w_i$, with equality only for $H=\operatorname{diag}(w_i)$. Additional feasible operator constraints at that point preserve optimality. The oracle checks the determinant and an off-diagonal competitor of determinant $3/4$ against the optimum 1 in each matrix example. It never takes a numerical logarithm.

### Sharp conditions for weighted matrix norms

For $\|X\|^2=\sum w_{ij}|X_{ij}|^2$ with positive weights and ordinary trace, the following tests are exact.

| Law | Necessary and sufficient condition |
|---|---|
| Trace self-duality | $w_{ij}w_{ji}=1$ |
| Submultiplicativity with constant 1 | $w_{ik}\le w_{ij}w_{jk}$ for every triple |
| Unit at grade zero | $\sum_i w_{ii}\le 1$ |
| Isometry under a basis permutation $\pi$ by conjugation | $w_{\pi i,\pi j}=w_{ij}$ |

The trace formula follows from transposition of the dual basis. Testing matrix units proves necessity of the product test. For sufficiency, bound $\sqrt{w_{ik}}|(XY)_{ik}|$ by the $(i,k)$ entry of the product of the entrywise weighted absolute matrices. Apply Cauchy–Schwarz to each row-column pairing and sum their squares. The last two rows are direct evaluations.

Under duality, applying the product test to a reversed triple forces equality in every triangle. Hence the simultaneous positive solutions are exactly $w_{ij}=r_i/r_j$ with $r_i>0$, by choosing a fixed base index. The norm is $\|D X D^{-1}\|_F$ for $D=\operatorname{diag}(\sqrt{r_i})$. For general $F$, $\operatorname{Ad}(F)$ is isometric precisely when $D F D^{-1}$ is proportional to an orthogonal matrix. In singular vector coordinates the squared stretch factors on matrix units are ratios of squared singular values. They are all 1 exactly when all singular values coincide. Every power is then isometric. The determinant examples use $r_i=4^i$.

### An active constraint that changes the optimum

On $M_2$ in row-major order impose norm at most 1 on left and right multiplication by both
$$
F=\begin{pmatrix}0&2\\1/2&0\end{pmatrix},
\qquad R=\operatorname{diag}(1,-1).
$$
Each operator squares to the identity. Applying its bound twice forces isometry. The two sign actions have distinct joint characters on the four units, so all cross terms of $H$ vanish. The two weighted swaps then force
$$
H=tH_0,\qquad H_0=\operatorname{diag}(1,1/4,4,1),\quad t>0.
$$
The oracle independently computes rank **9 of 10** for the symmetric-entry equations and checks that the free optimizer $I$ violates a bound. Since $\operatorname{tr}H_0=\operatorname{tr}H_0^{-1}=25/4$,
$$
J_1(tH_0)-J_1(H_0)=\frac{25(t-1)^2}{4t}.
$$
Thus the unique constrained optimum is $H_0$, with height $25/2$, exact duality, exact product bound and isometric conjugation by every word in the two generators. The product bound is sharp on $E_{00}$. Here $\|1\|^2=2$.

Using $\operatorname{tr}H-\log\det H$ instead gives $(25/4)t-4\log t$, with unique minimum $t=16/25$ by the sign of its derivative. Isometry remains, self-duality fails because polarity inverts $t$, and $E_{00}^2$ violates the product inequality since $t<1$. This changes only the objective.

**Unit obstruction for every Hilbert norm.** In a nonzero unital algebra with a submultiplicative norm and $\|1\|\le1$, necessarily $\|1\|=1$. For a nontrivial idempotent $e$, multiplication of $1+t e$ by $e$ gives $\|1+t e\|\ge |1+t|$ for real $t$. Squaring and comparing derivatives at equality at $t=0$ yields $\langle1,e\rangle=1$. Apply the same argument to $1-e$ to obtain $\langle1,1\rangle=2$, a contradiction. This covers $M_n$ for $n>1$ and every nontrivial finite group algebra via the averaging idempotent. The filtered matrix and integral group examples avoid this Hilbert obstruction.

### Five finite groups

Let $N=|G|$ and $\tau_k(x)=k x_e$. The trace matrix is $k$ times inversion. Every left, right and conjugation action by a group element permutes the basis. They all satisfy the unit operator budget at $kI$, which is therefore the unique $J_k$ optimizer and is exactly self-dual. For convolution,
$$
\|x*y\|_2\le\sum_g |x_g|\,\|L_g y\|_2
\le\sqrt N\,\|x\|_2\|y\|_2 .
$$
Equality holds at $x=y=\sum_g g$ since $x^2=Nx$. In the $kI$ norm the sharp constant is $\sqrt{N/k}$. Thus the coefficient trace $k=1$ fails submultiplicativity for $N>1$, while the regular trace $k=N$ attains constant 1 and has unit squared norm $N$. For **all** the unital laws simultaneously use $\mathbb Z[G]\subset\mathbb Q[G]$ with coefficient trace and integer-valued dual lattice. The product table, integral inverse trace matrix and conjugation permutations prove closure, perfect duality and transport. The trivial increasing filtration jumping at zero gives the corresponding subspace version.

| Group | Order | Nonidentity involutions | Sharp constant squared at $k=1$ |
|---|---:|---:|---:|
| $S_3$ | 6 | 3 | 6 |
| $S_4$ | 24 | 9 | 24 |
| $D_8$ | 8 | 5 | 8 |
| $Q_8$ | 8 | 1 | 8 |
| $\mathrm{SL}_2(\mathbb F_3)$ | 24 | 1 | 24 |

The oracle constructs the tables from permutations, the two relations $s^2=1$ or $s^2=r^2$ with $srs^{-1}=r^{-1}$, and determinant-one matrices modulo 3. It checks associativity on every triple and both trace normalizations. Over $\mathbb Q$ these algebras are semisimple by averaging a projection onto any invariant subspace over the group. The averaged projection provides an invariant complement.

## Adversarial boundary

| Omission or change | Exact witness and what fails |
|---|---|
| Semisimplicity | In $A_q=\mathbb Q[u]/(u^2-q)$ use $\tau(a+bu)=b$, $H=I$, height $J_1$ and $\|L_u\|\le1$. For $q=-1$ the algebra is a field and the norm is multiplicative by expansion. For $q=0$, $(u)$ is a nonzero square-zero ideal and $\|(1+u)^2\|^2=5>4=\|1+u\|^4$. Both trace matrices are the same perfect swap, and both optimizers remain unique and self-dual. Dimension two is minimal since every nonzero one-dimensional unital algebra is the field. |
| Trace nondegeneracy | On $\mathbb Q$ the zero trace gives a zero polar Gram at the unique $J_1$ minimum. For a nonzero degenerate trace the first example is $\mathbb Q^2$ with componentwise product and $\tau(x)=x_1$. The polar kills the second coordinate. More generally a rank-deficient $B$ cannot satisfy $B^TH^{-1}B=H>0$. |
| Strict convexity | On scalar forms $h>0$ take the nonconstant convex height $\max(0,h-2,1/h-1)$ with identity operator budget 1. Its minimizers are precisely $[1,2]$. The $J_1$ replacement has the sole minimizer 1. This shows possible failure of uniqueness, without making strict convexity necessary. |
| Preservation despite strict convexity | On $\mathbb Q$, $\tau(x)=x$, height $(h-1/4)^2$ and unit vector budget 1 select $h=1/4$. The dual is 4 and the product test fails on $1^2$. With only the identity operator budget, center the height at 4 to lose the unit instead. |
| Exact transport | At the $J_1$ minimum $I$ on $M_2$, $\operatorname{Ad}(\operatorname{diag}(2,1))$ has bound 2 and doubles $E_{01}$. A loose bound permits drift. A scalar conjugator cannot do this. |
| Triple test | Set $d_{02}=1,d_{20}=-1$ on $M_3$ and every other degree zero. Pairing and dimensions force a unique self-dual filtration. Yet $E_{01}E_{12}=E_{02}$ escapes grade zero. The offending trace $\operatorname{tr}(E_{20}E_{01}E_{12})=1$ has total grade $-1$. This is minimal for skew matrix-unit grades because on two indices every skew array is a difference of potentials. |

The examples isolate failure modes. None contradicts N1. A preserved predicate with a unique observable representative always gives the corresponding fixedness.

## Jets · A signed multiset with an exact potential

Let $P,Q$ be decreasing jets on the same $n$-space, both padded by zero at depth $h$. For row bases $U_i,V_j$ the oracle computes
$$
d_{ij}=\dim(P^i\cap Q^j)=\operatorname{rank}U_i+\operatorname{rank}V_j
-\operatorname{rank}\begin{pmatrix}U_i\\V_j\end{pmatrix},\qquad
m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}.
$$
It canonicalizes rational row spaces and rejects incorrect endpoints or nesting. The last row and column of $d$ are zero. Write $I_{ij}=P^i\cap Q^j$. Inside $I_{ij}$ the two subspaces $I_{i+1,j}$ and $I_{i,j+1}$ intersect in $I_{i+1,j+1}$. Thus $m_{ij}$ is the dimension of the quotient by their sum and is nonnegative. A choice of complements gives a simultaneous splitting of this **pair**. Indeed, descending induction shows the selected vectors in the southeast rectangle span $I_{ij}$. Telescoping shows there are exactly $d_{ij}$ of them, hence they are a basis.

Define $p_i=\dim P^i-\dim P^{i+1}$ and similarly $q_j$. The row and column sums are $p_i$ and $q_j$. The multiset $\operatorname{pos}(P,Q)$ has $m_{ij}$ copies of $j-i$. Consequently
$$
\sum_{i,j}m_{ij}=n,\qquad
\operatorname{pos}(Q,P)=-\operatorname{pos}(P,Q),\qquad
\operatorname{wt}(\operatorname{pos}(P,Q))=c(Q)-c(P),
$$
where $c(P)=\sum_{i>0}\dim P^i=\sum_i i\,p_i$. Swapping the flags transposes the entire table, proving antisymmetry at every multiplicity. The moment identity follows by summing $j-i$ against the marginals. In a simultaneous basis an all-zero position forces equality of the flags.

In Lean `Jets.Table` takes the padded intersection table with origin, zero boundaries and the dimension inequality just proved. `pos` acts on any integer test function $f$ by $\sum m_{ij}f(j-i)$. Indicator functions recover all counts. `mass`, `size`, `m_nonneg`, `count_rev`, `antisymmetry` and `weight` prove the statements above. The proof computes the moment directly from the mixed difference.

### From dense dilations to a finite chain

Fix $0<a_1<\dots<a_m$ and the source's dense multiplicative subgroup. Use the trivial jet $\mathbf0$ with $P^0=D$, $P^1=0$. The complete list of intervals is
$$
(0,a_1],\ (a_1,a_2],\ldots,(a_{m-1},a_m],\ (a_m,\infty).
$$
For no legs take the entire positive half-line. A map satisfying the stated condition is constant on each interval. To prove it, take $x<y$ in that interval. Choose $u<x$ still in the interval so that $T$ is constant on $(u,x]$, using left constancy at $x$. Take $k$ large enough that $(y/u)^{1/k}<1+\varepsilon$. Density gives a subgroup element
$$
(y/x)^{1/k}<t<(y/u)^{1/k}.
$$
Then $u<y/t^k<x$. Each successive division stays in the same interval. There is no leg in $[y/t^{j+1},y/t^j)$, precisely the no-window condition at $y/t^j$. Thus $T(y)=T(y/t^k)=T(x)$. Compact support forces the two outside values to be trivial.

Choose $t$ sufficiently near 1 that $ta_i<a_{i+1}$ throughout. Every $\mu\in(a_i,ta_i]$ then samples consecutive states $P_{i-1}$ and $P_i$ at $\mu/t$ and $\mu$, respectively. Hence
$$
P_0=\mathbf0,\qquad \operatorname{pos}(P_{i-1},P_i)=\lambda_i,\qquad P_m=\mathbf0 .
$$
Conversely put such a chain on the displayed intervals. It is left constant and compactly supported, and for every sufficiently small positive dilation factor above 1 its only changes are exactly the required windows. This proves equivalence, including the endpoint convention. All labels must have length $n$ and be different from the all-zero multiset. The empty chain is valid. With $n=0$ only the empty list survives.

**Conservation.** Across any consecutive chain the weight is the exit degree minus the entrance degree. In particular
$$
\boxed{\displaystyle\sum_{i=1}^m\sum_{v\in\lambda_i}v=0.}
$$
Every prefix weight is also nonnegative because it is $c(P_i)$.

There is a second proof that needs only one sufficiently small allowed $t$. Start a geometric orbit below the support and all legs, then stop above both. The tick $\mu\mapsto t\mu$ crosses leg $j$ exactly if $\mu\le a_j<t\mu$. Each leg is crossed once, the windows are disjoint, and off windows the state is unchanged. Sum the moments over ticks and exchange sums. The endpoint degrees agree. In Lean `Jets.boundary` handles an open chain, `Jets.compact_support` handles a closed chain, and `Jets.Orbit.dilation_conservation` proves this orbit calculation from monotone crossing indicators and the window clauses. `lineOrbit_checked` supplies a concrete two-tick orbit with positions $+1,-1$. The passage from real scales to a bracketing orbit and the vector-space dimension argument are the proofs in this report. Lean works at their finite interfaces, without importing real analysis or submodule libraries.

## Exact moduli of leg sequences

**Matching theorem.** For fixed leg locations and the label conventions above, a list occurs if and only if one can permute the entries of each $\lambda_r$ independently into columns $v_{r1},\dots,v_{rn}$ such that
$$
b_{0k}=0,\qquad b_{rk}=\sum_{t=1}^r v_{tk}\ge0,\qquad b_{mk}=0
\quad(1\le k\le n).
$$
This is a finite integer feasibility criterion for any number of legs over every characteristic-zero field in the definition. The certificate never requires a field extension.

*Necessity.* At each step create $m^{(r)}_{ij}$ edges from depth $i$ to depth $j$. Row and column counts agree at each intermediate layer, since both equal that flag's graded dimensions. Match incoming and outgoing edges arbitrarily at every depth. This yields $n$ paths from depth zero to depth zero. Their successive differences are the prescribed multisets, and all vertices have nonnegative depths.

*Sufficiency.* Use one rational basis $e_k$ and take $P_r^i=\operatorname{span}\{e_k:b_{rk}\ge i\}$. The intersection counts are the numbers of columns meeting both inclusive cutoffs. Their mixed differences count columns at the two exact depths, so the positions are the given labels. Apply the interval construction.

For two legs this means that the first label is nonnegative entrywise and the second its negative. For three legs the first label must give a nonnegative depth multiset $A$, the negative of the last another such multiset $B$, and the middle one must be precisely the differences under some bijection $A\to B$. For longer lists, propagate the sorted depth vector, adding every distinct matching of the next multiset and discarding negative entries. The sum of a state after step $r$ is the prefix weight $S_r$. There are at most as many states as partitions of $S_r$ into at most $n$ parts. Matchings can still grow factorially. No polynomial running time is claimed.

**Sharp separation from the Hermitian spectral problem.** Consider
$$
(0,2),\quad(-1,1),\quad(-2,0).
$$
The prefix weights are $2,2,0$. At the middle move the only nonnegative target is $(1,1)$, whereas the last move requires $(0,2)$. Equivalently the only differences between two copies of $(0,2)$ are $(0,0)$ and $(-2,2)$. Nevertheless the Hermitian matrices
$$
A=\operatorname{diag}(2,0),\qquad
B=\begin{pmatrix}-1/2&\sqrt3/2\\\sqrt3/2&1/2\end{pmatrix},\qquad
C=-A-B
$$
have exactly those eigenvalue multisets, by trace and determinant. The oracle uses just the rational square $3/4$ of the off-diagonal entry. Therefore even all inequalities necessary for Hermitian zero-sum spectra cannot suffice here. The obstruction already appears with two paths and three legs. In rank one the prefix and endpoint conditions suffice. With two legs, opposite multisets with a nonnegative first leg suffice. No identification with a convolution rule on unrestricted lattices is needed.

### Actual flags and dimensions

The matching theorem determines **which labels** occur. It also gives one split representative per feasible choice of tables. A whole chain need not have a common splitting. For example three distinct lines in a plane can occur between two trivial jets. They have labels $(0,1),(-1,1),(-1,1),(-1,0)$ and no two-element basis contains all three as coordinate lines.

For the space of actual maps on a fixed $D$, take the disjoint union over all sequences of nonnegative integer tables with the prescribed difference counts, matching marginals, and both endpoint profiles concentrated at zero. A table sequence specifies the locally closed incidence stratum of flags with exactly those intersection ranks. Finiteness follows from the prefix sums. For a fixed old flag $P$, its stabilizer $G_P$ acts transitively on the possible next flags with a prescribed table. Map one simultaneous basis of the pair to another, respecting both depth labels. The fiber is
$$
G_P/(G_P\cap G_Q).
$$
Proceed successively along the chain. This describes all flags, including nonsplit configurations. For moduli up to a common basis change take the diagonal $\mathrm{GL}(D)$ action on this union. A table sequence can contain many such orbits.

For one transition choose a simultaneous basis with depths $b_i$ and $c_i$ for old and new. The dimension contributed by its fiber is
$$
\#\{(i,j): b_i\ge b_j,\ c_i<c_j\}.
$$
Indeed the old stabilizer is the open invertible part of the space of matrices with entries allowed where $b_i\ge b_j$. Imposing the new stabilizer also requires $c_i\ge c_j$. Subtract their dimensions. On the usual open charts of flags, pivot elimination chooses compatible bases locally, so the successive fiber dimensions add. This counts the stratum **before** the common basis quotient. The function `strata` gives the number of table sequences at each dimension. Equal old depths are sorted by new depth to count each table exactly once. With $n=2$ and labels $(0,1),(0,1),(-1,0),(-1,0)$ it returns `{1: 1, 2: 1}`. The middle depth profile is either $(0,2)$, which fixes the same line throughout, or $(1,1)$, which allows the two neighboring lines to vary independently.

### Oracle coverage

* `Jet` accepts rational row bases including the full and final zero levels. `pos` returns a sorted tuple. `solve_legs` returns a labelled path or `None` for well-formed infeasible input. `verify_path` checks each increment and endpoint. `split_jet` and `verify_chain` independently replay the result through actual rank calculations. Invalid labels raise `Failure`.
* The run checks 100 ordered jet pairs, including rational changes of basis and repeated levels, plus dimension zero. It tests the transcript's two-leg line and a chain with three distinct lines. For the latter it checks 51 endpoints and open-cell samples across three exact dilations. The only breakpoints at a fixed dilation are $a_i$ and $t a_i$, so one sample in each open cell and every breakpoint covers the domain for those dilations.
* The sorted-state algorithm and a separate labelled permutation enumeration agree on **9,930 lists**. These are all lists of length 3 in dimension 2 with entries in $[-2,2]$, and length 4 in dimensions 2 and 3 with entries in $[-1,1]$, omitting all-zero legs. **125** are feasible. For each, rank replay succeeds. Stratum nonemptiness agrees for every list.
* Negative controls include swapped signs, silent and truncated legs, a negative prefix, nonnested spaces, overlapping test windows, an open chain, a singular metric, a bad conjugator, a scalar drift, nilpotent multiplication and a perturbed LP potential. Rejections raise explicit exceptions even under `-O`. The disjointness check in `check_windows` applies only within the small-dilation regime.

## What can be used immediately

### Foundation-0/math0

The standalone file fits the checked local Lean version with `autoImplicit false`. A small integration target is a submodule adapter that builds `Jets.Table` by padding at a common depth and instantiates `diamond` with the subspace sum formula. The first regression should replay the $+1,-1$ line, then the three-line example. For rigidity, export the finite list of basis grades, the trace Gram matrix, and the unit, pair, triple and transport probes. A checker can reconstruct the span ranks and reject the skew $M_3$ example at the single offending product. This keeps the finite arithmetic certificate independent of any arithmetic shtuka infrastructure. No changes were made to the destination repository.

### quotient-lp

Take vertices $(r,\operatorname{sort}b_r)$ and the valid matching edges of the decision procedure. For costs invariant under simultaneous relabelling, a path lifts by the same backpointers as `solve_legs`. For a fixed suffix of admissible labels, eliminate vertices that cannot reach the terminal zero profile. On the remaining graph let $h(v)$ be minimum remaining cost. Then $h(\mathrm{goal})=0$ and $h(u)-h(v)\le c(u,v)$ on every arc. Summing along a unit path bounds any such potential at the source. A path attaining equality certifies optimality. The structure matches the potential and flow interface in the local `quotient-lp-bounds` project.

The oracle actually runs this experiment. On the four-leg two-stratum example charge $1+(\max b'-\min b')/2$ per edge with target $b'$. There are six vertices and six arcs. The path through $(1,1)$ costs $3/2+1+3/2+1=5$, while the path through $(0,2)$ costs 6. The potential and unit flow both certify **5**. Raising the first interior potential by $1/7$ fails an edge inequality. For identity-sensitive costs one must retain the relevant labels or separately prove a lower-bound projection.

### Neural and symbolic models

1. **Calibrate a representation before fitting a readout.** For a rational operator library closed under trace adjoints, solve the exact invariant Gram equations on involutive generators. Test positivity and reduce any surviving scalar by $J_k$. In the active $M_2$ case use $D=\operatorname{diag}(1,2)$ and features $DXD^{-1}$. The weighted swap becomes an ordinary swap. A product of the allowed isometries has zero Gram drift by induction. Check $C^THC-H$, $H^\tau-H$, and product inequalities separately. Compare against an unconstrained learned metric on held-out words, including the loose diagonal conjugator as a negative control. The theorem certifies the specified operators and exact arithmetic. It gives no training-loss or floating-point guarantee.
2. **Route channels by legal depth changes.** Freeze a jet between thresholds and represent each proposed edit by a multiset of integer depth changes. Use the solver to mask edits without a valid completion. The balanced three-leg obstruction distinguishes the exact mask from a scalar degree penalty. Record illegal-prefix rate, number of reachable profiles, actual channel changes and task accuracy. If downstream behavior depends on line orientation, retain the flags as well as the depth state. A return to degree zero with nonnegative jet depths restores the trivial jet, while feature values require their own transport check.
3. **Combine the tests at their common interface.** Use an isometric state update inside each constant interval and a certified profile transition at a leg. Audit drift and signed leg weight as separate quantities. A zero weight sum cannot rule out metric distortion or recover erased information. This is an experiment design. No neural benchmark, speedup, or equivalence of the two source definitions is claimed.

## Certification boundary

The certification covers the stated finite theorems, the proofs of the reductions above, the exact witness computations, and the compiled Lean interfaces. The variational analysis, passage from real dilations to finite orbits, and classification of incidence strata are mathematical proofs in this report. The Lean file proves the fixed-point implication, a concrete algebra realization, and the rank-table and orbit conservation laws. It does not formalize the entire real optimization or flag-variety theory. Neither the oracle nor Lean replays the large source development.

# VERDICT: DOOR4_EXTREMAL_RIGIDITY_CERTIFIED
