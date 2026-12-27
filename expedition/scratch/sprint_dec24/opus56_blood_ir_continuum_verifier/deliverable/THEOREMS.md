# Soundness of the continuum verifier

## 1. Compiler design and trust boundary

The reference is the local checkout of `anomalyco/blood` at `cd1b721094e2093fb9067fa1cf29c6a4520625bc`. Its mid-level IR is named BIR.

| Source at that revision | Design carried over |
| --- | --- |
| [compiler/prove/verify_bir.blood, lines 7 to 29](https://github.com/anomalyco/blood/blob/cd1b721094e2093fb9067fa1cf29c6a4520625bc/compiler/prove/verify_bir.blood#L7-L29) | Distinct inference and checking modes, with structural and proof failures distinguished |
| [compiler/prove/bir/cfg.blood, lines 21 to 62](https://github.com/anomalyco/blood/blob/cd1b721094e2093fb9067fa1cf29c6a4520625bc/compiler/prove/bir/cfg.blood#L21-L62) | Reachability by depth-first traversal and reverse postorder ranks |
| [compiler/prove/verify_bir.blood, lines 105 to 131](https://github.com/anomalyco/blood/blob/cd1b721094e2093fb9067fa1cf29c6a4520625bc/compiler/prove/verify_bir.blood#L105-L131) and [lines 194 to 216](https://github.com/anomalyco/blood/blob/cd1b721094e2093fb9067fa1cf29c6a4520625bc/compiler/prove/verify_bir.blood#L194-L216) | Build structural facts before numerical reasoning, then check proof obligations |
| [compiler/prove/domain.blood, lines 1 to 36](https://github.com/anomalyco/blood/blob/cd1b721094e2093fb9067fa1cf29c6a4520625bc/compiler/prove/domain.blood#L1-L36) | Maintain abstract facts about values while walking a typed graph |

This implementation uses block-local SSA, real parameters and explicit edge arguments. It adds real enclosures, search by widening and narrowing, and an independent checker. Blood's ownership, memory, machine-integer and code generation rules are outside the model. The audit findings concern this Python implementation.

**Main theorem.** If the checker accepts, every finite execution of the embedded map from its initial set enters only declared non-null states, avoids traps and executes every division with a nonzero denominator. All listed claims hold on their stated regions under the semantics below. For a flow, acceptance proves definedness and the listed pointwise properties on its region. Sections 5 and 6 give additional hypotheses for trajectory conclusions.

The proof assumes the Python runtime, exact integer and Fraction operations, and faithful interpretation of the serialized program. The arguments below are mathematical proofs of the rules. Implementation tests provide additional evidence. No proof assistant has verified the Python source.

## 2. Intervals and finite covers

For a fixed invertible rational matrix $W$, write $X(W,B)=\{x:Wx\in B\}$. Concretization maps a box to this set and bottom to the empty set. With extended **real** endpoints, the coordinate hull of $WS$ is left adjoint to concretization. Indeed, each coordinate hull is contained in its interval exactly when every point of $S$ satisfies the corresponding bounds. The empty hull is bottom. Arbitrary real sets need not have a least rational enclosing box, as a singleton with an irrational coordinate shows. The implementation needs only enclosing rational approximations.

**Interval lemma.** For every concrete operand in the input intervals, the evaluated result belongs to the output interval, provided division checks succeed.

* Addition and negation follow from order and order reversal. Subtraction composes the two. Bilinearity puts the extrema of a product of bounded intervals at the four corners. Squaring one register permits lower bound zero when the interval crosses zero.
* Unbounded products follow by taking limits of bounded truncations. A zero factor contributes zero even at an unbounded endpoint. The checker can conservatively use the whole line for a product with no usable form. Infinities represent missing bounds, never real inputs.
* Division rejects any denominator interval containing zero, including either endpoint. Otherwise inversion reverses the endpoints. An infinite endpoint contributes the limit zero.
* Join is the coordinate hull and meet is intersection. For grid denominator $m=2^g$, rounding a lower bound down to $\lfloor m l\rfloor/m$ and an upper bound up to $\lceil m h\rceil/m$ preserves enclosure. Small denominators may stay exact.

For each bounded axis with positive split count $k$, cell $j$ has endpoints $l+(h-l)j/k$ and $l+(h-l)(j+1)/k$ for $0\le j<k$. Adjacent closed cells meet and the first and last endpoints are exact. An unbounded axis stays whole. A singleton may be kept whole. Cartesian products cover the box, including faces. The checker verifies $W W^{-1}=I$ exactly, so mapping cells through the supplied inverse covers the whole state. The initial set is defined directly as an image under the supplied initial matrix.

## 3. Affine arithmetic and guards

**Joint enclosure lemma.** For every concrete execution within a cell there is a single assignment of all noise symbols in $[-1,1]$ that represents all its affine registers simultaneously. Each register also satisfies its interval. Therefore intersecting an interval with the marginal affine range preserves every feasible value.

A bounded independent coordinate or input starts at its midpoint with one fresh symbol of half-width. Constants have no noise. Negation, addition and linear combinations act exactly on coefficients. For $a=a_0+\sum_i s_i e_i$ and $b=b_0+\sum_i t_i e_i$, the linear coefficients of $ab$ are $a_0 t_i+b_0 s_i$. The residual decomposes as

$$
\sum_i s_i t_i e_i^2 + \sum_{i<j}(s_i t_j+s_j t_i)e_i e_j.
$$

Since $e_i^2\in[0,1]$, add $\frac12\sum_i s_i t_i$ to the center. The remaining error is covered by a fresh symbol of radius

$$
\frac12\sum_i |s_i t_i|+\sum_{i<j}|s_i t_j+s_j t_i|.
$$

Both the diagonal shift and the mixed terms matter. For inversion on a bounded zero-free interval, put $s=1/\max(l^2,h^2)$. Then $g(x)=1/x+sx$ has derivative $s-1/x^2\le0$. The exact reciprocal is $-sx+g(x)$, so the midpoint and half-width of the two endpoint values of $g$ give the correction and a fresh remainder. Each fresh symbol can realize the actual residual without changing previous symbols. If no form is available the interval lemma suffices.

**Guard lemma.** To take $a\le b$, write $d=a-b=c_0+\sum c_i e_i$. A strictly positive lower bound rules out the edge. For $a<b$, a zero lower bound also rules it out. Otherwise every feasible assignment with $c_i\ne0$ satisfies

$$
\operatorname{sign}(c_i)e_i\le(\sum_j|c_j|-c_0)/|c_i|-1.
$$

This follows by minimizing the other terms. Intersect each cut with the noise cube, then recenter and rescale each surviving coordinate consistently in every live register. The resulting product may admit extra points. Taking the closure of a feasible strict guard is safe. For the opposite arm, exchange operands and toggle strictness. The checker may omit refinement on unbounded operands. The solver also intersects a compared operand with the bound supplied by the other operand.

## 4. Induction over control flow

Structural checking establishes fresh definitions, real operands, typed terminators, complete edge arities, effect declarations and marked reachable back edges. The checker recomputes exit ranks with its own iterative traversal. Each cell receives a new noise supply. Induction over instructions using Sections 2 and 3 proves enclosure of every register, including those that never appear in an edge.

Let $F^\#(X)$ join the initial image with every feasible edge image in the target coordinates. The checker tests each contribution separately. A null destination requires an infeasible edge. A non-null trap is rejected. Blocks with no successors still execute their instructions. Consequently $F^\#(X)\subseteq X$ implies the main theorem for maps by induction on path length. This also proves the range claims for every reachable visit. A recorded non-null state need not be reachable.

The solver schedules by reverse postorder. Delayed threshold widening only enlarges a joined box. A narrowing proposal intersects the old state with an outward enclosure of its image and is rolled back on failed rechecking. The final induction check and independent replay make soundness independent of search precision, global monotonicity of heuristics or discovery of a least fixed point.

## 5. Slopes and quadratic decrease

**Slope lemma.** A computed row $S_r$ satisfies $r(x)-r(y)=S_r(x-y)$ for the represented pair. At equal evaluation points the differentiation rules give the Jacobian row. Parameters start at unit rows and constants at zero. Linearity is immediate. The two nonlinear identities are

$$
S_{fg}=f(x)S_g+g(y)S_f,\qquad
S_{f/g}=\bigl(S_f-(f(y)/g(y))S_g\bigr)/g(x).
$$

Expanding both differences proves the identities. Division requires definedness at both evaluations. An independent input has no slope. When $f(y)=0$ exactly, $S_{fg}=g(x)S_f$ suffices even for an uncertain $g$. The symmetric case is identical. No unknown row is replaced by zero. A requested partial derivative is bounded on every cell. The checker rejects slope and quadratic claims on branching blocks.

Let $V(e)=e^T P e$. The checker verifies symmetry and strictly positive leading principal minors of $P$, hence positive definiteness by Sylvester's criterion. It encloses determinants by cofactor expansion. It requires **every** nonempty principal minor of the appropriate symmetric matrix to have nonnegative lower bound, which implies positive semidefiniteness for every represented matrix.

| System | Matrix required to be positive semidefinite | Consequence |
| --- | --- | --- |
| Map | $\kappa P-\gamma I-S^TPS$ | $V(f(x)-f(y))\le\kappa V(e)-\gamma\lVert e\rVert^2$ |
| Flow | $-(S^TP+PS)-\gamma I$ | $\dot V(e)\le-\gamma\lVert e\rVert^2$ |

Here $e=x-y$, $\gamma\ge0$ and $0\le\kappa\le1$. The defaults are zero and one respectively. Maps require $\gamma>0$ or $\kappa<1$. Flows require $\gamma>0$ and omit $\kappa$.

With `at`, the checker verifies membership and the fixed point or zero field exactly, then substitutes the anchored slope into the quadratic form. Without `at`, integrate the Jacobian along the segment between two points of the convex region. The flow inequality is linear in the Jacobian. For maps, convexity of $v^TPv$ bounds the quadratic form of the integral by the integral of the quadratic forms. A choice uses the same edge for both points. In particular, T04 gives contraction along a common word. Distinct words need not converge to each other. Independent disturbances cannot simply be equated.

## 6. Barriers, trapping and model assumptions

**Face test.** At a finite lower face of coordinate $w x$, the checker requires $w f(x)\ge0$ everywhere on the face. At an upper face it requires $w f(x)\le0$. At corners all active conditions hold. These are exactly the tangent-cone conditions for the transformed box. For a deterministic locally Lipschitz field, Nagumo's theorem gives forward invariance throughout the solution's existence. Rational fields with denominators separated from zero are smooth locally. Compact trapping gives forward continuation. An unbounded trapping region alone does not exclude finite-time escape.

**Sublevel test.** For $V(x-x_*)\le L$ with $L>0$, Cauchy-Schwarz in the $P$ metric gives $|w(x-x_*)|^2\le LwP^{-1}w^T$. The checker verifies the inverse and compares this bound to every squared finite face margin after checking membership of the center. The entire ellipsoid lies inside the region. Strict decrease keeps it there and implies attraction, since $V(e)\le\lambda_{\max}(P)\lVert e\rVert^2$. For T13 through T15 the certified basin estimates are these sublevels. The surrounding boxes only delimit the local checks.

T13 uses $\sin x=x(1-x^2/6+t x^4/120)$ with $t\in[0,1]$ on $|x|\le2$. For nonnegative $x$ the alternating sine series has decreasing term magnitudes there, so the remainder after the cubic lies between zero and the quintic. Oddness handles negative $x$ and zero is immediate. The polynomial family is checked for every allowed input. The series argument connects it to actual sine outside the checker. T17 concerns the supplied dimensionless rate equation. Neither that physical interpretation nor the origins of the other recurrences are inferred by the IR.

## 7. Where intervals lose precision

With the published splits, coordinate intervals certify 11 systems and the affine solver certifies 18. The comparison includes basis choice. The suite also retries the affine solver with identity bases and the interval solver on finer grids.

| System | First interval obstruction | First successful interval split per axis among those tried |
| --- | --- | --- |
| T04 | Sum in $[0,3]$ instead of the singleton 1 | Neither 1 nor 4 |
| T06 | Lower bound $-9/2$ on the nonnegative residual | None of 4, 8, 16 |
| T09 | Next value can enclose $-27/32$ | 8 |
| T10 | Determinant lower bound $-7919/5308416$ | 48 |
| T11 | Determinant lower bound $-23/72$ | 48 |
| T12 | The enclosure of $x$ widens to the full line | None of 1, 2, 4 |
| T16 | Determinant lower bound $-49/400$ | 16 |

For T04, $x+y+z$ is a basis coordinate. Each branch maps it to $(x+y+z+1)/2$. The certificate preserves that plane and bounds $x,y$ individually. The box in these coordinates can contain negative $z$, so the table makes no separate positivity claim for $z$.

T06 isolates dependency inside one expression. On $r\in[0,1/4]$, independent evaluation of $5(6+4r)-6(5+3r)$ gives $[-9/2,5]$. The shared affine coefficient cancels to $2r$, giving $[0,1/2]$. Every positive-width first cell starting at zero gives a negative interval lower bound for the unreduced expression.

T12 isolates repeated wrapping. With symmetric coordinate radii $a,b$, the first update requires $a\ge a+b/2$, impossible for $b>0$. The certified coordinates are $x+5v/4$ and $4x/3$ with radii $9/4$ and 3. In that basis the update matrix has rows $(13/20,-33/160)$ and $(8/15,3/5)$, which give image radii $333/160$ and $3$. T04 and T12 both fail with an identity basis even with affine transfer. These results concern the specified encodings and proof rules. They establish no general limitation of interval methods or formal proof systems.

## 8. Round 3 regression evidence

The original suite and standalone checker both exited successfully. The original 145 mutants were all killed. The following additional tests exposed gaps. Each test changes only the indicated property unless otherwise specified.

| Reproduction | Before | After |
| --- | --- | --- |
| Apply `Config(split={"loop":[0]})` to the golden map on $[-1,1]$ and claim $x=42$ | Solver returned `proved` despite the pole and false range | Both exact modes reject with `bad cell cover`. The checker already rejected zero counts. |
| Replace the T01 loop label with null, leaving the inductive state intact | Checker accepted 3 claims. The earlier forgery failed on state inclusion and masked the missing check. | `undeclared back edge` |
| Replace the T04 terminator by `["choice"]` and remove explicit claims | Checker accepted 0 claims | `empty choice` |
| Give T01 two upper bounds for the first claim, first `"0"` then `"2"` | Checker accepted the last value | `duplicate object key` |
| Use `false` as T01's derivative index or upper derivative bound | Both accepted as zero | `bad bound fields` or `expected rational literal` |
| Add a range on synthetic block `pre`, or put NaN in the program name | Accepted 4 or 3 claims respectively | `bad claim block` or `nonfinite literal` |
| Call the solver's `span(0,1)` or checker's `var(0,1,...)` directly | Binary float midpoint and radius 0.5 | Both are Fraction values $1/2$. JSON replay already passed rational endpoints. |
| Give the solver `const(0.1)` | Silently used $3602879701896397/36028797018963968$ | `IRInvalid`. Exact builders also reject foreign block handles. |
| Use golden-map precondition $(2,1)$ as an ordered pair of endpoints, input bounds $(3,1)$ or a `halt` terminator | Each returned `proved` with no claims | Structural rejection in all three cases |
| Use slope index $-1$ on T01 or add $\kappa=0$ to the T17 flow inequality | Both returned `proved` | `bad slope index` or `bad quadratic parameters` |
| Test the golden map with initial set $\{2\}$, pair $(2,1)$ and $\kappa=1/10$ | The witness harness returned true for an inadmissible second point | It returns false. Both endpoints and anchored centers are checked. |
| Count sampled secants at coincident points | 41,100 reported checks included 672 skipped comparisons | 40,428 executed register and secant comparisons, plus guard and rounding tests |

The rotation control now explicitly bounds both coordinates to the initial square so a larger region cannot change the face claim. The first expanded run killed 161 of 163 mutants. Two mutations that removed endpoint ordering checks still failed downstream. Requiring structural rejection for both malformed programs killed those two mutants. The final battery also tests join, widening, rounding, guard equality, endpoint division and undefined operands directly. This removed reliance on the original four CPU timeouts and four battery crashes. The checker tests include diagnostic checks, so a rejection for the wrong reason can also kill a mutant.
