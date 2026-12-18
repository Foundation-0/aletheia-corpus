# Erdős #1082(i) · A stronger uniform bound and a sharp limit for the previous argument

**18 December 2026 · Partial result.** Let \(P\) be a set of \(n\ge4\) distinct points of the Euclidean plane with no three collinear. Write \(D(P)=k\) for the number of positive distances among all unordered pairs. The [new proof](PEEL.md) gives
\[
 \boxed{\displaystyle D(P)>\frac{79}{234}n
   =\left(\frac13+\frac1{234}\right)n.}
\]
Equivalently \(k\ge\lfloor79n/234\rfloor+1\). This is an increase of \(149/117000\) in the uniform coefficient over \(1009/3000\). At \(n=234\) the old bound gives 79 and the new one gives 80. The proof requires **no unrefereed preprint**. All inputs to the general bound are proved here, including the hull inequality, integer rounding and the second-largest-distance lemma. The original \(1009/3000\) result also becomes independent of the rounding preprint.

The coefficient is about \(0.337607\), below \(17/50\). The [conjectured half-bound](https://www.erdosproblems.com/1082) for arbitrary \(P\) is still open in this work. At \(n=20\) we still get only seven. There is no claim to settle the pinned question, to have optimized the new method, or to have established worldwide priority. The proofs have computational and internal mathematical checks. They have not had independent human refereeing.

## Why the bound moved

| Argument | Uniform consequence | Evidence |
|---|---:|---|
| Previous 16 large-order thresholds and finite table | \(k>1009n/3000\) | [Baseline](../full_solve_1082_astra/hull/BOUND.md) |
| Exact ceiling of the prior numbered scalar inequalities | \(k\ge36n/107\) | [75 tests and a matching witness](CEILING.md) |
| One new four-point inequality in the earlier count | \(k>106n/315\) | [107 tests and proof](OPTIMIZATION.md#3-a-single-geometric-inequality-already-breaks-this-ceiling) |
| Successive removal of a point farthest from the current centroid | \(k>79n/234\) | [Six rows, 160 tests](PEEL.md#6-six-rows-suffice) |

**The old coefficient was a stopping choice.** The original integral had slack, and the bounds on the finite orders could be tightened. The [optimization analysis](OPTIMIZATION.md) gives the local incidence LP, an exact finite minimax LP for each order with conditional weights, its dual and a new row-cost LP. At \((n,k)=(107,36)\), ten nonzero excesses suffice to make the entire prior scalar system feasible at every threshold. Putting unit dual mass on this profile defeats any further reweighting of that system. The supremum \(36/107\) is for strict uniform inequalities, with equality allowed at the endpoint by the relaxation. It does not describe the asymptotic limit or the feasible region of actual point sets. Indeed the example cannot even satisfy the original row-by-row diameter vacancies. Keeping individual incidence cells would be a different optimization problem.

**Geometry beyond the ceiling.** A four-point affine dependence shows that the six squared distances among four points of diameter at most one sum to at most five. This single fact lowers the cost of excess multiplicity in the weighted bound from \(3/2\) to \(5/4\), sufficient to cross the old ceiling. The larger improvement uses a different choice of targets. At every step keep all apices, scale the remaining maximum radius to \(1/2\) and discard a farthest target. Earlier deletions stay far enough from the moving centroid to control the projection matrix. Only the actual negative radial error is needed in its trace. Four supporting lines for the integer row cost then force the removed point to consume a specified part of the **original** budget. The accumulated charges leave too little for the surviving rows. For the first two order classes we use [a separate geometric lemma](SECOND.md) that at most one interior point can have three neighbors at the second-largest distance.

The path through the main proof is [UPSTREAM §§2–3](UPSTREAM.md#2-the-convex-hull-inequality-with-proof), [SECOND](SECOND.md), [PEEL](PEEL.md) and [tails.tsv](tails.tsv). Neither the previous small-order classifications nor the other special families enter this proof.

## Referee follow-up

I used the [prior report](../full_solve_1082_astra/REPORT.md), its [numbered proof](../full_solve_1082_astra/hull/BOUND.md), the [blinded audit](../../v2_audit_1082_report.md) and [receipt](../../v2_audit_1082_receipt.txt). These files remain unchanged.

* **G1.** [SMALL.md](SMALL.md) proves the half-bound for every finite subset of a nondegenerate real hyperbola, including both branches and \(n=8\). Four successive points on one monotone chain would give either four roots of a circle-intersection quartic with impossible product or a parallelogram centered at the origin. In the latter case the two chains supply two antipodal pairs at the shortest distance, also impossible. The small planar cases are proved directly.
* **G2.** Both the [PDF](https://arxiv.org/pdf/2611.25148) and [TeX](https://arxiv.org/src/2611.25148) of Ágoston–Bhowmick v1 were readable. [The audit](UPSTREAM.md#4-independent-audit-of-the-arxiv-argument) checks Theorem 1, including its auxiliary lemmas. No error was found. The [HAL PDF](https://hal.science/hal-05864246/document) was also readable. [UPSTREAM §1](UPSTREAM.md#1-sources-checked-on-18-december-2026) records Bhowmick's theorem, its uniform gain \(1/4400\), limiting gain \(1197/5000000\), and [source fingerprints](sources/retrievals.tsv). The HAL theorem statement and comparison were checked, without auditing the whole HAL proof. The approach builds on Bhowmick's defect and centroid ideas and the earlier all-apex argument.
* **G3.** [TORSION.md](TORSION.md) replaces the earlier two-circle §5. Its induction tracks the distinguished summand, unique representations, the odd cardinality of the difference set, a homomorphism to the reduced free coordinates and the surviving even-order element. It treats termination, lifting and both endgames. This special result still uses the cited Kneser and Kemperman theorems. The [two-circle proof without the center](../full_solve_1082_astra/algebra/TWO_CIRCLES.md) and its separate finite-field calculations are unchanged.
* **G4.** [Projection.lean](Projection.lean) ports all three previous real scalar lemmas to ordered rings with denominators cleared. The [new build](lean.sh) uses the pinned [Lean 4.36.0 toolchain](lean-toolchain), standard library only, with relative paths. Its optional legacy mode rechecks the prior tail and chain modules with that port. There is no Mathlib worktree dependency.

## Neighbor excavation

Under the additional assumption of [#98](https://www.erdosproblems.com/98), no four on a circle, the incidence excess is zero. The immediate transfer gives \(k>13n/36-1/3\). A further inequality for three signed projections improves it to
\[
 k>29n/80-1/3.
\]
The proof needs only that no point sees four other points at one distance, in addition to no three collinear. The result improves the explicit linear coefficient in [McKenna's bound](https://aixiv.online/abs/2610.02806) over its stated range. Superlinear growth remains unproved. [NEIGHBORS.md](NEIGHBORS.md) includes the proof, comparison and the reasons no direct improvement was obtained for #90, #93, #96, #1083 or #217.

## Reproduction and scope of verification

Run from this directory with Python 3.10 or later, GNU coreutils, Bash and the pinned Lean toolchain available through elan.

```bash
bash replay.sh
bash lean.sh
bash lean.sh --legacy
```

The first two commands use only files here. The optional third uses the adjacent original proof tree for the two unchanged Lean sources. Each numerical or compiled helper runs synchronously under `timeout -k 5` with an explicit time limit. Builds use a newly created relative directory and clean it on exit.

**Exact arithmetic.** [rational.py](rational.py) substitutes fractions in the displayed formulae, including unscaled variables for the dual. [integer.py](integer.py) checks integer polynomials after clearing denominators. They have separate readers and calculations, no shared solver code and no imported project modules. They share the written mathematics and certificate data. The two implementations independently check a common mathematical reduction. The integer implementation's author had seen exploratory calculations in the earlier ceiling analysis.

Both check [the ceiling](ceiling.tsv), all 11 witness cutoffs, [the four-point refinement](affine.tsv) and [the new bound](tails.tsv). [Expected results](expected.log) are byte-identical on both sides and in isolated, optimized and warnings-as-errors modes. [Controls](controls.py) reduce each of the 160 new radii by one grid unit in turn, then reduce the final charge in each of six rows to one unit. Both implementations reject all 166 changes per mode. The accepted originals serve as positive controls. The audit compares embedded Lean data with the tables and checks for proof holes, numerical floats, bare Python assertions and bytecode caches. See [verification.log](verification.log).

One way to find the new table is to scan increasing integer numerators of \(L\) on the stated grid until (14) holds. Round the maximum in (15) down to the same grid, cap it by the previous charge, subtract the new mass and stop at (16). Validity depends only on the accepted entries. No search monotonicity is assumed.

**Lean 4.** [Current checker log](lean.log) and [legacy checker log](legacy.log) record successful fresh kernel replays. There are no proof holes. The arithmetic tables reduce in the kernel. The general lemmas use only standard Lean axioms.

| Module | Coverage |
|---|---|
| [Ceiling](Ceiling.lean) | The 75 original tests, 11 simultaneous assignments at the first cutoffs and 107 affine-refinement tests |
| [Projection](Projection.lean) | The earlier scalar projection, endpoint and interval implications with no external imports |
| [Scalar](Scalar.lean) | From the cleared (10)–(12) to (13), the shifted contradiction from (14), then the four conclusions (15) from the row supports |
| [Tail](Tail.lean) | Kernel checks of all 160 entries and terminal budgets, prefix induction, case split and \(79n<234k\) conditional on rounding and the stated geometric inputs |
| [Neighbor](Neighbor.lean) | The triple projection inequality and the scalar implication for #98 |
| [Verify](Verify.lean) | One import closure for the fresh checker |

To interpret `Tail.feasible`, use the floor of 100000 times each normalized cost in the first five groups. In the last group use the floor of 100000 times the minimum height on each block. Extend the deletion order arbitrarily if only one point remains. For every prefix the sum of rounded charges is no larger than the true mass, and (8) plus the remaining-row bound gives the cap in units of \(1/(N^2 M\cdot100000)\). For any proposed prefix lower bound, the step test proves the next integer charge by §§4–6 of [PEEL](PEEL.md). A block straddling a deletion boundary uses the previous block's lower bound as well. In the first two groups the transfer of the cap to \(N\) holds at every prefix, since \(B_d(n,i)/n\) is nondecreasing on admissible orders, including the transition from zero. The six implications in `Tail.inputs` give the ranges in which this argument is needed.

**Limit of formalization.** The point-set geometry, the translation between real inequalities and the integer encodings, the supply of the geometric hypotheses to the Lean lemmas, the all-order interpretation of the old ceiling and the two special-family proofs remain written mathematics. There is no end-to-end formal proof of the point-set statement. The unconditional claim concerns dependencies of the written proof.
