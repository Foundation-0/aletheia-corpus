# Statement, sources and traps for #352

Checked on 18 December 2026. The three requested records agree with the [problem page](https://www.erdosproblems.com/352).

> Is there some $c>0$ such that every measurable $A\subseteq \mathbb{R}^2$ of measure $\geq c$ contains the vertices of a triangle of area 1?

The source comparison in [logs/sources.log](logs/sources.log) was made with [compare_sources.py](compare_sources.py). It uses rank 5 of the JSON, section 5 of the Markdown, key 352 of the extracted JSON and fresh HTML downloads in [refs](refs/). All 17 discussion posts match the local capture. The [discussion](https://www.erdosproblems.com/forum/thread/352) and its [alias](https://www.erdosproblems.com/forum/discuss/352) have the same content. The [claims tab](https://www.erdosproblems.com/forum/thread/352/proof-claims) and local exposition list were empty. A forum search alone missed a relevant public proof.

## Resolution and prior work

* A [December claim record](https://erdosproblems.ai/wiki/problems/discrete_geometry/E0352/claims/2026_12_03_humanfia) led to [HumanFIA's Lean project](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3). [Kovač's research page](https://web.math.pmf.unizg.hr/~vjekovac/research.html) also credits HumanFIA. The [source snapshot](humanfia/erdos/erdos_352-lean4.35.0-rc3/README.md) bears Ziyang Qin's 2026 copyright notice and Apache 2.0 license. We rely on the mathematical proof and replay, independently of the catalogue label. No priority claim is made here.
* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/352.lean) uses a Borel hypothesis and ordered area. The substantive formal bound is the stronger completed-measure theorem in [PrescribedArea.lean](humanfia/erdos/erdos_352-lean4.35.0-rc3/Erdos352/Geometry/Euclidean/Triangle/PrescribedArea.lean). [Literal352.lean](formal/Literal352.lean) specializes it to the exact non-strict threshold with the absolute coordinate determinant divided by two. A nonzero determinant forces distinct noncollinear vertices. Changing orientation only changes the sign.
* [Erdős 1978–79, pp. 122–123](https://www.renyi.hu/~p_erdos/1978-40.pdf#page=10) asks the strict version, gives the infinite measure case and the open disk example. The portal also cites Er81b p. 30, Er83d p. 323 and Va99 2.47. [Mauldin 2002, §1](https://sites.math.unt.edu/~mauldin/papers/no123.pdf#page=2) discusses Steinhaus, unbounded positive measure, compact reduction and disjoint equal-radius balls. Its Theorem 1.3 with Freiling gives a triangle of area **greater than** one for outer measure above the disk value. Convexity allows the base to shrink continuously. The exact equality conclusion for arbitrary disconnected sets requires a separate argument.
* [Mauldin 2013, §5](https://sites.math.unt.edu/~mauldin/papers/no153.pdf#page=7) uses strict measure comparison. Problem 5.2 requires one constant uniform in the number of convex interiors. The text discusses the disk bound through three interiors. The candidate is $4\pi/(3\sqrt3)=4\pi/\sqrt{27}$. The open disk at equality excludes that particular non-strict threshold. For compact convex sets at equality one can dilate by factors tending down to one, use the strict case on the dilates, and take convergent triples by compactness. For general compact sets and arbitrary open sets our uniform bound applies directly.
* For the qualitative existence question alone, inner regularity reduces arbitrary Lebesgue sets to compact subsets with a small loss at the threshold. Any compact avoider has a positive minimum of the absolute difference from area one on its compact cube of triples. Small bounded neighborhoods still avoid, by uniform continuity on a fixed larger compact cube. A finite cover by equal balls or by fine grid squares therefore preserves avoidance. A maximal separated subset yields disjoint smaller balls with at most a constant loss in total measure by the enlarged cover. These reductions are optional. The proof uses actual compact subsets and never takes an exact vertex from a null modification.
* [Bulj–Kovač, Theorem 2](https://arxiv.org/abs/2605.30033) gives $O(R^2(\log\log R/\log R)^{1/2})$ for avoiders in a square of side $R\ge10$. [The working report](https://www.erdosproblemaday.com/report/352) treats finite lattice values through 26 and an obstruction to one fixed coloring for all orientations. The [GCL discussion](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0352/) calls attention to the endpoint. None of these numerical tables, asymptotic density bounds, or informal reductions is an input into the proof.

## Forum audit

The identifiers below refer to the [17 posts](https://www.erdosproblems.com/forum/thread/352). The notes distinguish reported computations from the estimates verified here.

| Posts | What they contribute |
| --- | --- |
| 2381 | Earlier Erdős sources and the two Mauldin papers. |
| 2386, 2391 | Equal disks and dyadic squares. A lattice test for just one exact determinant value loses the perturbation margin. |
| 2395, 2429 | [Koizumi's precise model](https://jkoizumi144.com/notes/erdos352.pdf) and a caution about transferring intuition from simpler models. |
| 2505, 6754 | Alexeev's examples to 27, extended by Kitamura through 40 as lower witnesses. These finite claims are unnecessary here. |
| 6750, 6806 | The all-low Blaschke–Sas and Pick argument and the fixed-diameter graph relaxation. The color bound used there treats only some triples and the reported runs reach 7. |
| 2394, 2430 | Relative-window toy model and horizontal-base slices, with divisibility effects. |
| 6727, 6732 | Announcement of the square-dependent density theorem and acknowledgment. |
| 2476, 2477, 2485, 2491 | Radius, proposed extremal constant, bounded-area examples of growing diameter, Sas and the convex-union results. |

In Koizumi's integer model set $D_2=\max\|p_i-p_j\|^2$ and $A_2=|\det(p_2-p_1,p_3-p_1)|$. The symmetric gap condition is exactly $(A_2-2N)^2>4D_2$ because both sides before squaring are nonnegative. Repetition forces pair distances strictly below $N$. Section 6 of the proof deduces a uniform linear bound by thickening every site. It covers mixed configurations, permits repeated centers, and handles zero diameter separately.

## What happens to potential counterexamples

A full strip, infinitely long tube of positive measure, or any unbounded positive-measure set is covered by the slice argument in §6. Individual curves with zero planar measure cannot give the required mass. Unions with large enough mass are covered regardless of their geometry. In particular a family of bounded disconnected counterexamples of mass tending to infinity is impossible. Ordinary two-dimensional Steinhaus gives differences near zero without control of the common base point needed for three vertices. The separate [fixed-pin calculation](pinned/determinant.md) makes this issue quantitative. The main proof instead sums over pairs and uses the line disjointness forced by exact avoidance.
