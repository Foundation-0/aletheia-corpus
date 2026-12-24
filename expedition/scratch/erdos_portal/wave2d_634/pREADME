# Reducing the classification of triangle counts

**Denis Paliy · AI-assisted research · 13 December 2026**

For which positive integers $N$ can some triangle be dissected into $N$ congruent triangles? Both the tile and the target may vary. Reflections and T-junctions are allowed.

**Status.** The classification by explicit parameter ranges remains open. These are manuscript proofs with reproducible integer checks. They have not been peer reviewed or formalized in Lean. The classification, rationality and geometric inputs are identified separately. No priority is claimed.

## Main results

* [Infinitely many tile shapes](INFINITE.md) occur exactly for squares and twice squares. At all other counts at most $O(N^3)$ shapes occur. The proof obtains seven angular relations at rank one and a bounded list at rank two. [Exact table check](angle_catalog.py).
* [Whole sides](SHAPES.md) reduce each map to at most two side equations and two angle equations. A [weighted cycle separator](SEPARATOR.md) gives a theoretical $2^{O(\sqrt N)}$ decision bound for the original problem without a shape classification input. [Map controls](banks.py) · [Shape extraction](forms.py).

* [Scale five](DOUBLE_FIVE_CUT.md) now requires $2f\ge3e$ in both isosceles rows. The [isolated divisor theorem](ISOLATED.md) shows that this eliminates the last representation for a set of integers of the same order of growth as the entire previous residual set.
* [Fourth term for the census](GAPS.md) computes the leading correction for the accepted counts, identifies the contribution of W at scale three, and counts the integers excluded at the quartic step. The [check](gap_check.py) certifies the numerical gap comparisons and reproduces the finite counts through one million.
* [W at scale three](W_REMAINDER.md) excludes every filling of the remainder after the first two pieces, in arbitrary directions, for $1/2<e/f<2/3$. Any successful tiling in this range must change the initial decomposition.
* [W after the first cut](W_NOTCH.md) gives an exact criterion when all remaining tiles use the same two directions for their $a,c$ edges. No rearrangement within this class reaches the undecided W scale for $e>f/2$ and $f-e\ge2$. The [checker](w_notch_check.py) compares 855 small covering problems and tests 115,835 cuts.
* [Three-term spectrum](SPECTRUM.md) gives an asymptotic for the actual tile counts $N\equiv2\pmod4$, and for the counts accepted by the census over all integers. For the full spectrum it separates two unknown terms with an error $O_\varepsilon(X/(\log X)^{1-\varepsilon})$. The [constant check](spectrum_check.py) independently recovers the prime tests on 18,242 squarefree integers.
* [The divisor test](DIVISOR.md) gives matching bounds for the number of integers left by these filters, uniformly in the scale through $X^{1/5}$. At scale five the [comparison](divisor_check.txt) finds 2,534 residual integers through one million, including 495 with an odd squarefree coefficient, both rows at one pair and no other surviving family.
* The [quartic bound](../beta2/QUARTIC.md) for beta at scale two forces $4e^4-11e^2f^2+4f^4>f(2f^2-e^2)$. It removes [208 additional counts](../beta2/quartic_check.txt) through one million and [a positive proportion](../beta2/FOUR_PRIME.md) of the counts $4p$ for prime $p$.
* [Beta scale two requires $3e<2f$](../beta2/TWO_THIRDS.md). The proof separates two components along the apex walk and uses the [three-index lemma](../beta2/THREE_INDICES.md). The [first inner ray](../beta2/ONE_RUN.md) has at most two runs of $b$ through the $f$-th such edge for $e/f>(\sqrt5-1)/2$.
* [An exact test for the notched region](BRICKS.md) allows parallelogram arrays in arbitrary orientations as well as the original triangles. [The complete parallelogram](CHART.md) always tiles in this frame when reflected triangles are also available. Removing the required corner is a separate question. [An exterior leaf estimate](THETA_LEAF.md) constrains theta tilings independently of the frame.

* [Double-angle scale three](DOUBLE_THREE.md) is impossible. [Scale four](DOUBLE_FOUR_FINISH.md) is also impossible. It uses [a second moment and a potential](DOUBLE_MOMENT.md) to exclude the remaining configurations. The [first two scale-five bounds](DOUBLE_FIVE_BAND.md) imply $5f\ge7e$. The proofs use cyclic labels for components of the tiling, an area bound and parity. [The budget check](check_five_band.py) reproduces the tables for scale five. Among the counts reached by the earlier filter, 4,212, 3,499 and 841 respectively lose their last representation. The [beta height bound](../beta2/HEIGHT_BOUND.md) and [border case](../beta2/EXACT_HEIGHT.md), together with [the signed descent](../beta2/DESCENT.md) and its [explicit margin](../beta2/MARGIN.md), remove another 2,241 across all scales, including 56 from the [earlier version](../beta2/LONG_RUN.md).

* The [first scale in Bonfioli’s theta band construction](THETA_FRAME.md) is given by a closed formula. For $f>e^2$ at most one theta scale is undecided for each coprime pair. The test also applies to alpha and adds 1,457 positive counts to the census.
* [Counting alpha triples](ALPHA_COUNTS.md) gives a three-term asymptotic for the parameter records missed by the notch and band constructions together. At scales $g\ge2$ there is a closed description of this exceptional range. [The checker](alpha_counts.py) tests the formula through $10^{12}$.
* Every tiling in the [first six families](DIRECTIONS.md) has edge exponent span at most $3(\lfloor N/(2b)\rfloor+E)$, with $E\le2$ determined by the exterior. At beta scale two the span is at most 33. In the [seven norm families](NORM_DIRECTIONS.md) a single cell can escape the minimum cost of $2c$ tiles. The full height span is at most $2+\lfloor N/(2c)\rfloor+\lfloor N/c^2\rfloor$. These bounds restrict possible tilings. The census below does not count extra exclusions for them.
* [Across all square classes](NORM_COUNTS.md), at most $O_\varepsilon(X/(\log X)^{1-\varepsilon})$ residual integers up to $X$ lie **outside two cases**. These are beta at scale two and the combined theta/double-angle test. The proof uses all representations of a real quadratic norm at the same count. It gives no exclusion for the exceptional integers.
* [F2 and F3](F2.md) admit **every integral scale $h\ge3$**, independently of the tile. At $h=2$ only one progression lies outside the construction. At $h=1$ we transfer the earlier F2 staircase to both F3 orientations. Together the constructions miss at most $O(X^{3/8})$ parameter records with count at most $X$ in these rows.
* [Fixed square classes](FIXED.md) give a sharper result for $N=dm^2$ with **fixed squarefree $d$**. Only finitely many F2 and F3 records escape the constructions. Across all thirteen rows an explicit divisor test disagrees with existence at most $O_{d,\varepsilon}(X^\varepsilon)$ times for $m\le X$, for each $\varepsilon>0$. The proof gives no effective last exception.
* [Group 1](GROUP1.md) gives unit extension for alpha, a split-prime bound for W and beta, and an exact criterion covering an infinite sector of integers. [Thresholds and external inputs](EXTERNAL.md) leave at most one scale per W tile and one threshold per coefficient for the union of theta and double-angle.
* The earlier [local test](LOCAL.md) gives an exact arithmetic decision procedure for any instance. It has a theoretical bound of $2^{O(\sqrt N\log(N+1))}$ times a polynomial in input bit length, with $N$ measured by value. [An equivalent coefficient formula](POLYNOMIAL.md) uses only finite arithmetic operations. Decidability for individual counts was already known. Neither method gives practical small-scale thresholds.

## The reduction for every count

The [classification and side formulas](../../uniform-reduction/PROOF.md) give the following finite test. First accept a sum of two squares, allowing zero, or three or six times a square. Otherwise enumerate **all** rows $N=Dh^2$ with positive integral scale $h$. The [generator](../../uniform-reduction/candidates.py) uses divisors and square tests to recover the actual tile and target in each row.

For the first six rows take coprime $0<e<f$, $b=f^2-e^2$, $Q=2f^2-e^2$, $P=3f^2-e^2$. For the remaining seven use coprime $a,b>0$ and integral $c$ with $c^2=a^2+ab+b^2$, except for E60 where $c^2=a^2-ab+b^2$. Put $p=a+2b$, $q=2a+b$. Keep both leg orders where they give distinct instances.

| Row | Coefficient $D$ | What can remain after the constructions |
| --- | --- | --- |
| W | $Q$ | At most $h=\lceil f/(f-e)\rceil$ for $2e>f$ and $f-e\ge2$ |
| Beta | $P$ | $(2h-1)e\ge f$, [$hb\ge f^2$](../beta2/HEIGHT_BOUND.md), $2\le h<f$, outside the construction window, [quartic bound](../beta2/QUARTIC.md) at $h=2$ |
| Theta | $b$ | First attainable scale for this coefficient, taking both rows together |
| Double-angle | $b$, $f<2e$ | $h\ge5$, $2f\ge3e$ for $h=5$ |
| Alpha | $bQ$ | First attainable scale, bounded by the theta seed |
| Other scalene | $QP$ | [All scales constructed](../../../docs/two-piece-construction.md) |
| E60 | $ab$ | Small scales |
| E120 | $ab$ | Small scales |
| F1 | $b(a+b)$ | Small scales |
| I120 | $bp$ | Small scales |
| F2 | $pq$ | Part of $h=1$ and one progression at $h=2$ |
| F3 | $3p(a+b)$ | Same bounds, with ordered legs |
| F4 | $q(a+b)$ | Small scales with $a\ge b$ |

Here “small” means below the sufficient bound $3(\lfloor\max(a,b)/\min(a,b)\rfloor+2)$ from the [norm-row constructions](../../../docs/square-class-tails.md). The bound can depend on the tile. The scale-one exclusions for W and beta use [Beeson–Roșu and the earlier reduction](../../2026-11-19/continuation/RESULTS.md). The [source notes](EXTERNAL.md) separate Bonfioli's results, the Harries and Zhang inputs and the deductions made here.

**Two remaining questions for a structural classification.** After the explicit positives and exclusions, determine whether any remaining Group 1 realization works, or whether any remaining norm-row realization works. These are alternatives for the *same integer*. A positive answer needs a single witness. A negative answer requires disposing of every surviving representation in both groups. One can bypass a difficult fixed-tile decision by constructing a different tiling at the same count. The exact local test can be used on either group, at high cost.

For an example where no search remains, take $N\equiv14\pmod{16}$ with $\gcd(N,15)=1$, and write $N=dM^2$ with $d$ squarefree. If any of $17,47,113$ divides $d$, then [the exact criterion](GROUP1.md#an-exact-all-branch-sector-with-one-prescribed-split-prime) is

$$
N\text{ occurs}\quad\Longleftrightarrow\quad
M>1\ \text{and no prime }q\equiv3,5\pmod8\text{ divides }d.
$$

Thus $238$ fails and $238\cdot7^2=11662$ works. The original counts $3431$ and $5063$ still have a scale-one F2 candidate each.

## Measuring the remaining cases

[The census](census.txt) takes every integer from 1 to 1,000,000 once. It uses the [November constructive tests](../../2026-11-19/nov19/global/decision.py), necessary boundary conditions, earlier unit constructions, the F2/F3 extensions, Bonfioli's beta band and the [apex bound](../beta2/BAND.md), followed by the double-angle tests and successive refinements of the beta walk. The last step applies the [optimized theta construction](THETA_FRAME.md). It deliberately leaves out individual decisions and other specialized tests. The reference tables are used only to check for conflicts.

| End of cumulative test | Constructed | Excluded | Undecided by this test |
| --- | ---: | ---: | ---: |
| Baseline | 230,387 | 538,664 | 230,949 |
| Boundary and construction window | 256,586 | 687,957 | 55,457 |
| Earlier unit constructions | 256,823 | 687,957 | 55,220 |
| F2/F3 extensions | 256,928 | 687,957 | 55,115 |
| Beta band | 256,928 | 688,927 | 54,145 |
| Beta apex | 256,928 | 694,663 | 48,409 |
| Double-angle scale 3 | 256,928 | 698,875 | 44,197 |
| Double-angle scale 4 | 256,928 | 702,374 | 40,698 |
| Double-angle scale 5 | 256,928 | 703,215 | 39,857 |
| Beta long run | 256,928 | 703,271 | 39,801 |
| Beta height | 256,928 | 704,764 | 38,308 |
| Beta border | 256,928 | 704,802 | 38,270 |
| Beta descent | 256,928 | 705,430 | 37,642 |
| Beta margin | 256,928 | 705,456 | 37,616 |
| Theta and alpha construction | 258,385 | 705,456 | 36,159 |
| Beta split | 258,385 | 705,465 | 36,150 |
| Beta two thirds | 258,385 | 705,512 | 36,103 |
| Beta quartic | 258,385 | 705,720 | 35,895 |
| Double-angle scale 5, refined | 258,385 | 706,128 | 35,487 |

The beta split eliminates the last representation at 188828, 197256, 445772, 471756, 525932, 846332, 900104, 955532 and 993404. Each of 205868, 498476 and 881996 loses one representation and retains another. The two-thirds stage removes another 55 representations. Of their counts, 47 lose their last option and eight still have a different pair. The quartic step removes 263 parameter records at 263 distinct integers. Of these, 208 lose their last option and 55 retain an alternative.

The apex bound excludes all remaining representations at [5,736 counts](../beta2/band.txt), including 3,833 from scale two alone. The F2/F3 steps give 105 additional positives **relative to this baseline**. Some are already known by other means. Even 15 remains in this deliberately restricted test. These numbers measure coverage of the chosen rules and cannot estimate progress toward a proof for every integer.

From the beta apex stage to the final row, the unresolved list falls by 12,922 out of 48,409. This change is relative to the rules in the table.

The [two cases in the global estimate](NORM_COUNTS.md#4-what-remains-at-the-level-of-counts) cover 25,654 of these residual integers. There are 6,499 with a beta representation at scale two and 19,155 with theta or double-angle. The sets are disjoint in this computation. The other 9,833 remain relevant. The estimate concerns the absolute size of this last set as the cutoff grows.

**Most useful next question.** Among the 35,487 residual counts, 11,812 have only beta left. For 6,484 of those, every surviving pair has $h=2$. Of those counts, 5,771 have a single surviving pair. Both counts use all the row filters, including the quartic bound. Determine exactly when the isosceles triangle with legs $2f^3$ and base $2e(3f^2-e^2)$ can be tiled by $(ef,f^2-e^2,f^2)$ for coprime $3e>f$, $2e^2<f(f-1)$ and $f>4$. The [quartic proof](../beta2/QUARTIC.md) further restricts this question to $e/f<0.656713$. The W exclusion does not transfer to this target. For comparison, only 29 residual integers have F2 alone. The scale-two beta problem forms part of [Bonfioli's earlier question](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L563-L592).

## Reproduce

Use Python 3.10 or later with assertions enabled. Run from this directory.

```sh
python3 -B theta_frame.py
python3 -B alpha_counts.py
python3 -B criterion.py 6720
python3 -B criterion.py 11662
python3 -B criterion.py 3431
python3 -B criterion.py --check
python3 -B group1_check.py
python3 -B f2_check.py
python3 -B cycles.py
python3 -B census.py | diff -u census.txt -
python3 -B winding_check.py | diff -u winding.txt -
python3 -B check_potential.py
python3 -B check_five_band.py
python3 -B check_five_cut.py
```

[criterion.py](criterion.py) reports a positive witness, an exclusion or a list of residual instances. The optional `--expand` flag uses the exhaustive pairing rule on the residual instances. Even tiny instances can exhaust practical resources. Interrupted expansions have no verdict. [cycles.py](cycles.py) tests direct expansion, a 322-face disk and an invalid rewiring. It does not implement the separator speedup or symbolic polynomial expansion.

[The potential checks](check_potential.py) test both parities of the second moment and the local inequalities on 3,479,803 refined labels. [The count comparison](winding.txt) cross-checks all representations of the 21,374 affected integers by divisor inversion. Run the winding check with `--list` and without the pipe to print the exclusions. [The direction checks](group1_check.py) cover 12,590 signed triples in the first group. In the second group they cover 332 primitive ordered tiles with $a,b\le400$, including 110 with composite $c$, checking 1,032 exterior triples and 71,000 line residues. The parameter checkers test the explicit arithmetic and sample layouts. [census.py](census.py) cross-checks two enumeration directions through 4,096 and compares decisions with older finite datasets. These checks cannot certify the general mathematical arguments. The external Lean developments were not rebuilt for this note.
