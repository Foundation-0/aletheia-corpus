# Erdős #273, Wave 2

**STATUS=PARTIAL_UNSOLVED.** Neither direction closed. The target is a finite cover of all integers with one class per distinct modulus \(m=p-1\) for primes \(p\ge5\). The [Wave 1 equivalence](../full_solve_273/half/Reduction.lean) gives two covers by disjoint sets of \(q\ge2\) with \(2q+1\) prime, using \(x=2y+e\).

## Main results

| Question | Result | Details |
|---|---|---|
| How large a successor is required? | Some \(p>300000\). For all 25,995 allowed moduli up to this cutoff the loss bound is \(11998389115398/12000000000000<1\). | [Conditioning modulo 12](bellman/README.md) |
| How smooth could the period be? | No 19-smooth period works, even with arbitrary exponents. Some prime \(r\ge23\) satisfies \(\sum_{P^+(m)=r}r^{-v_r(m)}\ge1\). | [Smooth calculation](bellman/smooth.log) and [tail](bellman/tail.log) |
| Does the common-schedule parity test work? | The worst upper bound over 256 splits is exactly \(30599272299670942265327856/(2\cdot10^{25})=1.5299636149835471132663928\). Every computed split bound exceeds one. | [Bellman proof, sieve and cubic tilt](tail/README.md), [split table](tail/parity.tsv) |
| Can retuning alone fix the combined test? | The combined comparison divided by two is at least \(20000001585518679869584328/(2\cdot10^{25})\) for **every** common schedule in increasing whole-prime blocks. | [Finite obstruction to retuning](tail/barrier.log) |
| What if we use the original moduli and Wave 1 block order? | The unconditioned C90a comparison is at least \(1.010000255350\) on a finite subpool for every schedule in that order. | [Second comparison and proof](independent/README.md) |
| Can a fresh prime clear a hole? | Yes. A 7-split leaves exactly one branch over 60, and an 11-split finishes it over 420. This works on actual integer classes. | [Lean proof of the conditional rules](lean/README.md), [balanced two-parity example](lift/example.log) |
| Can this strategy cover all designated holes over a 19-smooth base? | No for the specified prime-reuse rules, even with four roots per external prime and unbounded finite depth. The combined loss bound is \(999589452654/10^{12}<1\). | [Restricted tree obstruction](lift/README.md) |
| Best direct trial | **3,279,034** distinct admissible moduli. The first missed nonnegative integer is **43**. The uncovered fraction is between \(9993616362647547486032/10^{24}\) and \(9993616362647547486033/10^{24}\), lower endpoint inclusive and upper exclusive. | [Construction and exact recount](cover/README.md) |

## Interpretation

A Bellman root value below one would prove nonexistence. A root value above one is inconclusive. The infinite calculation bounds the actual combined comparison divided by two between \(1.1761837649330014435299433\) and \(1.5299636149835471132663928\) for the tested schedule. The endpoints are rigorous bounds. The exact infinite supremum remains unknown. The schedule obstructions concern the specified comparisons. They do not exclude a sharper estimate that uses the exact allocation of larger moduli, or a different order or conditioning. [The fixed-cofactor sieve](tail/SIEVE.md) explains why reciprocal convergence for one cofactor does not furnish a small bound for the whole pool.

The local lifting idea works because \(d\mid D\) makes the target class constant modulo \(d\). The [exhaustive counts](lift/capacities.log) give 46 eligible divisors for \(D=75600,\ r=11\), and 189 for \(D=381024000,\ r=11\). At the latter base exactly 30 fresh primes have at least \(r\) eligible divisors each. For the half-period \(4989600\) of the Wave 1 direct base the corresponding number is 20, compared with 911581 uncovered base residues across both parities. This comparison concerns the rule allocating one new prime per target. A prime can serve multiple targets, and a leaf can cover integers outside its designated branch. The restricted tree theorem limits root reuse and credits only the designated root progression. A general covering could exploit both effects.

The direct trial keeps the earlier placements and adds many classes with two external primes, including 13. Its density is about **0.9993616363%** uncovered versus **1.3559902725%** in Wave 1. Separate small balanced trials exercise nested CRT trees. Neither supplies both complete covers. In fact arbitrarily small uncovered density by itself is easy: independent uniform residues for any initial finite pool give expected uncovered fraction \(\prod_m(1-1/m)\), which tends to zero by divergence of the prime reciprocal series. It is essential to reach zero with a finite list.

## Verification and scope

* The construction is specified by the [Wave 1 list](../full_solve_273/construction/best.txt) and [added CRT rows](cover/big.rows). The four exact integers are in [big.count](cover/big.count). A separate implementation reconstructed all 4680 bins and checked the exact numerator, period and parity counts. The row audit also gave a directed interval without the large products. [Forty negative controls](cover/controls.log) test the added-row checker. These checks certify an **incomplete** list.
* The two Bellman barriers use different orderings and inputs. They are separate results, not two independent numerical oracles for the same proof. Each analytic calculation has one implementation. Python outputs matched under isolated -B, -O -B and -B -W error. Core arithmetic uses integers and rational numbers.
* [Lift.lean](lean/Lift.lean) passed Lean 4.36.0 with zero placeholders and only standard axioms. The global covering conclusion is conditional. The calculations and existence question have no Lean certification.
* Each directory documents its checks. From here, run bash replay.sh for a single-mode verification or bash replay.sh all for all three Python modes. The driver writes to a new local replay directory. For a quick independent check of the placement, see [the construction instructions](cover/README.md). The replay requires the neighbouring Wave 1 files, GCC with OpenMP and GMP, Python, and the Mathlib package tree specified in lean/check.sh.

