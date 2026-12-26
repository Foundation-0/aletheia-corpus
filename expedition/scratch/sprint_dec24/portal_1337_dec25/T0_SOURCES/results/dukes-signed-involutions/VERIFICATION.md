# Signed involution profiles, verification and source audit

[Proof](PROOF.md) · [Issue #1684](https://github.com/1337isnot1337/solved-conjectures/issues/1684)

## Which conjectures?

The source is W. M. B. Dukes, *Permutation statistics on involutions*,
[arXiv:math/0412222v1](https://arxiv.org/abs/math/0412222v1),
11 December 2004, [Conjecture 4.1(iv) and (v), p. 11](https://arxiv.org/pdf/math/0412222#page=11).
The [journal record](https://doi.org/10.1016/j.ejc.2005.07.014)
is European Journal of Combinatorics 28 (2007), 186–198.
The statement here follows the preprint. I could verify the journal
metadata but could not access the full journal text directly.

Dukes uses the signed window in the usual order of the integers. His
[pp. 7–8](https://arxiv.org/pdf/math/0412222#page=7) distinguish
$`\mathrm{inv}_B=\mathrm{inv}+N_1+N_2`$ from
$`\mathrm{inv}_D=\mathrm{inv}+N_2`$. Here $`N_1`$ counts negative entries
and $`N_2`$ counts pairs with negative sum. He defines the odd-sign
coset $`S_n^O`$ and the corresponding set of involutions, abbreviating
the generating-function definition for it. We take the statistic
on that coset to be the same $`\mathrm{inv}+N_2`$ used on the even-sign
sector. In particular changing a final positive fixed point to a
negative one at rank $`k`$ adds $`2k-2`$ in this pair of sectors, exactly
as in the [sector-switch terms of Theorem 3.2, p. 9](https://arxiv.org/pdf/math/0412222#page=9).
Using the type B statistic on the odd-sign sector would instead add
$`2k-1`$. We make no claim for that alternative reading of (v).

[S. B. Hart and P. J. Rowley](https://doi.org/10.1016/j.jpaa.2022.107190),
*Lengths of involutions in finite Coxeter groups*, Journal of Pure and
Applied Algebra 227 (2023), 107190, give the corrected formulas in
[Corollary 4.1(b),(c) and the discussion on pp. 13–14](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=13).
Their auxiliary polynomial counts the odd-sign coset with the type D
pair statistic. The [direct derivation](PROOF.md) and the window
check below use the statistics themselves. The earlier erroneous
recurrences and printed rank-ten examples are unnecessary.

Part (iv) is also [Hart–Rowley 6.1(c)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).
They already disproved the simultaneous type B assertion (iii), their
6.1(b). In the even profile at rank six the counts at lengths 16, 18
and 20 are $`55,54,55`$. The additional type B conclusions here are
unimodality of the odd profile and uniqueness of this exceptional
rank. The proof for signed windows does not settle Dukes’s step-two
log-concavity question for ordinary permutations. It is independent
of the class-by-class and reducible-group arguments in
[Hart–Rowley 6.2](https://github.com/1337isnot1337/solved-conjectures/pull/1681).

## Reproduction

Use Python 3.12 or later from this directory and keep assertions enabled.
The three scripts require only the standard library.

```bash
python3 check_range.py
python3 check_windows.py
python3 check_bounds.py
```

### Finite part of the proof

[check_range.py](check_range.py) is the essential finite check.
It keeps the preceding two rows, starting from ranks zero and one.
In the notation of (1), let $`r=2n-2-\delta`$. The transposition
factor is

```math
 t[r]+\delta t^{2n-3}.
```

The type B intervals are consecutive. The other intervals overlap
at exactly one point. In each parity a running sum adds the old
coefficient at $`i-1`$ and removes the one at $`i-1-2r`$. For type D
both sectors receive one more copy of the appropriate coefficient
at $`i-(2n-3)`$, using the row in the same sector two ranks earlier.
The two singleton terms come from the preceding rank. For each
output rank the total mass across sectors must agree with the
unrestricted signed-involution recursion

```math
 T_0=1,\quad T_1=2,\quad T_n=2T_{n-1}+2(n-1)T_{n-2}.
```

For each parity the program scans in increasing order. A strict
decrease followed by a strict increase witnesses failure of weak
unimodality. Separately it tests (2) by comparing twice the midpoint
of each pair of exponents to $`N`$. Outside the stored interval
$`[0,N]`$ the coefficients are zero. Comparisons involving those
zeros are automatic since the coefficients are nonnegative and
$`n\ge4`$. In particular the program checks (2) at **both** initial
ranks 510 and 511. It asserts the predicted unimodality outcome
separately at every rank from 4 to 511.

| Rows | Profiles | Coefficients | Nonunimodal profiles |
| --- | ---: | ---: | --- |
| Type B | 1,016 | 44,608,750 | even at rank 6 |
| Type D and odd-sign coset | 2,032 | 88,955,880 | none |

The ranks with any failure of (2) were $`5,6,7,11,15,19`$ for type B
and $`5,7,9,11,13`$ for the two type D sectors. The run used Python
3.12.3, about 105 seconds of CPU time and 504,016 KiB maximum
resident memory.

### Additional author checks

* [check_windows.py](check_windows.py) directly enumerates ordinary
  involutions and assigns one common sign to each cycle. It counts
  both pair tests in every window and the negative entries separately.
  At ranks 2 through 9 the 209,702 signed involutions gave exactly the
  same arrays as the recurrence. This checks the meaning of the
  odd-sign statistic as well as the shifts and initial rows.
* [check_bounds.py](check_bounds.py) uses rational arithmetic for the
  endpoint estimates in Sections 5–7. It bounds $`e`$ by summing through
  $`1/5!`$ and bounding the remaining tail by $`7/(6\cdot6!)`$. The four
  normalized upper bounds sum to $`8111/1000000`$, below $`1/100`$
  and hence below $`1/48`$. The proof shows why the endpoint suffices
  and proves the trigonometric bounds for continuous angles.
* [check_differences.cpp](check_differences.cpp) repeats the full
  finite test by distributing each child coefficient to the two
  ends of each interval in the first differences. It keeps the two
  signs of the transposition separate. It compares the last positive
  difference index to the first negative one before taking prefix sums
  to recover coefficients. It also checks (2) at every rank from 14
  for the two type D sectors and 20 for type B.

To run this optional second implementation, use GMP with its C++
bindings and a C++20 compiler. For example,

```bash
out=$(mktemp -d)
g++ -std=c++20 -Wall -Wextra -pedantic -O2 check_differences.cpp -lgmpxx -lgmp -o "$out/check"
"$out/check"
```

GCC 13.3 and Clang 17 with undefined-behavior traps gave identical
output with GMP 6.3. The counts and all failures of (2) matched
Python. In an earlier test a conditional expression initializing a
one-element vector to contain 1 gave a zero entry with Clang and
a one with GCC. The second implementation then stopped at rank 4.
An isolated test reproduced the difference. The checked version
uses explicit fill values and asserts the initial entries and
endpoints. The Python calculation is independent of this issue.

OpenAI Codex developed the proof and performed these checks for
Cinna Davis’s project on 12 December 2026 UTC. There is **no independent mathematical review**. Lean covers only Conjecture
4.1(iv) and (v); see [the formalization](FORMALIZATION.md).

## Earlier work and search limits

The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1684)
records the screening and the comparison with other targets.
In addition to the sources above I checked
[Hart’s 2013 slides](https://mathshistory.st-andrews.ac.uk/Groups/2013/slides/hart.pdf#page=24),
[Hart–Rowley’s preprint](https://arxiv.org/abs/1403.7506v1),
[the author’s list](https://maths.ucd.ie/~dukes/) and
[MathDB 378780](https://mathdb.com/p/378780/conjecture-on-log-concavity-and-unimodality-of-involution-st).
The same words occur in problems about several other statistics.
In particular, the [type B descent results](https://arxiv.org/abs/2609.04922)
use descents. [Dahlberg](https://arxiv.org/abs/1709.08252) addresses
pattern classes and discusses the failure of unimodality with the
two parities interleaved. [Schubr](https://doi.org/10.5281/zenodo.25030971)
studies fixed type A classes. None gives these parity assertions.

I checked all 26 Semantic Scholar citation records and their available
abstracts, looked at the relevant papers, and searched by statement,
identifier, author, inversions, statistics, sign sectors, lengths and
Coxeter types. The [listed venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md)
included DataCite, proof registries, source repositories, formal
libraries, author pages and indexed posts. Some checks were limited
to paths, titles or indexed text. OpenAlex returned rate limits on
citation retrieval. I found no earlier answer to either exact question
through 12 December 2026. This bounded search cannot rule out
unindexed work.
