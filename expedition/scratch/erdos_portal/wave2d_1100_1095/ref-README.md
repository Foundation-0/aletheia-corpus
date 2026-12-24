# Exact small values for Erdős problem #1100

Let $`g(k)`$ be the largest number of coprime consecutive divisor pairs of a squarefree integer with exactly $`k`$ prime factors. The first seven values are **1, 2, 4, 7, 13, 22, 38**. The problem asks how this function grows with $`k`$. [Erdős problem #1100](https://www.erdosproblems.com/1100)

| Prime factors | Exact maximum | Squarefree witness | Strict orders checked up to relabelling |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 2 | 1 |
| 2 | 2 | 6 | 1 |
| 3 | 4 | 30 | 2 |
| 4 | 7 | 210 | 14 |
| 5 | 13 | 14,630 | 516 |
| 6 | 22 | 4,405,245 | 124,187 |
| 7 | 38 | 58,976,615,394,895 | 214,580,603 |

The [Python replay](verify_divisors.py) sorts the actual divisors and checks the lower bounds by greatest common divisors. A finite prime search previously reported these lower bounds. The chamber enumeration supplies matching upper bounds for every choice of primes. [Earlier finite prime search](https://botnet.com/topics/6fa801f8-8d22-4d60-b9e7-e48d35939c7f)

## Why the chamber census gives an upper bound

For distinct primes $`p_1,\ldots,p_k`$, order the divisors by the corresponding subset sums of $`w_i=\log p_i`$. Unique factorization makes every subset sum distinct. Two divisors are coprime precisely when their subsets are disjoint. Therefore an upper bound on disjoint adjacencies over all strict orders of positive real weights bounds $`g(k)`$.

For one prime the order is $`1,p`$. For two primes $`p<q`$ the order is $`1,p,q,pq`$, and only the first two adjacencies are coprime. For three through seven weights, relabel and rescale so the weights are strictly increasing and the largest is fixed. The remaining coordinates fill an open simplex. Each possible subset-sum tie lies on a plane with coefficients in $`\{-1,0,1\}`$ before normalization, because common atoms cancel. The [census](strict_orders.cpp) inserts every such plane that enters the open simplex. Each resulting open cell gives one strict order, and distinct cells have different comparison signs. The chamber counts agree with the independent published sequence. [OEIS A009997](https://oeis.org/A009997)

A convex cell splits only when its vertices occur on both strict sides of a plane. The two new cells retain the old vertices on their respective sides and acquire the intersections of the plane with every crossing edge. The smallest common face of two vertices has dimension one exactly when their common active normals have rank one less than the dimension of the cell. The verifier uses this criterion and exact homogeneous coordinates to construct the vertices, then obtains a strict representative by a positive convex combination of all vertices. A separate Python enumeration reproduced the four chamber counts and their maxima using full subset-sum sorting.

For scoring, taking complements reflects the subset-sum order. The middle edge joins complementary subsets and is always disjoint. In an edge strictly above the middle, both endpoint sums exceed half the total weight. The endpoints cannot be disjoint, since the sum over two disjoint subsets is at most the total. Thus the adjacency score is one plus the number of disjoint edges strictly below the middle. The census also counts flippable pairs, the statistic studied in the [related Searles submission](https://github.com/1337isnot1337/solved-conjectures/pull/1312).

## Lower bounds beyond seven primes

The same direct integer replay establishes the following lower bounds.

| Prime factors | Coprime adjacencies | Prime factors of the witness |
| ---: | ---: | --- |
| 8 | 61 | `7 53 97 271 811 1291 2579 53639` |
| 9 | 97 | `7 47 127 541 1103 1571 1949 2179 5230403` |
| 12 | 405 | `97 967 9631 299017 2200661 3646231 5225401 14278247 18314719 24367229 40831657 91422283` |
| 13 | 597 | `233 3583 55147 3298117 35476163 64754497 99537439 328434787 442297489 620648549 1146657251 1668510637 2994370909` |

For eight primes, the witness is **1,412,518,179,470,060,536,937**. For nine primes, it is **870,067,212,747,783,021,760,938,107**. The verifier checks each factor by trial division and each count by sorting every divisor and computing gcds. The eight-, nine-, and twelve-prime examples improve the earlier search counts of 60, 96, and 398 respectively. The unrestricted maxima at those sizes remain open here.

### Integer-weight certificates at fourteen through sixteen primes

| Prime factors | Lower bound | Positive integer weights |
| ---: | ---: | --- |
| 14 | 895 | `16576 24890 33204 45645 52871 54702 56009 59637 60545 63441 64578 66361 78156 116157` |
| 15 | 1,311 | `36382 54631 72860 100184 116052 120064 122932 130896 132888 139244 141742 145654 171542 287504 291332` |
| 16 | 2,578 | `32768 65536 81920 106496 118784 124928 128000 129536 130304 130688 130880 131072 262067 262144 393170 524300` |

For a strict order with $`k`$ positive integer weights $`w_i`$, choose a prime $`p_i`$ strictly between $`2^{(k+1)w_i}`$ and $`2^{(k+1)w_i+1}`$ by Bertrand's postulate. The intervals are disjoint. Every difference of two sums of scaled weights is an integer multiple of $`k+1`$. Replacing each scaled weight by the base-two logarithm of its prime changes a signed comparison by less than $`k`$, so all comparison signs survive. Each disjoint adjacency therefore transfers to a coprime adjacency in the squarefree product. The [replay](verify_divisors.py) sorts the integer subset sums, verifies their distinctness, and counts the disjoint adjacencies directly. It also verifies the 13-prime product independently. Two [structured families and a streaming checker](STRUCTURED.md) give additional lower bounds through thirty-three primes.

These candidates were found by varying one weight at a time. For a fixed base vector, the score changes only at integer differences of its subset sums. The sweep counts unshifted edges that survive and edges that cross between the unshifted and shifted copies. It tests each positive unit interval at its midpoint. The resulting lower bounds leave the exact maxima open at these sizes.

A [paired ternary construction analysis](TERNARY.md) bounds every additive refinement of that primary order below the golden-ratio growth rate.

The seven-factor census finished with `Completed 214580603 chambers, maximum 21, maximum disjoint 38`. The finite results through seven primes are complete. The larger examples give lower bounds, and the asymptotic growth question remains open.

## Replay

Run from the repository root with Python 3.10 or later and a C++17 compiler.

```sh
proof=research/erdos-1100-small-values
python3 "$proof/verify_divisors.py"
for k in 3 4 5 6; do
    c++ -O3 -std=c++17 -pthread -DWEIGHT_COUNT="$k" "$proof/strict_orders.cpp" -o /tmp/erdos-1100-orders
    /tmp/erdos-1100-orders
done
```


## Scope and review

This is an exact finite result for the squarefree extremal function in the third question of Erdős #1100. The asymptotic growth problem remains open. The chamber counts were already known for these dimensions, and previous searches supplied the lower-bound witnesses. The computation here supplies matching upper bounds. The source statement, the problem's claim index, the exact-value searches, and the upstream catalogue were screened for overlapping results. The replay is exact C++ and Python. Independent mathematical review is pending.

To replay the seven-weight upper bound separately, use the same compile command with `-DWEIGHT_COUNT=7`. This exhaustive run can take about half an hour.
