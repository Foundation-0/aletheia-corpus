# A structured lower bound for Erdős problem #1100

Choose either $`B=(1,2,4)`$ or $`B=(1,4,6,8)`$. Write $`r`$ for the number of entries of $`B`$. For $`n>r`$, set $`m=n-r`$ and $`R=2^m`$. Use the weights $`bR`$ for $`b\in B`$, together with $`2R-3\cdot 2^i`$ for $`0\le i<m`$. All subset sums are distinct. The [prime transfer](README.md#integer-weight-certificates-at-fourteen-through-sixteen-primes) turns each disjoint adjacency in this order into a coprime consecutive divisor pair of a squarefree integer with exactly $`n`$ prime factors.

The three-multiple family improves the comparison bound for $`13\le n\le22`$. The four-multiple family extends the improvement through $`n=33`$.

| Prime factors | Multiples $`1,2,4`$ | Multiples $`1,4,6,8`$ | Yi Yu's lower bound |
| ---: | ---: | ---: | ---: |
| 13 | 598 | 551 | 476 |
| 14 | 938 | 909 | 765 |
| 15 | 1,470 | 1,469 | 1,232 |
| 16 | 2,304 | 2,366 | 1,987 |
| 17 | 3,633 | 3,825 | 3,208 |
| 18 | 5,726 | 6,230 | 5,183 |
| 19 | 9,036 | 10,121 | 8,378 |
| 20 | 14,297 | 16,355 | 13,547 |
| 21 | 22,654 | 26,283 | 21,910 |
| 22 | 35,916 | 42,205 | 35,441 |
| 23 | 57,002 | 67,657 | 57,334 |
| 24 | 90,581 | 108,440 | 92,757 |
| 25 | 144,024 | 173,934 | 150,072 |
| 26 | 229,174 | 279,275 | 242,809 |
| 27 | 364,869 | 448,110 | 392,860 |
| 28 | 581,353 | 719,258 | 635,647 |
| 29 | — | 1,154,844 | 1,028,484 |
| 30 | — | 1,855,156 | 1,664,107 |
| 31 | — | 2,979,618 | 2,692,566 |
| 32 | — | 4,786,838 | 4,356,647 |
| 33 | — | 7,691,307 | 7,049,186 |

The comparison uses Yi Yu's bound $`2F_n+n-3`$ with $`F_1=F_2=1`$. These are finite lower bounds on the extremal function, and the growth question remains open. [Yi Yu's preprint](https://aixiv.online/abs/2612.01047)

Both families have [exponential base exactly the golden ratio](GROWTH.md).

## Exact enumeration

Encode a subset by the mask $`a`$ for the $`m`$ weights indexed by $`i`$ and a subset $`J`$ of $`B`$. Set $`j=\sum_{b\in J} b`$. The possible digits $`j`$ are distinct for each of the two choices of $`B`$. The whole subset has weight

```math
S(a,j)=R(2\,\mathrm{popcount}(a)+j)-3a.
```

Reducing modulo $`R`$ gives $`-3a`$. As $`3`$ is invertible modulo $`R`$, equal sums force equal masks $`a`$ and then equal digits $`j`$, which identify the same subset of $`B`$.

Write each potential sum as $`Rb+t`$ with $`0\le t<R`$. The residue gives the unique mask $`a\equiv -3^{-1}t\pmod R`$ in the allowed range. Since $`b=2\,\mathrm{popcount}(a)+j-\lceil 3a/R\rceil`$, recover $`j`$ from $`b`$ and $`a`$. A pair $`(b,t)`$ occurs as a subset sum exactly when the recovered digit belongs to the subset-sum table for $`B`$. Scanning first by increasing $`b`$ and then by increasing $`t`$ visits each subset in order. Two consecutive masks are disjoint precisely when their bitwise AND is zero.

The total weight is $`R(2m+\sum_{b\in B}b)-3(R-1)`$. Complementation reverses the strict order, so the middle edge joins complementary subsets and contributes one. Both sums of any edge strictly above the middle exceed half the total weight, which precludes disjointness. The checker stores the small digit table and the previous mask, and stops at half the total weight. The algorithm takes $`O(n2^n)`$ time and a constant number of machine words for these sizes.

## Replay

The [C++20 checker](structured_orders.cpp) defaults to a maximum of 24 weights. Pass `33` for both full series in the table. Independent full sorts agreed with the streamed counts through 23 weights for the three-multiple family and at 21–25 weights for the four-multiple family. The [Python replay](verify_divisors.py) cross-checks both families by direct sorting through sixteen weights and checks the separate 2,578-pair witness at sixteen weights.

```sh
proof=research/erdos-1100-small-values
c++ -O3 -std=c++20 "$proof/structured_orders.cpp" -o /tmp/erdos-1100-structured
/tmp/erdos-1100-structured
```
