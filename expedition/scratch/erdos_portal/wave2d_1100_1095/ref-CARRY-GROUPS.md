# Pairable groups and lexicographic endpoints in smaller radices

For a fixed radix $`b\ge2`$, use the $`rm`$ primary weights $`2^j b^i`$ for $`0\le j<r`$ and $`0\le i<m`$. Two disjoint subsets can have the same primary sum. A repeated-block construction can use that group when a single additive secondary vector makes its two endpoint subsets disjoint. The following counts separate these two quantities for explicit smaller radices outside the range of the [mixed-radix upper bound](RADIX.md).

Count the empty group in both quantities. Write $`H_m`$ for the number of groups with some disjoint pair, and $`D_m`$ for the number whose endpoints in the chosen order are disjoint.

| Binary coordinates per position | Radix | Certified lower bound on $`H_m`$ |
| ---: | ---: | ---: |
| 6 | 21 | $`1848\cdot18^{m-3}`$ for $`m\ge3`$ |
| 7 | 43 | $`5788\cdot32^{m-3}`$ for $`m\ge3`$ |
| 8 | 85 | $`19444\cdot54^{m-3}`$ for $`m\ge3`$ |
| 9 | 102 | $`580\cdot90^{m-2}`$ for $`m\ge2`$ |

Each certified base exceeds $`\varphi^r`$, where $`\varphi`$ is the golden ratio. For radix 102, ordering the mask at each position by its ordinary binary value and using either positional lexicographic order gives $`D_m\le95\cdot11^{m-2}`$ for $`m\ge2`$. Both orders can be induced by positive additive secondary weights, using successive powers of $`2^r`$ to set the positional priority. The endpoint bound refers to these two explicit secondary orders. The unrestricted growth question for Erdős #1100 remains open.

## Counting the groups that contain a disjoint pair

Set $`q=2^r`$ and $`K=\lfloor(q-1)/(b-1)\rfloor`$. An incoming carry $`c`$, outgoing carry $`c'`$, target digit $`t`$, and selected mask digit $`d`$ satisfy $`d+c=t+bc'`$, with $`0\le d<q`$. Starting at carry zero, every carry is at most $`K`$, since $`q-1+K<b(K+1)`$. For disjoint subsets the two mask digits add to at most $`q-1`$, so the same argument bounds the sum of their carries by $`K`$.

Read the target digits from least to most significant. At each step retain the set of feasible pairs of carries, starting with $`\{(0,0)\}`$. For each new digit $`t`$, retain an outgoing pair if some incoming pair allows two valid mask digits with bitwise intersection zero. The order of the two carries can be discarded because the disjointness constraint is symmetric. A word of $`m`$ digits specifies the target modulo $`b^m`$. For each pair $`(c,c)`$ in the final state, there is exactly one corresponding full target whose quotient by $`b^m`$ is $`c`$. Distinct words and distinct final quotients give distinct groups.

Build the integer matrix $`A`$ on reachable nonempty states, with an entry counting the digits that induce its transition. Let $`f`$ record the number of equal-carry pairs in each state. Then $`H_m`$ is the entry of $`A^m f`$ at the initial state. For each row of the table, the [integer replay](verify_carry_groups.py) checks $`Av\ge \rho v`$ entrywise with $`v=A^k f`$. The values of $`\rho,k`$ are the base and the shift in the table. Nonnegativity of $`A`$ proves the lower bound by induction from the computed initial entry of $`v`$.

## Counting groups with disjoint endpoints

For lexicographic secondary orders, read the target digits from most to least significant. For a fixed higher suffix and each possible incoming carry, retain whether a representing suffix exists. Also retain a Boolean matrix indicating whether the least suffix at one incoming carry is disjoint from the greatest suffix at another. The suffixes need not have the same incoming carry, because the two full subsets may have already chosen different lower-position digits.

When prepending a new lower-position digit, a valid choice consists of its mask digit and the carry it sends to the higher suffix. If lower positions have priority, choose the least or greatest available mask digit. If higher positions have priority, compare the corresponding higher-suffix endpoints first, then the mask digit. In the latter case the state also records the relative order of the least suffixes across carries and, separately, the greatest suffixes. Both orderings update by lexicographic comparison of the old rank and the new mask priority. The disjointness matrix updates by taking the appropriate previous entry and testing disjointness of the two new mask digits.

At the beginning, choose the quotient above the highest digit. Its empty suffix is allowed only at the carry equal to that quotient. At the end, accept if the least and greatest representatives for incoming carry zero are disjoint. This gives another finite matrix, with a starting state for each possible quotient. The replay checks the radix-102 upper certificates by taking $`v=A^2 f`$ for the corresponding endpoint matrix and verifying $`Av\le11v`$ entrywise. The sum of the starting entries of $`v`$ is 95 for either positional priority. The same matrix induction gives the upper bounds for all $`m\ge2`$.

The replay also compares the carry counts and both endpoint calculations against direct subset enumeration in small cases.

```sh
python3 research/erdos-1100-small-values/verify_carry_groups.py
```
