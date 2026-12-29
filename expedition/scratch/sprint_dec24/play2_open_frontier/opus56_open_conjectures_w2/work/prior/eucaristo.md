# A local reflection answers the cycle-Wilf question

**Yes.** The two patterns
$$
(1)(2,3,4,6,5) \quad\text{and}\quad (1)(2,3,6,5,4)
$$
have the same avoidance counts at every size. They even have the same counts **on each fixed partition of the host labels into cycle supports**. A global reverse-complement would move the singleton to 6. Inversion alone changes the first long cycle to $(2,5,6,4,3)$, which also fails to give the second pattern.

This is a proposed answer to [Elizalde, Quail and Rombach, *Cycle-avoidance in permutations*, Question 7.1](https://arxiv.org/pdf/2612.29990v1#page=32). We use [Definition 2.1](https://arxiv.org/pdf/2612.29990v1#page=4) and [Definition 4.1 and Lemma 4.2](https://arxiv.org/pdf/2612.29990v1#page=15). Delete letters anywhere in the disjoint cycles, discard empty cycles and replace the remaining labels by their ranks. In particular a singleton in a pattern may come from a long host cycle.

## Why a local mirror works

Consider each host cycle $C$ as a possible home for the long cycle in the pattern. There must be a smaller letter **outside** $C$ to supply the singleton. It suffices to look at the smallest such letter. Reverse the ranks of the letters of $C$ above that threshold, keeping all their positions in the cycle. If there is no outside letter, do nothing.

For example take $(1,3,4,5,7,6)(2,8)$. In the first cycle the outside minimum is 2.

| Position in the first cycle | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Original labels | 1 | 3 | 4 | 5 | 7 | 6 |
| After reflecting labels above 2 | 1 | 7 | 6 | 5 | 3 | 4 |

Keep 2 from the second cycle and the five letters above the threshold from the first. Reading these five from their smallest letter now gives $3,4,7,6,5$. With 2 included, their ranks are $2,3,6,5,4$. The second cycle itself stays the same up to rotation.

## The general bijection

Let $A$ be any nonempty involution, so each of its cycles has size one or two. Let $B$ be a single cycle of length $b$. Write $A\oplus B$ for their disjoint union with the labels of $B$ shifted up by $|A|$. Let $\bar B$ replace each label $i$ of $B$ by $b+1-i$.

**Theorem.** A support-preserving involution of the hosts exchanges containment of $A\oplus B$ with containment of $A\oplus\bar B$.

1. For each cycle support $C$, let $t_C$ be the least possible maximum label of a copy of $A$ outside $C$, or infinity if none exists. This number depends only on the support partition. Indeed each cycle of $A$ must be taken from a distinct host cycle. For one or two selected letters on a given support there is just one cyclic order. This works even if the pairs in $A$ cross.
2. Write $H_C=\{x\in C:x>t_C\}$. A copy of $A\oplus B$ using $C$ for its last cycle exists exactly when the cyclic word on $H_C$ contains $B$. Necessity follows from the strict separation of the two label ranges. For sufficiency choose the outside copy attaining $t_C$. Its letters are all smaller than the chosen letters of $B$, and their host cycles are disjoint from $C$.
3. Simultaneously in each cycle, interchange the smallest and largest elements of $H_C$, the second smallest and second largest, and so on. This substitution of labels is well defined up to rotation. It keeps every support, hence every threshold, fixed. Applying it twice restores the host. On any chosen $b$ eligible positions it reverses every comparison, changing the induced pattern from $B$ to $\bar B$ and conversely.

Taking the union of the existence tests over $C$ proves the theorem. The same involution works simultaneously for a set of tails with common prefix $A$. Taking $A$ to be any positive number of fixed points and $B=(1,2,3,5,4)$ gives nontrivial examples at **every size at least six**. Global reflection moves the fixed points to the other end and inversion still fails on the five-cycle.

## A finite classification at the first possible size

The paper already excludes smaller sizes on [page 16](https://arxiv.org/pdf/2612.29990v1#page=16). We also repeated that finite check. At size six there are 230 orbits under the two global symmetries. Their avoidance profiles on host sizes 7 through $n$ give respectively 8, 79, 221 and 226 distinct profiles for $n=7,8,9,10$. Here are all repeated profiles at the last step. Each column of patterns omits the common singleton $(1)$.

| First cycle | Second cycle | Size 7 | Size 8 | Size 9 | Size 10 |
| --- | --- | ---: | ---: | ---: | ---: |
| (23465) | (23654) | 5003 | 39435 | 345228 | 3305832 |
| (23546) | (24356) | 5003 | 39436 | 345272 | 3307011 |
| (23645) | (24365) | 5003 | 39439 | 345397 | 3310215 |
| (24536) | (25346) | 5003 | 39441 | 345482 | 3312433 |

These are exactly the four mergers given by the theorem, using inversion as well in rows two and four. Different profiles separate classes. The all-size bijection handles every tie. Hence there are **226 cycle-Wilf classes of size-six patterns**, subject to the finite enumeration below. The answer to Question 7.1 itself uses no enumeration.

## Reproduce and audit

Run `python3 -I -B verify.py` with Python 3.10+ and a C++20 compiler named `g++`. The checks use assertions.

- `delete.cpp` lists successor arrays in lexicographic order. For each host, its bit set of contained patterns is the union of those obtained after deleting one letter in every possible way. At the target size it has just its own bit. This induction counts a host once per contained pattern, independent of multiplicity.
- `insert.cpp` grows every still-tied representative at order nine independently. At each stage choose the new label and either create a singleton or subdivide a directed edge. These exhaust the inverse deletions. Sets of packed successor arrays remove duplicates. All four counts are checked for each of the 18 representatives.
- `verify.py` also works directly with cyclic words and subsets. It tests all five-cycle tails on every host of sizes six through eight for the singleton prefix, plus 480 examples for four other prefixes. It compares occurrence sets after reflection, checks that supports are fixed and applies the map twice.
- `lean -DwarningAsError=true Reflect.lean` with Lean 4.37.1 checks the local rank map, its involution property and the equivalence of the two match predicates for arbitrary fixed admissible position selections and cutoffs. To read the model, give each support zero-based local ranks and set the cutoff to the number of ineligible labels. The reduction to fixed cutoffs, the cyclic interpretation of admissible selections and the finite enumeration are outside the Lean proof.

## Optional experiment at size seven

Run `python3 -I -B seven.py` with about 3 GiB of free memory. It recomputes the profiles of all 5,040 patterns on hosts of sizes 8 through 11. There are 1,388 symmetry orbits and successively 11, 158, 1,104 and 1,357 profiles. Every collision at the last step is a pair. The theorem accounts for 22 pairs with one fixed point before a six-cycle, four with two fixed points before a five-cycle and four with a transposition before a five-cycle. The only unresolved pair in this scan is
$$
(1,3,5,7,2,4,6)\quad\text{and}\quad(1,4,7,3,6,2,5).
$$
Thus the size-seven class count is either 1,357 or 1,358, subject to this additional enumeration.

For this pair each occurrence lies wholly inside a cycle. Fixing host supports makes the number of avoiders a product of single-cycle avoidance counts, as in [Section 4.2](https://arxiv.org/pdf/2612.29990v1#page=17). We tested the remaining pair further by enumerating cyclic words directly, rotating to the minimum after deletion. Compile with `g++ -O3 -std=c++20 circular.cpp -o circular`. Run `./circular` through size 12 or `./circular --thirteen` for the longer calculation. Columns three and four count cycles containing just the first or just the second pattern, respectively.

```text
size  all cycles  first only  second only
   8        5040          40           40
   9       40320        1000         1000
  10      362880       20115        20115
  11     3628800      356281       356281
  12    39916800     5800890      5800890
  13   479001600    88947457     88947457
```

The two counts still agree. This finite experiment does not establish an all-size equivalence. Both patterns use one cycle, so there is no outside prefix on which to apply the theorem.

This draft makes no priority claim.
