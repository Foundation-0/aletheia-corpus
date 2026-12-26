# Three-sunflower-free capacity, 18 December 2026

**$C_{49}>1.571689079515775735$.** The [proof and certificate](https://github.com/Foundation-0/math0/tree/ea2baff5f443f4cd001bd82e69611700fbd24d91/teorth_c49a) are in [Foundation-0/math0 #174](https://github.com/Foundation-0/math0/pull/174). The [fork commit](https://github.com/ahrazzle/optimizationproblems/commit/2737bff8b0a7775672ccf08176b56c9fcda8eee0) is for human review. No pull request was opened on the upstream repository.

## Comparison

The first live search and the subsequent scan by changed filename found the same two open submissions. The parent of the fork commit is [upstream main](https://github.com/teorth/optimizationproblems/tree/965c866653906f1a4bf5373ff30e21528bca0b3c). Its unstarred bound is 1.570428740017865.

| Source | Strict lower bound | States | Edges | Entries | Ordered triples |
|---|---:|---:|---:|---:|---:|
| [Wright](https://github.com/d3lefts/d3lefts/tree/80b7e53512d28f46d536c2565ca1b516752b4fa1/research/optimization-constants/2026-12-17/49a) on main | 1.571635112267 | 10 | 49 | 3,257 | 715 |
| [Tiruviluamala #1093](https://github.com/teorth/optimizationproblems/pull/1093) | 1.571635184070193 | 14 | 82 | 4,040 | 1,358 |
| [Gupta #1127](https://github.com/teorth/optimizationproblems/pull/1127) | 1.571642688886 | 10 | 51 | 3,536 | 709 |
| Eight-state restriction after exchanges | 1.571688714676892824 | 8 | 35 | 2,812 | 353 |
| Final walk | 1.571689079515775735 | 15 | 102 | 5,260 | 1,179 |

Wright's trie and certificate checks passed. [The 14-state verifier](https://github.com/theslyprofessor/sunflower-capacity-c49a/tree/cb72275c3aeb4e6025558d23338acf19b9088d12) checked 27,956 unordered triples and rejected all eight controls. Before searching, the [ten-state replay](https://github.com/mnn31/sunflower-49a/tree/009f46e28e9283743d950bc90e2525ec1cf9759f/ship/49a-v3) gave identical counts from its three programs on all 132,651 ordered edge triples, exactly 709 reachable triples, zero violations and a valid certificate. Sturm counts above the two consecutive twelfth-decimal thresholds raised to the fifteenth power were one and zero.

The receipt reports the difference between displayed strict bounds, **0.000046390629775735**. The stronger comparison uses the actual spectral radii. Integer inequalities locate the old fifteenth root in $(1.571642688886500504,1.571642688886500505)$ and the new one in $(1.571689079515775735,1.571689079515775736)$. Thus the gain in rates lies strictly between **0.000046390629275230** and **0.000046390629275232**.

## Search

For a fixed relation, a candidate on an edge conflicts with pairs of retained entries. If two copies of the candidate conflict with one retained entry, that entry must leave. The enumeration uses $z=(x\mathbin{\&}y)\mathbin{|}s$ for every submask $s$ of the free positions outside $x\cup y$. Branching on either endpoint of an uncovered pair enumerates the deletion sets of size at most two. The scan covered all 100 ordered state pairs and 32,768 possible words per pair. None could be added alone. For simultaneous additions it also tested triples consisting entirely of additions, including repetitions.

| Fixed relation | Admissible one-for-two exchanges | Admissible two-for-three exchanges enumerated directly |
|---|---:|---:|
| Original 709 triples | 14,002 | 145,815,246 |
| Greatest valid relation of 763 triples | 14,044 | 143,177,834 |

No tested matrix improved the seed. For the two-for-three count the direct enumeration handles pairs of deletions that each unlock candidates, or that occur together in a cover found by branching. Any omitted feasible move must draw all three additions from the candidates unlocked by one deletion. Even ignoring conflicts with retained words, 102,878 and 96,472 triples respectively survived the checks among those additions. In every such case deleting just the one entry already gives a matrix with spectral radius strictly below 881.672406117030. A second deletion only decreases entries. All these upper checks use positive integer vectors and the same threshold, below the seed's certified 881.67240611703070. The bound code's row sums are at most 928. Starting at $10^{18}$ and dividing by 882 each iteration keeps vector entries below $10^{19}$ for 32 steps, so the scaled products fit in signed 128 bits.

The result came from selecting entries and state triples together. For each compatible nonconstant triple with distinct-entry support $E$, require $\sum_{e\in E} x_e + r_s-r_t\le |E|$, replacing the target term by zero on a diagonal. Approximate Perron weights guided the integer programs. Every proposed relation was discarded and the reachable triples rebuilt from the selected entries. The first exchange made $(3,6,8)$ reachable even though the largest valid relation for the unchanged lists excludes it. Two states became dispensable. On the remaining eight, the final exchange and insertion pass retained 2,430 entries, dropped 328 and added 382 relative to the original restriction. Seven new states were added by joining feasible arrival and departure words and checking their full triple interactions. The [search notes](evidence/teorth_c49a/SEARCH.md) give the intermediate bounds and seeds. There is no global optimality claim.

## Independent verification

Run from the review directory with Python 3 and the standard library.

```sh
sh evidence/teorth_c49a/replay.sh -I -B
sh evidence/teorth_c49a/replay.sh -I -O -B
sh evidence/teorth_c49a/replay.sh -I -B -W error
```

All three runs produced identical output, SHA-256 `059bed50057a788b94c8484ebc38fd8bb81e1da13c3fb09f114b9d49a3ee2e82`. See the [full transcript](evidence/logs/standard.log). The three proof programs contain zero floating-point literals, true division operators or bare assertions. The discovery code is separate.

- The ordered counter and all three counters from Gupta's replay agreed on all 1,061,208 edge triples, SHA-256 `f7b21a924522a57c02252661110d1fdc471afb8fced6688ec4a68e193fb240aa`. There are 251,934 ordered triples with reachable sources, 22,521 with at least one compatible choice among these and 2,750,668 compatible ordered choices. The closure contains all diagonals and start triples, excludes every permutation of 011 and has zero forbidden merges.
- The independently written verifier shares no implementation with the search or counter. It uses an eight-bit and a seven-bit table of third-word bitsets. It checks symmetry, repeated entries, least closure, the rate and the endpoint cover. It rejected 28 of 28 controls for their intended reasons.
- The start and finish vectors after two steps have minima 7 and 15. With $Q=10^{21}$, $P=882062855455616907980108$ and $D=2828057245680532115$, the minimum component of $QMv-Pv$ is 9617073007179372204. The cover $v\le DM^2u$ holds. Bernoulli's inequality gives more than $b^n$ sets for the displayed $b$ at $n=15\cdot2^{100}+32$. The [walk argument](evidence/teorth_c49a/README.md) proves the strict asymptotic bound. The upstream Sturm verifier also gave one root above the new lower threshold raised to the fifteenth power and none above the upper threshold raised to that power.

For the auxiliary search replays, run `sh evidence/fixed/replay.sh` and `sh evidence/search/extend.sh` on a working copy with GNU C++20 and Python 3.11 or later. The former checks the fixed-relation tests. The latter starts from the saved eight-state exchange, repeats the insertion pass and seven extensions, and compares the sorted result byte for byte. Time-limited optimisation rounds are preserved as intermediate data.

## Publication checks

The math0 commit changes only `teorth_c49a/`. The fork updates `README.md`, `constants/49a.md` and `progress.md`, preserving the unstarred value and consolidating the two open rows with their credits. The patch applied to the pinned parent reproduces the fork tree. The page checker gave zero errors, one pre-existing warning on 13a and three pre-existing informational notes. All verification was automated. The contribution and its references still require human review before upstream submission.
