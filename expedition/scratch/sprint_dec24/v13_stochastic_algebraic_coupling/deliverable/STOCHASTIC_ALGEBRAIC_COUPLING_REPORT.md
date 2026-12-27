# Exact coupling of mixing Markov chains with algebraic graph invariants

## 1. Question and answer

A finite Markov chain with strictly overlapping rows pulls all starting points together. An exact invariant, such as a parity, a group element or a connectivity bit, must stay the same at any depth. This study asks what happens when one system needs both.

| Status | Statement |
|:--|:--|
| **PROVED** | A channel with coefficient `alpha < 1` separates no two starts exactly after one or more steps, and the best advantage falls at least as fast as `alpha^L`. The rate is attained. |
| **PROVED** | Exact separation forever is decided by the single matrix power `n(n-1)/2`. It has a finite certificate. |
| **PROVED** | In a side-by-side product the algebraic part has no drift, and the random part keeps its own law while the guard is quiet. |
| **PROVED** | Group constraints on a graph are satisfiable exactly when all closed walks multiply to the identity. A contradiction has a witness of at most `n` steps. |
| **PROVED** | Weighted packings of contradictory walks bound the cost of every assignment from below. |
| **PROVED** | An exact interface needs at least one message per different row of the predicate, also with randomness on both sides. |
| **CHECKED** | 37 genuine certificates pass and 70 tampered ones fail with the listed tags, in Python and in the Lean kernel. |
| **NOT SHOWN** | That the Python checker equals the Lean checker on every input, or that any trained or physical system behaves as described. |

`File` L12 means line 12 of `lean/HybridAlgebra/File.lean`. A line number alone refers to the file named last. All probabilities are rational, and all state spaces and graphs in the quantitative results are finite.

## 2. Definitions

- A **stochastic matrix** `P` has nonnegative entries and rows that sum to 1. A law `mu` moves to `mu P`.

- The **distance** `tv(mu, nu)` is half the sum of `|mu(x) - nu(x)|`. It is 1 exactly when the two laws share no state (`Kernel` L167).

- **Dobrushin's coefficient** `alpha(P)` is the largest distance between two rows of `P`.

- A **readout** says yes on state `x` with probability `g(x)`. Its **total error** on two laws is the chance of no on the first plus the chance of yes on the second.

- A **labelled graph** has an element `w(e)` of a group on each edge. A **potential** is a function `phi` on the vertices. It satisfies the edge from `u` to `v` when `phi(u)^-1 phi(v) = w(e)`.

- The **holonomy** of a walk is the ordered product of its labels, inverted on edges walked backwards. A closed walk is **frustrated** when its holonomy is not the identity.

## 3. Mixing erases exact facts

**Contraction** (`Dobrushin` L55, L139, L151). For laws `mu` and `nu` and a stochastic matrix `P`, in the sum norm,

```
|mu P^L - nu P^L|  <=  alpha(P)^L |mu - nu|
```

The proof splits the difference into its positive and negative parts, which have equal mass, and pairs every unit of one with every unit of the other. The coefficient is the best possible constant (L176) and is submultiplicative (L168).

**Erasure** (L253, L266, L275, L289). Let `alpha(P) < 1` and `L >= 1`.

- The distance between any two starts is at most `alpha^L`, which is at most `alpha`, which is below 1.
- Every readout has total error at least `1 - alpha^L > 0`.
- The best advantage falls below any positive level after finitely many steps, uniformly over the starts.
- For any labelling of the states and any decoder, one of two starts with different labels is misread with positive probability.

**The rate is attained** (L331). For the binary channel that flips with probability `p <= 1/2`, the two parities are at distance exactly `(1 - 2p)^L`. The readout that says yes where the first law is larger reaches the error floor exactly (`Kernel` L234).

## 4. The sharp boundary

Coefficient 1 for one step is needed (`Boundary` L284) but does not suffice. The map `0 -> 0, 1 -> 0, 2 -> 1` has coefficient 1, while its square has coefficient 0 (L382).

A **shield** is a nonempty set of pairs of different states that no joint step can leave. For a stochastic matrix on `n` states the following agree (L250):

1. Some pair of laws stays at distance 1 forever.
2. Every power of `P` has coefficient 1.
3. The power `n(n-1)/2` has coefficient 1.
4. A shield exists.

If they fail, all pairs decay at least as fast as `c^floor(L/N)`, where `N = n(n-1)/2` and `c = alpha(P^N) < 1` (L313). No channel lies between eternal separation and geometric loss.

The bound `N` comes from counting: until the set of pairs that can meet stops growing, it gains two ordered pairs at each depth (L137). It is reached for three states (L394). For four states an exhaustive run over all 50,625 zero patterns finds no first overlap later than depth 5, one less than `N = 6`.

**On the quotient.** Give each state a label, with every label used. One step never confuses two labels exactly when it moves the labels by a permutation (L336). This is the part without mixing that exact preservation requires.

## 5. Two ways to couple

### In series

The state is updated exactly and then passed through a channel `Q`, at every step. Whatever the update rule is, the distance between two starts after `L` steps is at most `alpha(Q)^L` (`SplitStream` L82). The loss is strict at each step while any distance is left (L99). For different matrices in sequence the product of their coefficients takes the place of the power (L50).

Early evidence fades first. Two input words that differ in one letter, followed by `m` common letters, end at distance at most `alpha(Q)^(m+1)` (`Coupling` L14).

### Side by side

The product moves a pair `(x, s)`. The algebraic coordinate `s` follows its own rule. The random coordinate `x` follows `P`, unless a guard that reads `s` answers with an override matrix. If the guard answers nothing it **abstains**.

- **Zero drift** (`SplitStream` L218). The law of `s` after a word is the exact image of its first law, for every `P`, guard and override. With a group as fiber it is the point mass at `s w1 w2 ... wL` (`Group` L196).

- **Zero interference** (`SplitStream` L279). If the guard abstains along the path of every algebraic state that carries mass, the law of `x` equals `mu P^L` entry by entry. The overrides can be anything.

- **Independence** (L335). From a known `s`, the joint law is a product with a point mass at every depth.

- **Washout** (L373). After `m` quiet steps, all earlier interventions have moved the law of `x` by at most `alpha(P)^m`.

The last point uses Section 3 in the other direction: the forgetting that ruins an exact fact also removes old interference.

A readout prints the exact answer when the fiber determines one and a guess from `x` otherwise. In the first case the output is right with probability 1 (L411). In the second it has the law of the free chain (L423).

## 6. Contradictory constraints

**Dichotomy** (`Holonomy` L351, L260). A potential that satisfies every edge exists exactly when every closed walk has trivial holonomy. For a spanning forest it is enough to test one cycle for each edge outside the forest. The group can be noncommutative. In cohomology language the labels are then a coboundary, and holonomy is the obstruction in degree one.

A single frustrated closed walk rules out every potential (L100). The witness can be kept short: if no potential exists, some frustrated closed walk visits different vertices and has at most `n` steps on `n` vertices (L385). A cycle with one nontrivial label needs all `n` (L434).

So for tables with finitely many edges, one of two certificates always exists and both never do: a potential, or a closed walk with its holonomy (`Checker` L458).

**When to abstain on a query** (`Holonomy` L475). Ask for the relation between two vertices. The verdict in Lean returns a value exactly when a potential exists and all potentials agree on it. It abstains exactly on contradictory and on undetermined queries. The group needs at least two elements.

**Order matters.** The walk `a b a^-1 b^-1` for two transpositions of three points has even parity, so a parity check accepts it. Its product is a rotation, so the constraints are contradictory (`Packing` L262).

## 7. How much must be violated

If `k` frustrated closed walks share no edge, every potential violates at least `k` edges (`Packing` L50). For each group, each `k` and each label `a` other than the identity, `k` triangles that share one vertex need exactly `k` violations (L158).

Disjoint walks are not always enough. In the complete graph on four vertices with every label odd, any two frustrated closed walks share an edge (L221), yet every potential violates at least two edges (L198).

Weights close this gap (L28). Give walk `i` a weight `y_i >= 0` so that no edge carries more than its cost. Then every potential pays at least the sum of the weights.

| Graph, all labels odd | Disjoint walks | Weighted walks | True minimum |
|:--|:--|:--|:--|
| Complete graph on 4 vertices | 1 | 2 (weight 1/2 on 4 triangles) | 2 |
| Complete graph on 5 vertices | 2 | 10/3 (weight 1/3 on 10 triangles) | 4 |

The disjoint count in the second row is a hand argument, not a Lean theorem: three disjoint odd cycles on ten edges would all be triangles, but two disjoint triangles leave a four-cycle.

In that row whole-number costs allow rounding up, and the checker accepts that step (`Checker` L533). Rounding does not close every gap in general. Among the 64 parity labellings of the four-vertex graph, disjoint cycles give the true minimum in 56 and fall short by one in 8.

## 8. Width of an exact interface

One side knows `u`, the other knows `v`, and a message from an alphabet of size `M` must be enough to compute `f(u, v)`.

- If `f` has `r` different rows and `M < r`, every encoder and decoder fail on some pair (`Interface` L36). This also holds when both sides use randomness and no error is allowed (L93).

- A **fooling set** is a list of pairs with the same value, in which swapping partners between any two pairs changes at least one value. A set of size `r` forces the failure onto its own grid (L45), and forces any two-way conversation to have at least `r` transcripts (L224).

| Predicate | One-way messages | Two-way bits | Lean |
|:--|:--|:--|:--|
| Equality of `k`-bit strings | exactly `2^k` | at least `k` | L263 |
| Disjointness of subsets of `k` points | exactly `2^k` | at least `k` | L319 |
| Is `s` connected to `t`, on `k+2` vertices | at least `2^k` | at least `k` | L395 |
| Completing a product in a finite group | one per element | | L333 |

For connectivity a stronger one-way bound holds. If one side may hold any graph on the middle vertices, it needs a different message for every partition into components (L461). For 3, 4 and 5 middle vertices these are 5, 15 and 52 messages.

**Repetition does not help.** If a message passes through any number of independent uses of a channel with coefficient below 1, an exact answer cannot depend on the sender at all (L126).

## 9. The parts together

`Coupling` L48 states the comparison for one word over a finite group. In series, separating two starts costs total error at least `1 - alpha(Q)^L > 0`. Side by side, the fiber holds the exact product, the chain keeps the law `mu P^L`, and passing the fiber on exactly takes at least as many messages as the group has elements.

`Coupling` L73 joins Sections 5 and 6. The fiber reads the labels along a walk from `u` to `v`. If the constraints are satisfiable, the output is the value that every potential assigns to the pair, with probability 1. If they are contradictory, a frustrated closed walk of at most `n` steps exists, and the output has the law of the free chain.

## 10. Certificates and tests

The checker lists every fault it finds. In Lean, an empty list implies the stated claim for each kind.

| Kind | What an accepted certificate proves | Soundness |
|:--|:--|:--|
| `chain` | Coefficient, exact distance after a word, ceiling, error floor | `Checker` L118 |
| `shield` | Exact separation forever | L165 |
| `power` | Coefficient of a power is below 1, so nothing is separated forever | L224 |
| `split` | Exact joint law, quiet marginal, output law | L353 |
| `potential` | All constraints hold | L426 |
| `frustrated` | No potential exists | L448 |
| `packing` | Exact minimum cost over all potentials | L533 |
| `fooling` | One-way failure below `r` messages, two-way bound | L609 |
| `rows` | One-way failure below `r` messages | L646 |

Reachability is computed by merging component names, and that computation is proved to match connectivity in the union of the two edge lists (L809).

**Results.** 37 of 37 genuine certificates pass. 70 of 70 tampered ones fail with the full tag list named in the harness, and each of the 30 tags occurs. 29 of 29 malformed inputs are refused, among them floating point, repeated keys, fractions not in lowest terms and labels outside the group.

Three of the 70 cases did not match on the first run. One prediction had missed a second fault and was corrected. Two edits did not do what their names said, one of them a harmless change that was rightly accepted, and they were replaced. One more input was rewritten at the same time.

The Lean kernel evaluates its own checker on the same 107 certificates and obtains the same tag lists. Further tests in the harness:

| Test | Size | Outcome |
|:--|:--|:--|
| Contraction and best readout on generated matrices | 800 pairs of laws | bound holds in all, equality in 210 |
| Zero patterns of matrices | 343 for 3 states, 50,625 for 4 | first overlap by depth 3 and 5; 54 and 4,082 patterns separate forever |
| All labellings of four small graphs | 2,818 | exactly one certificate each, matching a search over all potentials |
| All 0/1 tables of size 3 by 3 | 512 | smallest exact alphabet equals the number of different rows |
| Change of one entry in a genuine certificate | 3,533 | 2,532 rejected, 835 refused as malformed, 166 accepted; 157 of these confirmed true by separate code, 9 too large to search |

## 11. Limits

- The chain is homogeneous in Section 4. The product bound for changing matrices is one-directional.

- The interface bounds are for zero error. With a small allowed error, randomized equality needs far fewer messages.

- Weighted walks prove lower bounds. They do not always reach the minimum, as the five-vertex graph shows before rounding.

- The verdict of Section 6 is a definition by cases in Lean, not a program. The certificates are the computable form.

- The Python and Lean checkers agree on the stored certificates. Their equality on all inputs is not proved.

- Sizes in the Python checker are capped at 64 states, vertices or edges and 1,024 list entries.

## 12. What is known and what is added

**N0, known.** The mathematics of each part is classical.

- Contraction coefficient: R. L. Dobrushin, Theory of Probability and its Applications 1, 1956.

- First power with overlapping rows: M. Akelbek and S. Kirkland, Linear Algebra and its Applications 430, 2009, for primitive matrices.

- Zero-error use of a noisy channel: C. E. Shannon, IRE Transactions on Information Theory 2, 1956.

- Balance of signed graphs: F. Harary, Michigan Mathematical Journal 2, 1953. Group labels: T. Zaslavsky, Journal of Combinatorial Theory B 47, 1989.

- Weighted packing and the five-vertex exception: B. Guenin, Journal of Combinatorial Theory B 83, 2001, with a [short proof by A. Schrijver](https://homepages.cwi.nl/~lex/files/guenin2.pdf).

- Fooling sets: A. C. Yao, 1979, and R. J. Lipton and R. Sedgewick, 1981, both at the ACM Symposium on Theory of Computing. Partitions and connectivity: A. Hajnal, W. Maass and G. Turan, same symposium, 1988.

- A public [Lean library for communication complexity](https://communication-complexity-group-project.github.io/communication-complexity-lean/CommunicationComplexity/Deterministic/Rectangle.html) already contains the fooling-set bound.

**N1, added.** One development on the Lean core library that joins contraction and its exact boundary, the guarded product with its marginal identity, contradiction certificates for commutative and noncommutative labels, weighted violation bounds, and interface bounds. All of it feeds one tested format for exact certificates.

A brief web search on 27 December 2026 found no earlier formal proof of Dobrushin's coefficient or of balance for labelled graphs. That is weak evidence, and no claim rests on it.

**N2, none.** No new theorem of independent mathematical weight is claimed.

## 13. Reproduction

The Lean project has 425 named theorems: 278 in the theory files and 147 generated from the certificates. `lean/check.sh` builds it, rejects forbidden tokens and imports from outside, prints the axioms of every theorem, and replays all declarations in a fresh kernel. Every theorem uses at most `propext`, `Classical.choice` and `Quot.sound`.

The harness gives the same output byte for byte with `-I -B`, `-I -O -B` and `-I -B -W error`, with nothing on the error stream. `receipt.json` holds the checksums of the checker, the harness and the generated Lean files.
