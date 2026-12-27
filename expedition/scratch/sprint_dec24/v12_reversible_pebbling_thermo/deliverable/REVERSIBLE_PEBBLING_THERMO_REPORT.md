# Space, time and dissipation of reversible computation

A computer that never erases data can, in principle, lose as little energy as one likes. This report states when that is true, what it costs in memory and time, and why noise ends it. The results are exact formulas, proved in Lean 4 and tested by a separate Python program in exact fractions.

Two common claims are both incomplete. "Every logic gate costs at least `kT ln 2`" is false for gates that erase nothing. "Slow reversible switching computes for almost nothing" fails when memory is short or when bits flip on their own.

Line numbers such as (L1197) refer to `lean/ReversiblePebblingThermo.lean`.

## 1. The pebble game

A computation of `n` steps is a path with nodes `1` to `n`. A pebble on a node means that this intermediate result is in memory, so the number of pebbles is the memory in use. A general graph works the same way, with several inputs per node.

A move places or removes one pebble. If all inputs of the node carry pebbles, the move can be undone, because the result can be recomputed. Removing a pebble without that support destroys the result. This is an erasure, and the game counts erasures (`Run`, L62).

The classical game allows any number of erasures. Bennett's reversible game allows none. A run "ends clean" if the only pebble left is on the output. The number of moves includes both placements and removals.

## 2. Memory against erasures on a path

| Statement, `s` pebbles and `e` erasures | Theorem |
|---|---|
| Two pebbles and `n - 2` erasures compute any node `n >= 2` in `2n - 1` moves | `irreversible_two` (L1239) |
| One pebble never passes node 1, with or without erasing | `one_pebble` (L1281) |
| Ending clean: `n <= (e + 2) * 2^(s-2)` for `s >= 2` | `erasure_law` (L466) |
| The fewest erasures are `ceil(n / 2^(s-2)) - 2`, or 0 if that is negative | `erasures_exact` (L1179) |
| Without erasing, a clean end exists iff `n <= 2^(s-1)` | `reversible_iff` (L1197) |
| Any end: no pebble passes `2^s - 1 + e * 2^(s-2)`, for `s >= 2` | `erasure_reach` (L482) |
| That bound is attained | `reach_sharp` (L1225) |

With 1, 2, 3, 4 and 5 pebbles, a clean reversible run reaches nodes 1, 2, 4, 8 and 16. If pebbles may stay behind, it reaches 1, 3, 7, 15 and 31. Exhaustive search over all configurations gives the same numbers.

The upper bounds hold for every strategy. The proof keeps a list of the pebbles on the board, as if they had been placed one at a time. Each stands at most a fixed power of two above an earlier one, and each erasure buys a limited extension (`Run.tower`, L393). No move can break this description, so the farthest pebble stays bounded.

## 3. Time against memory without erasures

Any strategy can be split at one midpoint. Reach node `m` with `s` pebbles, go on to node `n` with the remaining `s - 1`, then clear node `m` with `s - 1`. The least number of moves `F(n, s)` is therefore the minimum over `m` of `F(m, s) + F(m, s-1) + F(n-m, s-1)`.

Lean proves both directions: every such split is realised by a run, and no run is shorter than the best split (`run_cost`, L746 and `least_moves`, L919).

| Consequence | Theorem |
|---|---|
| Bennett's halving strategy reaches node `2^k` with `k + 1` pebbles in `3^k` moves | `bennett` (L990) |
| It is not the shortest: node 8 with 4 pebbles takes 25 moves, not 27 | `bennett_not_optimal` (L994) |
| Recursion depth `j` reaches `C(s-1,0) + ... + C(s-1,j)` nodes in `C(s-1,0) + 2 C(s-1,1) + ... + 2^j C(s-1,j)` moves | `Cost.binomial` (L1057) |
| Every node beyond the budget costs two extra moves: at least `2n - 1 + 2(n - s)` | `overhead` (L944) |
| The minimum `2n - 1` needs one pebble per node | `no_overhead` (L950) |
| Exactly `4n - 2s - 1` moves for `s <= n <= 1 + s(s-1)/2` | `exact_window` (L1037) |
| At the smallest memory, node `2^k` needs at least `k * 2^k + 1` moves | `superlinear` (L976) |

The last row is the trade-off. With memory cut to the minimum, time per step grows at least with the logarithm of the length. The true minimum lies between that bound and Bennett's count.

| Node, with smallest memory | Lower bound | Least moves | Bennett |
|---|---|---|---|
| 8, 4 pebbles | 25 | 25 | 27 |
| 16, 5 pebbles | 65 | 71 | 81 |
| 64, 7 pebbles | 385 | 531 | 729 |
| 256, 9 pebbles | 2,049 | 3,835 | 6,561 |

A price table makes such a minimum checkable. If its entries never rise faster than the recursion allows, each entry is a lower bound for every strategy (`PriceTable.bound`, L1101).

## 4. Other graphs

If all `N` nodes of a graph feed into the output, every run that ends clean needs at least `2N - 1` moves, erasing or not (`dag_time_floor`, L1375). With one pebble per node, that minimum is reached without erasing (`dag_full_space`, L1397). Recomputation is therefore always a consequence of saving memory.

A complete binary tree with `h >= 2` levels needs at least `h + 1` pebbles, erasing or not (`tree_floor`, L1850). With erasing, `h + 1` are enough (`tree_irreversible`, L1630). Without erasing, `2h - 1` pebbles and `(4^h - 1)/3` moves are enough (`tree_reversible`, L1639).

The upper bound `2h - 1` is not the exact reversible number. Search gives 3, 5 and 6 pebbles for 2, 3 and 4 levels, and `2h - 1` is 7 for 4 levels.

## 5. Charging a capacitor

Raising a capacitor `C` from 0 to `V` in `N` voltage steps turns `C/2` times the sum of the squared steps into heat. This follows from the energy balance between source and capacitor (`energy_balance`, L2040).

| Statement | Theorem |
|---|---|
| `N` equal steps lose `C V^2 / (2N)`, one `N`-th of a single abrupt step | `equal_steps` (L2047), `abrupt_ratio` (L2082) |
| No schedule of `N` steps loses less, whether or not it is monotone | `charging_floor` (L2066) |
| Only equal steps reach the minimum | `charging_unique` (L2070) |
| Heat times duration is at least `R Q^2` for charge `Q` through resistance `R` | `drag_floor` (L2117) |
| For currents constant on intervals, only one constant current reaches it | `drag_unique` (L2121) |
| The same bound holds for any linear, positive notion of integral | `drag_integral` (L2138) |

Example: `C = 2` and `V = 3`. Voltages 0, 1/2, 1, 5/2, 3 lose 3 units, and four equal steps would lose 9/4.

## 6. Memory, time and energy together

Suppose every move sends a charge `Q` through a resistance `R`, and the moves run one after another within total time `T`. A strategy with `L` moves then loses at least `R Q^2 L^2 / T`, with equality for equal move times (`gates_floor`, L2172 and `gates_unique`, L2175).

Combined with Section 3, every reversible strategy for node `n` with `s` pebbles loses at least `R Q^2 F(n,s)^2 / T` (`pareto_wall`, L2197). The bound is reached at every `T` (`pareto_wall_met`, L2207). Having no erasures does not make a fast computation free: the loss grows with the square of the recomputation factor.

If each erasure also costs a fixed energy `w > 0`, the total loss can be pushed below every target iff `n <= 2^(s-1)` (`vanishing_iff`, L2257). Otherwise, for `s >= 2`, the slow limit is `w` times the fewest erasures (`erasure_wall`, L2221 and `slow_limit`, L2244).

Node 64 shows the whole range. The last column compares the shortest reversible run with the erasing run that uses two pebbles, 127 moves and 62 erasures. Beyond that total time, in units of `R Q^2 / w`, the reversible run loses less (`crossover`, L2280).

| Pebbles | Fewest erasures | Least moves without erasing | Break-even time |
|---|---|---|---|
| 2 | 62 | impossible | |
| 4 | 14 | impossible | |
| 6 | 2 | impossible | |
| 7 | 0 | 531 | 132916/31 |
| 8 | 0 | 369 | 1936 |
| 12 | 0 | 231 | 18616/31 |
| 32 | 0 | 191 | 10176/31 |
| 64 | 0 | 127 | 0 |

## 7. Noise

Stored bits flip on their own at some rate. Correcting them produces a record of the errors, called the syndrome, and that record must be reset. Longer exposure means more flips, so slowness has a price too.

Each reset bit is assumed to cost `w`. Lean uses `4p(1-p)` in place of the binary entropy of a flip probability `p`. For `p <= 1/2` it is at least `2p`, so the reset cost is at least linear in the exposure time (`syndrome_floor`, L2379).

The loss per move is then `A/t + B t`, where `A = R Q^2` is drag and `B` is the reset cost per unit of time.

| Statement | Theorem |
|---|---|
| At every speed the square of the loss is at least `4AB` | `dual_floor` (L2303) |
| If `A = B t0^2`, the least loss is `2 B t0`, reached only at `t = t0` | `dual_unique` (L2315) |
| Drag and reset cost are equal exactly when `A = B t^2` | `dual_balance` (L2325) |
| The floor is sharp even when its square root is irrational | `dual_sharp` (L2329) |
| With `B = 0` the loss falls below every target | `noise_free_escape` (L2354) |
| A whole reversible run loses at least `2 B t0 F(n,s)`, and this is reached | `fault_tolerant_wall` (L2412), `fault_tolerant_met` (L2423) |
| Erasing does not help either: at least `c (2n - 1)` for every `c >= 0` with `c^2 < 4AB` | `noisy_no_escape` (L2433) |

The linear law stops at flip probability 1/2. Two results cover what lies beyond. If the best time would fall outside the valid range, the loss is smallest at the edge of the range (`dual_window`, L2362).

If flips saturate as `bt/(1+bt)`, with `A` and `b` positive, the loss at every speed is at least the smaller of `w` and `A b` (`saturating_floor`, L2386).

The harness also computes one case without a Lean theorem. Suppose all `s` cells are exposed for the whole run. At the best total time the loss is then proportional to `F(n,s)` times the square root of `s`. For node 64 the best budget is 12 pebbles, neither the smallest possible (7) nor the largest useful (64).

## 8. A supply of fresh bits

A machine can avoid resetting by writing each syndrome into fresh memory. A bank of `K` bits that spends `m` bits per cycle lasts at most `floor(K/m)` cycles (`bank_lifetime`, L2456), and it can last that long (`bank_lifetime_met`, L2467).

Reversible bookkeeping does not get around the count. If each cycle is reversible, accepts any of `2^m` syndromes, and all states fit into `K` bits, the same limit holds (`bank_exhausted`, L2522). With 1000 bits and 6 per cycle, that is 166 cycles.

This count treats all syndromes alike. Rare errors could be compressed, so `m` should be read as the bits per cycle that cannot be compressed away.

## 9. One form for all the energy bounds

Each energy bound is proved by an identity of the form `scale * (cost - floor) = sum of price * slack`. The scale is positive, and no price or slack is negative (`Margin`, L1965). The floor follows at once, and equality holds exactly when every product is zero (`Margin.tight`, L1981).

| Bound | Scale | Price | Slack | Theorem |
|---|---|---|---|---|
| Charging in steps | 1 | `C/2` | `(step - V/N)^2` | `charging_margin` (L2054) |
| Charging in time | `T` | `R d_i` | `(T I_i - Q)^2` | `drag_margin` (L2103) |
| Many gates in time `T` | `T` | `R Q^2 / t_i` | `(T - N t_i)^2` | `gates_margin` (L2159) |
| Best speed under noise | `t` | `B` | `(t - t0)^2` | `dual_margin` (L2308) |

Two such identities add up to a third (`Margin.add`, L2007). The form alone carries no physics, because any true bound can be written with a single term. The content is in the prices and slacks.

## 10. The certificate checker

A certificate is a finite list of numbers that proves one statement. The checker reads 16 kinds: schedules, shortest schedules, unreachable nodes, erasure counts, tree floors, charging, drag, the walls of Sections 6 and 7, reset costs, banks and margin identities.

For every kind, Lean proves that an accepted certificate implies its claim (`check_sound`, L2823). For schedules it also proves the converse, that every valid run is accepted (`schedule_complete`, L2656). For the other kinds, a rejection does not show that the underlying statement is false.

The suite holds 30 genuine and 50 tampered certificates. Each tampered one was assigned its fault in advance, and all 31 fault tags occur. The Lean kernel evaluates the same 80 certificates and reaches the same verdicts (`genuine_accepted`, L3067 and `tampered_rejected`, L3074). Six malformed inputs, such as a floating-point number, are rejected in Python only.

The Python checker is written to apply the same rules as the Lean one, but it is not itself proved correct. The link is agreement on these 80 certificates.

## 11. What is assumed

| Assumption | Where it enters |
|---|---|
| Each erasure costs a fixed energy `w`. Landauer's principle gives `kT ln 2` per bit at constant temperature, if the erased bit is random given everything still in memory | Sections 6 to 8 |
| The resistance is constant, and leakage is ignored | Sections 5 to 7 |
| Every move transports the same charge | Sections 6 and 7 |
| Moves run one after another. Parallel moves could finish sooner at the same loss per move | Sections 6 and 7 |
| The binary entropy is at least `4p(1-p)`. This is a known inequality, not proved here | Section 7 |
| Flips are independent and their probability is linear in time up to 1/2 | Section 7 |

None of these is derived from the quantum dynamics of many particles. No device was measured or simulated.

## 12. Earlier work and what is new

N0 marks facts known before. N1 marks known parts in a new combination or in machine-checked form. N2 would mark a new principle, and none is claimed.

| Result | Status |
|---|---|
| Cost of erasure | N0, Landauer [1] |
| Reversible computation and the halving strategy | N0, Bennett [2, 3] |
| Move recursion, clean ceiling `2^(s-1)`, binomial bounds | N0, Knill [4], Theorems 2.1 and 2.3, Lemmas 2.9 and 2.10 |
| Ceiling `2^s - 1` with pebbles left behind, description of reachable configurations | N0, Li, Tromp and Vitanyi [5], Theorem 1 and Corollaries 1 and 2 |
| Trading erasures for memory | N0 as a strategy: [5], Lemma 1, uses one erasure more than the exact count. The matching lower bound for every `e` is proved here; it was not found in [4] or [5] |
| Trading time and memory for energy in reversible machines | N0 as an idea, Li and Vitanyi [6] |
| Stepwise charging and its `1/N` law | N0, see [9] |
| All of these in one Lean development with certificates | N1 |

Chan [7] relates the reversible game to two other pebble games. The exact reversible number for trees is characterised by Komarath, Sarma and Sawlani [8], and only the bounds of Section 4 are proved here.

The theorem statements of [4] and of the arXiv version of [5] were read for this comparison, and the other entries were not checked in detail. This was not a systematic literature search. As a separate test, all 2,000 entries of Knill's printed tables (`n` up to 100, `s` up to 20) agree with the recursion used here.

## 13. Verification

| Check | Result |
|---|---|
| Lean build | No errors, no warnings, core library only |
| Named theorems | 202, all audited. Each uses at most `propext`, `Classical.choice` and `Quot.sound` |
| Compiled constants | 1,120 theorems including generated ones, 431 other constants, none an axiom |
| Fresh kernel replay | Every declaration accepted again, starting from an empty environment |
| Python, three modes | Exit 0, empty error stream, identical output |
| Exact checks | 29,004 in total: 20,794 scan the syntax of the two programs for `assert` and floating-point literals, 8,210 test the mathematics and the certificates |
| Exhaustive search | Paths with up to 33 nodes, 76 pairs of length and budget with erasures, trees up to 4 levels, all 75 ordered graphs with up to 4 nodes |

| Part of the Lean file | Theorems |
|---|---|
| Pebble games on graphs and paths (parts 1 to 4) | 85 |
| General graphs and trees (parts 5 and 6) | 36 |
| Sums, certificates and charging (parts 7 to 9) | 34 |
| Energy walls, noise and fresh bits (parts 10 to 12) | 36 |
| Checker and suite (parts 13 and 14) | 11 |

`README.md` lists the commands. `lean_replay.txt` holds the axioms of each theorem, and `receipt.json` holds every verdict.

## 14. Open points

The exact least number of moves at the smallest memory has no closed formula here, only the recursion and the bounds of Section 3. Parallel moves and leakage would change the energy formulas. Coupling the loss to the number of exposed cells is computed for one node and not proved in general.

## Sources

[1] R. Landauer, Irreversibility and heat generation in the computing process, 1961, doi 10.1147/rd.53.0183

[2] C. H. Bennett, Logical reversibility of computation, 1973, doi 10.1147/rd.176.0525

[3] C. H. Bennett, Time/space trade-offs for reversible computation, SIAM Journal on Computing 18, 1989, 766-776

[4] E. Knill, An analysis of Bennett's pebble game, 1995, https://arxiv.org/abs/math/9508218

[5] M. Li, J. Tromp, P. Vitanyi, Reversible simulation of irreversible computation, Physica D 120, 1998, 168-176, https://arxiv.org/abs/quant-ph/9703009

[6] M. Li, P. Vitanyi, Reversibility and adiabatic computation: trading time and space for energy, Proceedings of the Royal Society A 452, 1996, 769-789

[7] S. M. Chan, Just a pebble game, 2013, https://eccc.weizmann.ac.il/report/2013/042/

[8] B. Komarath, J. Sarma, S. Sawlani, Pebbling meets coloring: reversible pebble game on trees, 2016, https://arxiv.org/abs/1604.05510

[9] An analytical model for stepwise adiabatic driver energy consumption, 2022, https://arxiv.org/abs/2210.16680
