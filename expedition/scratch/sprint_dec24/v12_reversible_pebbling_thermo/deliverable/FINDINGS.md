# Findings

A pebble on a node means that this intermediate result is in memory. Line numbers refer to `lean/ReversiblePebblingThermo.lean`.

| Question | Exact answer | Witness | Theorem |
|---|---|---|---|
| How far without erasing, ending clean? | Node `n` iff `n <= 2^(s-1)` with `s` pebbles | 3 pebbles: node 4, never 5 | `reversible_iff` (L1197) |
| How far if pebbles may stay behind? | `2^s - 1 + e*2^(s-2)` with `e` erasures, `s >= 2`; attained | 3 pebbles, no erasure: node 7 | `erasure_reach` (L482), `reach_sharp` (L1225) |
| Fewest erasures, ending clean, `s >= 2` | `ceil(n / 2^(s-2)) - 2`, at least 0 | node 100, 5 pebbles: 11 | `erasures_exact` (L1179) |
| Space if erasing is free | 2 pebbles, `2n-1` moves, `n-2` erasures (`n >= 2`) | node 12: 23 moves, 10 erasures | `irreversible_two` (L1239) |
| Fewest moves without erasing | The divide recursion; no strategy beats it | node 8, 4 pebbles: 25, against 27 for Bennett | `least_moves` (L919), `bennett` (L990) |
| Price of small space | At least `k*2^k + 1` moves at node `2^k` with `k+1` pebbles | node 64, 7 pebbles: 531 moves, against 127 with 64 | `superlinear` (L976), `overhead` (L944) |
| Binary tree of `h >= 2` levels | At least `h+1` pebbles; `h+1` enough with erasing, `2h-1` without | 4 levels: 5 and 6 by search | `tree_floor` (L1850), `tree_reversible` (L1639) |
| Charging in `N` steps | At least `CV^2/(2N)`, only equal steps meet it | `C=2, V=3, N=6`: `3/2` | `charging_unique` (L2070) |
| Charging in time `t` | Heat times `t` is at least `RQ^2`, only constant current meets it | `R=2, Q=6, t=6`: uneven 15, floor 12 | `drag_unique` (L2121) |
| `L` least moves within total time `T` | Loss at least `RQ^2 L^2 / T`, attained | node 8, 4 pebbles, `R=2, Q=3, T=100`: `225/2` | `pareto_wall` (L2197) |
| When can the loss vanish without noise? | Iff `n <= 2^(s-1)` | node 5 with 3 pebbles always pays | `vanishing_iff` (L2257) |
| Loss `A/t + Bt` under noise | Its square is at least `4AB`; one best time, where both terms are equal | `A=18, B=1/2`: time 6, loss 6 | `dual_floor` (L2303), `dual_unique` (L2315) |
| Protected reversible run | At least `2 B t0 L`, attained, when `RQ^2 = B t0^2` | node 8, 4 pebbles: 150 | `fault_tolerant_wall` (L2412) |
| Can fresh bits postpone the reset? | For `floor(K/m)` cycles, `K` bits, `m` per cycle | 1000 bits, 6 per cycle: 166 | `bank_exhausted` (L2522) |
| Does acceptance prove the claim? | Yes, for all 16 kinds | 30 accepted, 50 rejected as predicted | `check_sound` (L2823), `tampered_rejected` (L3074) |

**Lean.** 202 named theorems, core library only, no build warnings. The fresh kernel replay passes. Every theorem uses at most `propext`, `Classical.choice` and `Quot.sound`. Record: `lean_replay.txt`.

**Python.** Three modes exit 0 with an empty error stream and identical output. Of 29,004 checks, 20,794 only scan the program source. All 31 fault tags occur. Record: `receipt.json`.

**Novelty.** N0 (known): Landauer's bound, Bennett's strategy, the path ceilings, the move recursion, stepwise charging. N1 (known parts, newly combined): one machine-checked development joining them, with certificates. No N2 (new principle) claim.

**Assumed, not derived.** Ideal resistive drag, a fixed cost per erasure, a bath at constant temperature, and a reset cost linear in exposure time (valid up to flip probability 1/2). Moves are sequential. Nothing was measured.
