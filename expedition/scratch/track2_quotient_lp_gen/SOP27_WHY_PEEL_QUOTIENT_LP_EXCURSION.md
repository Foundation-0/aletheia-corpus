# SOP-27 why-peel: bounded-excursion deficit composition

**In plain words.** A cost guess may be wrong for up to `L` steps in a row. A small table of numbers, one per class and counter value, repairs it for paths of every length. If no table exists, a short losing loop explains why. This page asks why that works and where it stops.

Public copy without internal IDs: `studies/excursion_deficit_composition/WHY_IT_WORKS.md`.

## Two corrections to the brief

| Brief said | What is true | Evidence |
|---|---|---|
| The dual cycle has length at most `\|V_Q\|` | At most `(L + 1) * \|V_Q\|`. The bound `\|V_Q\|` is false | `refutingCycle_length_tight`. On the KG-MLC-1 graph at `L = 5`: 6 classes, shortest cycle 8 edges |
| `L = 0` fails | The `L = 0` program is always solvable by `φ = 0`. Coverage fails, and no ordinary potential exists because of the class loop `D -> D` of weight `-1/4` | `zero_horizon_feasible`, `dip_no_potential` |

The bound `|V_Q|` is right for a different object. If a path breaks the limit and `L + 1 >= |V_Q|`, an all-negative closed walk with at most `|V_Q|` edges exists (`long_excursion_closes_cycle`). The source derivation used this case.

## Layers

**Layer 1. Why does the global length `n` drop out?** The inequality `φ dst <= φ src + wt` telescopes, so a path weighs at least `φ(end) - φ(start)`. The potential lives on a finite set, so the bound has no `n` in it. Lean: `excursion_walk_bound`.

**Layer 2. Why is depth `1 + L` the right local scale?** The quotient merges states and creates loops no real path repeats. A counter with values `0..L` removes them. After `i` negative steps, `L - i` more are allowed, so the `L + 1` residual languages differ and `L + 1` memory states are needed. That minimality remark is on paper only.

**Layer 3. Why a dichotomy, with no middle case?** A walk with `(L + 1) * |V_Q|` edges repeats a lifted vertex and contains a closed piece. A negative piece can be pumped. If no piece is negative, cutting pieces never raises the weight, so short walks decide the minimum and the minima form a potential. Lean: `excursion_dichotomy`, `excursion_bound_attained`.

**Layer 4. Why does `|S|` not appear in the cycle length?** The pigeonhole acts on lifted classes. The concrete system enters only through `ProjectsTo` and the run bound. Both must still be shown for the concrete system, and on a listed system that check grows with `|S|`.

**Bedrock.** Telescoping in an ordered additive group, plus the pigeonhole principle on a finite graph. "A cycle defeats every bound" needs one more fact, the Archimedean property.

## T1 to T4

| Sieve | Test | Verdict |
|---|---|---|
| T1 label swap | Remove search, heuristics, dynamics. A finite weighted graph and a counter remain | Pass. "Excursion" is a label. The working part is finite memory, so any finite automaton could replace the counter (paper remark, not in Lean) |
| T2 drop a hypothesis | Infinite classes: a line of `-1` edges has no cycle and no bound. No run limit: loop `-1/4` with an exit has bound `-L/4` for each `L` and none overall. No Archimedean property: cycle `(0,-1)` in dictionary order stays above `(-1,0)` | Pass. Each hypothesis is needed |
| T3 counterexample boundary | Triangle `-1,-1,1` at `L = 2`: infeasible, multipliers `1,1,1`, right side `-1`. At `L = 1` the same triangle is feasible | Pass. The boundary is exact |
| T4 exact bound | `(L + 1) * \|V_Q\|` holds always and is attained for `\|V_Q\| = 1`, every `L >= 1`. Tightness for larger `\|V_Q\|` is not shown | Pass, with that open point |

**False bedrock found.** "Local excursion depth beats the global period" sounds like the deepest reason. It is layer 2. Below it the statement is finite memory plus pigeonhole, and that part is classical.

## The obstruction as `L` grows

- On a fixed finite quotient, runs of every length force an all-negative class cycle. No potential on that quotient can then exist. The remedy is a different guess, a finer quotient, or another argument.
- KG-MLC-1 shows the approach: bounds `0, -1/4, -1/2, -3/4, -1` for `L = 0..4`, then infeasible from `L = 5`.
- **Collatz trailing ones.** For the halved map, `2^k m - 1` with `m` odd goes to `3 m 2^(k-1) - 1`. The run of odd steps equals the number of trailing ones, which is unbounded. The class of `-1` modulo `2^k` has an odd loop for every `k`. This is the 2-adic fixed point `-1`. The method does not apply to residue quotients, and nothing follows about the conjecture.
- **Parabolic cascades.** `x -> x + x^2 + e` needs about `pi / sqrt(e)` steps to pass the origin, so no `L` is uniform as `e -> 0`. This is a comparison of failure modes. No typed map to the MLC argument is proved here.

## Links to other repositories

| Repository | Status |
|---|---|
| `mcproof` | Its `zeroSelfLoop_deficit_composition` is recovered with an identical statement (compared as text). The definitions are restated, since the study does not import `mcproof` |
| MLC Mechanism B | Source of the question. The two-case shape matches. No theorem about conformal moduli is used or implied |
| `continuum` | Not used and not checked in this pass |
