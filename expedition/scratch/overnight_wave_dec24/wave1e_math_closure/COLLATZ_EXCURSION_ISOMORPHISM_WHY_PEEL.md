# Collatz runs of 1s as an instance of the L-step excursion program

Sources: `plasma-ai/collatz` @ `356812b5` (L21, L27, L28, L39); `Foundation-0/quotient-lp-bounds` PR #19 @ `2b4f82c` (open).
Files: `lean/CollatzExcursion.lean`, `verify_collatz_excursion_isomorphism.py`.

## Answer

The Collatz obstruction is an instance of the excursion program, and the "runs of trailing 1s" part is exactly its `L = ∞` case. Three statements in the brief need correcting.

1. **The bound `(L+1)|V|` is not violated.** It is a theorem: if a cap-`L` program is infeasible, some refuting cycle has at most `(L+1)|V|` edges. The orbit of `2^m − 1` with `m > L` breaks the *hypothesis* that runs stay within `L`. It lies outside what the theorem covers.
2. **The run of 1s refutes no finite `L`.** Its loop (at the residue of `−1`) is a negative cycle only when runs are uncapped.
3. **The obstruction does not wait for `L → ∞`.** Every cap `L ≥ 2` already fails, at every level `2^k`, because of the 3-edge cycle `−5 → −7 → −10 → −5`. It has two odd steps, one even step, and ratio 9/8 > 1.

So the exact threshold is: **a size-times-residue potential exists iff `L ≤ 1`** (Lean: `feasible_iff_cap_le_one`).

This is a specialization (one program embedded in another), not an isomorphism of theories. It does not bear on whether the Collatz conjecture is true.

## Dictionary

`T(n) = (3n+1)/2` for odd `n`, `n/2` for even `n`.

| Excursion program | Collatz |
|---|---|
| vertex | residue mod `2^k` |
| negative edge, weight `−r` | odd step, `r = log(3/2)` |
| nonnegative edge, weight `d` | even step, `d = log 2` |
| excursion (run of negative edges) | run of odd steps, i.e. trailing 1s of `n` |
| potential `φ(vertex, run counter)` | log of the gauge `g` in `n·g(n)` |
| refuting cycle | cyclic parity word with `3^a > 2^ℓ`, i.e. a negative rational periodic point |

The Lean file works over any ordered group and uses only `0 < r`, `r ≤ d`, `d < 2r`. For the logs these are `3 ≤ 2²` and `2³ < 3²`. The logs themselves are not formalized; the integer theorems below avoid them.

In L27 the letter `L` is a window length. Here `L` is always the run cap.

## What is proved in Lean

Core only (Lean 4.36.0), importing PR #19. No `sorry`; axioms are at most `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Content |
|---|---|
| `ones_run`, `ones_run_not_covered` | `2^m − 1` takes `m` odd steps; for `m > L` its path is not `L`-bounded |
| `neg_one_loop`, `uncapped_infeasible` | the loop at `−1` makes the uncapped program infeasible for every `k` |
| `odd_cycle_never_refutes` | a cycle of odd steps only never refutes a finite cap |
| `neg_five_refutes` | for `L ≥ 2`, a 3-edge refuting cycle for every `k`, and `3 ≤ (L+1)2^k` |
| `feasible_iff_cap_le_one` | feasible iff `L ≤ 1` |
| `gauge_fails` | integers only: a positive gauge of (residue, run counter) rises within one odd-odd-even turn |
| `bounded_gauge_fails` | integers only: if `1 ≤ g ≤ B`, then for every window `W` some `n` has `n·g(n) < T^j(n)·g(T^j n)` for all `1 ≤ j ≤ W` |
| `isolated_odd_reaches_one` | an orbit with no two consecutive odd steps reaches 1 |

`bounded_gauge_fails` places no restriction on how `g` depends on `n`, so it also rules out bounded gauges that use the whole history and windows that vary with `n` but stay `≤ W`.

## How L21, L27, L28 fit

- **L27(i)** is the `L = ∞` case. Its window walks around the loop at `−1`, the gauge cancels, and what remains is growth.
- **L28** uses the word `10111`, which is the periodic point `−103/49`: longest run 4, ratio 81/32. That is a *finite-cap* refutation, for caps `L ≥ 4`.
- **L21** counts classes that have not dipped. With cap 1 there are none from level 2 on. With cap 2 they persist: 9 at level 20 and 409 at level 40.

## Does an explicit cap on runs rescue L27(i)?

For fixed `k` and `L` the question is decidable, and the answer is known in full:

- **`L = 1`: yes.** The certificate exists and proves those orbits reach 1. 394 of the first 20,000 integers qualify.
- **`L ≥ 2`: no.** It breaks at `−5`. The integers `n = 8^m·u − 5` have runs of length at most 2 for `m` turns while growing by `(9/8)^m`.
- **Repair:** also require at least `R` even steps after each run of at most `L` odd steps. A certificate exists iff `3^L < 2^(L+R)`.

| L | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| least R | 1 | 2 | 2 | 3 | 3 | 4 | 5 | 5 |
| descent for `n >` | 1 | 0 | 3 | 1 | 16 | 2 | 1 | 3 |

The repair table is checked in Python and by hand, not in Lean.

## Why-peel (SOP-27)

1. **Why do finite-level potentials fail?** Some closed walk in the residue graph has negative total weight.
2. **Why is there one?** Residues mod `2^k` cannot tell a positive integer from a negative one. `n` and `n − 2^k·u` share a vertex, so every negative cycle of `T` appears in the graph.
3. **Why does capping runs not remove them?** A cap removes only cycles with long runs. `−1` goes at any finite cap; `−5` has runs of 2 and stays.
4. **Why does a bigger modulus or bounded history not help?** Positive integers follow the `−5` cycle for as long as we like (`8^m·u − 5`). A bounded gauge can offset only a bounded factor, and `(9/8)^m` is unbounded.
5. **Bedrock:** `T` has negative rational cycles with `3^a > 2^ℓ`. A gauge must react to closeness to each of them. At cap 2 there are already infinitely many: the words `(110)^i 10` for `i ≥ 3`.

**Working backward from success.** If `n·g(n)` never rises, then `g` cannot extend continuously and positively to any negative rational cycle. This is a hand proof. It says where a working `g` must blow up or vanish, and it is the useful output of the peel.

**False-bedrock sieve**

| Test | Result |
|---|---|
| T1: relabel, try a concrete instance | Same threshold for `3x−1`, where the cycle is the real one 5, 7, 10. So the obstruction is not special to `3x+1`. `5x+1` fails already at cap 1. |
| T2: drop a hypothesis | Dropping residues entirely (`bounded_gauge_fails`) still fails, so "finite quotient" was not bedrock; "bounded gauge" is the real hypothesis. |
| T3: look for the boundary | `L = 1` works and `L = 2` fails, so "unbounded runs" was a false bedrock. |
| T4: exact bound with a witness | 3 edges is the shortest refuting cycle for finite `L ≥ 2`, and `−5` attains it. |

**Not ruled out:** stopping times unbounded in `n`; gauges unbounded near every negative cycle; potentials not of the form size times gauge. For L28's family `g(t(n))` with `g` unbounded, failure at bounded windows is a paper argument plus a Python check (`g = 7^t`, `W = 60`), not Lean.

## Credit and novelty

Tag **N1**: exact and incremental. The cycle `−5` and its growth `(9/8)^m` are already in L39 of `plasma-ai/collatz`, used there against one particular rule. The link between parity words and rational cycles is classical (Terras, Lagarias). New here: the sharp threshold `L ≤ 1`, the identification with the excursion program, the bounded-window result, and their Lean proofs. I found no N2 claim to make.

## Receipts

| Check | Result |
|---|---|
| `lean` 4.36.0 | 0 errors, 0 warnings, about 1 s |
| `leanchecker` (without `--fresh`) | passed |
| `con-leche --verified` on the exported theorems | accepted, 2,188 declarations |
| Python verifier in `-I -B`, `-I -O -B`, `-I -B -W error` | passed, identical output, under 1 s, no bare `assert` |
| Python receipt | `4841f5ed8b2833460268a447c0a4509097024e2ec3cfc64425e94961ec8bb930` |

The build lock was not needed: no Mathlib was touched. To build, put `CollatzExcursion.lean` next to the `ExcursionDeficit` directory of PR #19 and run `lean` 4.36.0 with that directory on `LEAN_PATH`.
