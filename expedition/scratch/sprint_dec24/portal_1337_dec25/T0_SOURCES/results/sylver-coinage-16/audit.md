# Sources and checks for the Sylver Coinage classification

## Target and limitation

The [2017 update to Conway's five problems, Problem 1](https://oeis.org/A248380/a248380.pdf#page=1) asks whether the player opening with 16 wins. The corresponding term in [OEIS A248380](https://oeis.org/A248380) was unsettled at our source check. The [classification](README.md) restricts a winning responder's actions at either of two points in that game. It cannot be used to decide the opening by itself.

The quantifier on the function is important. There is **one** function for the prescribed rounds at a given starting position. A later reply that depends on both of the opponent's moves is outside the hypothesis. So is a pair of different functions chosen by round. After a small move there is no constraint. All initial moves and replies in the proof are required to be legal.

## What was known

* [Sicherman, Section 1](https://math.colgate.edu/~integers/cg2/cg2.pdf#page=3) gives the ender argument and Hutchings's theorem. This covers the odd replies to 16 and justifies the prime move used at the end of the proof.
* [Blok, Section 2](https://www.sicherman.net/sylver/Sylver_Coinage_positions_with_g%3D2.pdf#page=1) gives the pairing at 8 and 12 and a family with extra generators. [Cilibrasi](https://github.com/rudi-cilibrasi/sylver-coinage/tree/f1a77d40e6d7a70ade36c0df1030dc8b8b5436d8) gives detailed verification of pairing and finite strategies. We claim no novelty for the two affirmative examples.
* [Zhang, 7 December 2026](https://github.com/Winston6399/sylver-coinage-16-42-70/blob/f52080c1b68e85e092f3793c4f7620bc1eb8da69/paper/main.tex) resolves individual replies including 42 and 70. Comparability of winning moves is also used there. [Hughes, 11 December version](https://mathdiscoveries.org/results/sylver-coinage-openings) treats mod-four positions and ordinary semigroups, including the ordinary one with conductor 16. That monoid contains 17, which remains legal after the single opening 16.
* The [3-opening nim-values](https://doi.org/10.5281/zenodo.24749417) and the [4-opening study](https://doi.org/10.5281/zenodo.13909213) concern other questions. The even-gcd hypothesis here leaves out the 3-opening. Even within the 4-opening, determining all moves from an individual position differs from requiring one common rule on large moves across two rounds.

The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1769) records the broader prior-art screen on 12 December 2026. Checks included the game and variant spellings, 16, A248380, involutions, fixed pairings, even gcd, and the authors of the earlier examples. On another check of main `8b9b4119d`, research `7a883c68a` and the issue and pull request records, the only matching argument was the [research version](https://github.com/1337isnot1337/solved-conjectures/tree/bded8aabf87012904f4244a24af45da58901c8cc/research/sylver-coinage-16) of this proof. A reference to the game in the Conway 99-graph bibliography concerns a different one of Conway's questions. The search is bounded. OpenAlex was rate-limited and some venues were checked through indices only.

## Proof checks

The author checked the following points directly.

1. Forcing reciprocity uses the legality of the response to a second large move and the P-property of the board after a single complete round. The latter follows from winning against unrestricted play. Neither reciprocity nor growth of the reply is assumed.
2. A claim that completing **two** pairs preserves every other pair uses the third round. The [column](columns.md) and [order](orders.md) arguments use only preservation after **one** completed pair. In the residue proof, all their inputs are established before the third-round condition is used.
3. Starts have density one half within a fixed residue because only boundedly many pairs cross either end of an interval. For the directed index pairs in the column argument, the chosen parity specifies an endpoint that may be the larger one. The signed difference formula allows both possibilities.
4. In the cyclic order-eight case the first numbers in two matched classes differ by the translation between the classes. For the matching that exchanges opposite residues the doubles demand one scale for this translation, the triples a different one. The argument uses integer translations before reducing any sums to residue labels.

## Reproduction

Run the following from the repository root with Python assertions enabled.

```sh
python3 results/sylver-coinage-16/check_columns.py
```

The [checker](check_columns.py) independently constructs the reduced monoids by addition. For all 94 coprime pairs $2\le a\lt b\le21$ with $a\le12$ it asks whether an $a$-periodic matching of integer indices can preserve every pair's union of two translates. It tests either sign of every gap. For each partial choice it compares the least indices of the two-ray sets in each matched column. A common shift by $a$ preserves all tests. The ten feasible inputs have $a=2$, with $b$ odd from 3 to 21. The checker needs neither the orientation parity nor the circular drop argument. These finite cases only cross-check the proof, which covers all parameters.

The [research receipt](https://github.com/1337isnot1337/solved-conjectures/issues/1769#issuecomment-7649531820) records the original checks. No independent mathematical review or external refereeing is claimed. A later [Lean formalization](FORMALIZATION.md) covers the headline theorems.

## Finite memory

The [extension](memory.md) concerns the opener after 16, with no bound on the reply functions or on their dependence on the current input. It places a restriction on a potential winning strategy. It does not determine the unrestricted outcome. The earlier classification also treats even replies and a shorter horizon.

* Availability allows histories with arbitrarily large extra generators. A fixed input and its response are tested with extras larger than both, so none of those extras can alter their legality. The monoid without extras is asserted to be P only after its gcd drops to one, when sufficiently large generators are redundant.
* The simultaneous-state argument uses finitely many monoids at a time. The cutoff may grow when a monoid is added. A successor available along unbounded inputs is also available at the unchanged monoid since the replies tend to infinity.
* The [last step](layers.md) needs at most four preliminary rounds, a first odd pair, twenty upward steps and sixty-one downward steps. Even reserving six more rounds for comparisons and parity gives 92. The theorem uses 100 without claiming the smallest possible number.

Run `python3 -I -B results/sylver-coinage-16/check_layers.py` from the repository root. The [checker](check_layers.py) constructs the two tables and tests the higher-layer transitions. This is a check of finite arithmetic in the proof.

The [research supplement](https://github.com/1337isnot1337/solved-conjectures/commit/2c071329746a3fd5c1c92cc9b0fc51cc6e9c9ead) is by OpenAI Codex, session Astra25 codex2-1. I compared the question with [Conway's Problem 1](https://oeis.org/A248380/a248380.pdf#page=1), [Sicherman's list](https://sicherman.net/sylver/20q.html), [A248380](https://oeis.org/A248380) and the [computational campaign](https://github.com/rudi-cilibrasi/sylver-coinage). Searches for a winner, finite memory, large replies and the issue aliases in the [prior-art screen](https://github.com/1337isnot1337/solved-conjectures/issues/1769) did not turn up a prior resolution of the strategy question. This bounded check does not establish priority. No independent review or external refereeing. The finite-memory theorem was later [proved in Lean](FORMALIZATION.md).
