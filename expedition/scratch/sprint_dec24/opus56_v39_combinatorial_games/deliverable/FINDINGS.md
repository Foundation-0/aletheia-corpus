# Findings

## Impartial games

A game is the finite list of positions a player can move to. `PPos` means that the player to move loses. The Grundy value is the least number missing among the values of the options.

- `pPos_iff_grundy`: the player to move loses exactly when the value is `0`.

- `grundy_nim`: a heap of `n` stones has value `n`.

- `grundy_add`: the value of a sum is the XOR of the values, for all finite games.

- `sprague_grundy_unique`: a game is equivalent to exactly one heap.

- `equiv_iff_same_outcome`: two games are equivalent exactly when they have the same winner inside every sum.

- `winningMove_spec`: when the XOR of the heaps is not zero, a computed move is legal and reaches XOR zero.

## Conway's product

The product `a ⊗ b` is defined by the recursion on least missing values, for all natural numbers. No table or algorithm enters the definition.

- Commutativity, associativity, distributivity over XOR, identity, absence of zero divisors, and unique inverses hold on all natural numbers.

- `fermat_nimMul_self`: with `F = 2^(2^k)`, the square is `F xor F/2`. So `2 ⊗ 2 = 3`, `4 ⊗ 4 = 6` and `16 ⊗ 16 = 24`.

- `nimMul_fermat`: for `x < F` the product of `x` and `F` is the ordinary one.

- `artinSchreier_solvable_iff`: inside the block below `F`, the equation `x ⊗ x xor x = t` has a solution exactly when `t < F/2`. This fact carries the induction from one block to the next.

- `mulF_eq` and `invF_spec`: a fast product and an explicit inverse agree with the definition in every block.

- `invTable_spec`: one table of 256 entries lists the inverses in the fields with 2, 4, 16 and 256 elements.

### Which blocks are closed

If `2^k < m < 2^(k+1)`, then `2^(m - 2^k)` and `2^(2^k)` both lie below `2^m`, and their product is exactly `2^m`. This is `block_not_closed`. It gives `2 ⊗ 4 = 8` for `m = 3`, `2 ⊗ 16 = 32` for `m = 5`, `4 ⊗ 16 = 64` for `m = 6` and `8 ⊗ 16 = 128` for `m = 7`.

So the closed blocks are known exactly: `m = 0` and the powers of two. `isFieldBlock_iff` extends this to blocks of any size `n`.

## Subtraction games

`subGrundy_of_window` reduces a claim about all heap sizes to a finite check. If a periodic table satisfies the recursion on the first `pre + max S + p` sizes, it is right everywhere.

| Amounts | Values | Exact period |
|---|---|---|
| `1` to `k` | `n mod (k+1)` | `k + 1` |
| `1, 3, 4` | `0 1 0 1 2 3 2` | 7 |
| `2, 5` | `0 0 1 1 0 2 1` | 7 |
| `1, 3, 6` | `0 1 0 1 0 1 2 3 2` | 9 |
| `2, 4, 7` | `0 0 1 1 2 2 0 3`, then `1 0 2` | 3, from size 8 on |

Each row holds for every heap size, and each period is proved to be the least one. For `2, 4, 7` the start at size 8 is also least. The names are `exactPeriod_upTo`, `exactPeriod_1_3_4`, `exactPeriod_2_5`, `exactPeriod_1_3_6` and `exactPeriod_2_4_7`.

## Wythoff's game and the golden ratio

`goldenForm x n` is the integer `x^2 - x n - n^2`. The number `beattyPhi n` is the only natural number `a` with `goldenForm a n ≤ 0 < goldenForm (a+1) n`. This is the integer part of `n` times the golden ratio, stated without real numbers.

- `beatty_partition`: every positive integer is `beattyPhi i` or `beattyPhi j + j`, never both, and for one index only.

- `beattyPhi_hit_of_jump` and `beattyPhi_hit_of_single`: the step from `m` to `m + 1` decides which sequence contains `m`, and gives the index. The step is always 1 or 2.

- `wythoffA_eq_beattyPhi`: the greedy sequence of Wythoff equals `beattyPhi` for every `n`.

- `wythoff_theorem`: the lost positions are exactly the pairs `(a_n, b_n)` and `(b_n, a_n)`.

- `wythoffReply_spec`: an explicit winning move from every other position.

## Games with different moves for the two players

Associativity, the zero law and double negation hold as identities of games. Commutativity and `G + (-G) = 0` hold for values, which is the most one can ask, since the option lists differ.

- `dyadic_le_iff`: `k1 / 2^n1 ≤ k2 / 2^n2` holds for the games exactly when it holds for the fractions.

- `dyadic_add`: the sum of two dyadic games has the value of the sum of the fractions.

- `simplicity`: if a dyadic number fits between the options of a game, and none of its own options does, the game equals that number.

- `number_avoidance`: if a game is not a dyadic number and Left wins its sum with a dyadic number by moving first, Left has a winning move in the game itself.

- `ofIGame_equiv_iff`: the two notions of equality agree on impartial games.

### Infinitesimals

Call a game all-small when, in every position, both players can move or neither can. `allSmall_lt_dyadic` proves that every all-small game is below every `1 / 2^n`. The claims about *star* and *up* follow from it.

- *Star*, `{0 | 0}`, is incomparable with `0`, is its own negative, and equals no dyadic number.

- *Up*, `{0 | star}`, is strictly positive. So is each of its multiples, they increase strictly, and none reaches any `1 / 2^n`.

- *Up* is incomparable with *star*, while *up* plus *up* is above *star*.

## Two corrections

**A switch is not strictly between its endpoints.** It is tempting to write `-x < {x | -x} < x`. Both inequalities are false. In `{x | -x} - x` the player who moves first wins, so the switch is incomparable with `x` and with `-x`.

The exact rule for dyadic `x > 0` is `switch_fuzzy_iff`: the switch is incomparable with `y` for `-x ≤ y ≤ x`, endpoints included. It is below `y` exactly when `x < y`. The refutation is `switch_not_strictly_between`.

**The strict inequality fails at zero.** The integer part of `n` times the golden ratio can be described by `a^2 - a n - n^2 < 0` and the reverse inequality at `a + 1`. For `n = 0` no natural number `a` satisfies the first one, as `no_strict_phi_floor_zero` shows. The definition here uses `≤`. `beattyPhi_strict` recovers the strict form for `n > 0`.

## Certificates and parity

The eight kinds cover Nim positions, nimber operations, blocks that are not closed, subtraction periods, Wythoff positions, dyadic order and sums, multiples of *up*, and switches.

- 104 stored certificates: 63 accepted, 28 altered to be false, 13 malformed.

- 720 random corruptions from a fixed seed: 657 refused, 63 still true and accepted.

- All 26 fault codes occur, and Lean and Python return the same code on all 824 rows.

The Python program does not copy the Lean method where another one was at hand. It multiplies nimbers through powers of two, finds golden-ratio terms with an integer square root, compares periods with a direct table, and uses fractions for dyadics.

## Limits

- All games are finite. Nimbers beyond the natural numbers and surreal numbers with infinitely many options are not covered.

- `check_sound` says that accepted certificates are true. There is no theorem that every true claim in range is accepted.

- `number_avoidance` is stated for Left. The version for Right follows by negation and is not written out.

- Switches are treated for dyadic `x` only.

- The parity result covers the 824 listed rows, and not all inputs.

- The mathematics is classical and due to Bouton, Sprague, Grundy, Wythoff, Beatty and Conway. These attributions are from memory, and no literature search was made. No new theorem is claimed.

## Trust

The proofs use at most the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. Finite checks run in the Lean kernel by `decide +kernel`, and no compiled code is trusted. The kernel replay with `leanchecker --fresh` also passes.
