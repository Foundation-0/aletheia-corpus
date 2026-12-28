# Combinatorial games: nimbers, Wythoff's game, dyadic numbers and infinitesimals

This package proves the basic theory of finite two-player games in Lean 4. It covers games where both players have the same moves, and games where they do not. It uses only the Lean core library, with no other packages.

A separate Python program recomputes small cases from the definitions. It uses integers and fractions only.

## What is proved

| Statement | Scope | Lean name |
|---|---|---|
| Every finite impartial game is worth exactly one Nim heap, and values add by XOR | all finite games | `sprague_grundy`, `grundy_add` |
| Many-heap Nim is lost exactly when the XOR is zero, with a computed winning move otherwise | all lists of heaps | `bouton`, `winningMove_spec` |
| Conway's product on the natural numbers obeys all field laws | all natural numbers | `nimMul_assoc`, `nimMul_xor`, `nimInv_exists_unique` |
| The square of `F = 2^(2^k)` is `F xor F/2` | every `k` | `fermat_nimMul_self` |
| The first `n` numbers form a field exactly when `n = 2^(2^k)` | every `n` | `isFieldBlock_iff` |
| The numbers below `2^m` are closed under the product exactly when `m` is `0` or a power of two | every `m` | `two_pow_block_closed_iff` |
| Removing 1 to `k` stones gives the value `n mod (k+1)` | every `k` and `n` | `subGrundy_upTo`, `exactPeriod_upTo` |
| The sets `{1,3,4}`, `{2,5}` and `{1,3,6}` have exact periods 7, 7 and 9 | every heap size | `exactPeriod_1_3_4`, `exactPeriod_2_5`, `exactPeriod_1_3_6` |
| The lost positions of Wythoff's game are the golden-ratio pairs | all positions | `wythoff_theorem`, `wythoff_golden` |
| The two golden-ratio sequences split the positive integers | every positive integer | `beatty_partition` |
| Order, sum, zero and inverse of games where the players have different moves | all finite games | `PGame.le_trans`, `PGame.add_neg` |
| Dyadic fractions embed with their order and their sum | all `k / 2^n` | `PGame.dyadic_le_iff`, `PGame.dyadic_add` |
| Every finite multiple of the game *up* is positive and below every `1 / 2^n` | all multiples, all `n` | `PGame.nsmul_up_pos`, `PGame.nsmul_up_lt_dyadic` |
| The switch `{x given -x}` is incomparable with `y` exactly for `-x ≤ y ≤ x` | dyadic `x > 0`, all dyadic `y` | `PGame.switch_fuzzy_iff` |

All names live in the namespace `CombinatorialGames`, and the first two rows in `CombinatorialGames.IGame`. `FINDINGS.md` has the exact statements, two tempting claims that turn out to be false, and the limits.

## Certificates

A certificate is a small list of integers that makes a claim about a game. There are eight kinds. The checker accepts a certificate or names one of 26 faults. The theorem `check_sound` turns every accepted certificate into a true statement about games.

The checker exists twice, in Lean and in Python. They were compared on 104 stored certificates and 720 random corruptions. Every verdict and every fault code agrees, and the Lean kernel checks this in the theorem `parity`.

## Reproduce

You need the Lean version named in `lean-toolchain` and Python 3.10 or later.

```sh
lake build --wfail
lake env leanchecker --fresh -v CombinatorialGames
lake env lean AxiomAudit.lean | diff - lean_axioms_receipt.txt
lake env lean PrintVerdicts.lean | diff - lean_verdicts.txt
python3 -I -B verify_independent.py | diff - verifier_receipt.txt
sha256sum -c SHA256SUMS
```

The build takes about 15 seconds on a desktop machine, `leanchecker` about a minute, and the Python program about one second.

## Files

| Path | Content |
|---|---|
| `CombinatorialGames/Impartial.lean` | impartial games, Grundy values, Nim |
| `CombinatorialGames/NimberField.lean` | Conway's product, finite fields, closed blocks |
| `CombinatorialGames/WythoffBeatty.lean` | subtraction games, Wythoff's game, golden-ratio sequences |
| `CombinatorialGames/PartizanConway.lean` | order and sum, dyadics, star, up, switches |
| `CombinatorialGames/Checker.lean`, `Certificates.lean` | the checker, and the proof that it is sound |
| `CombinatorialGames/ParityData.lean` | the 824 compared rows |
| `AxiomAudit.lean`, `lean_axioms_receipt.txt` | axioms used by each of the 422 public theorems |
| `verify_independent.py`, `verifier_receipt.txt` | the Python verifier and its output |
| `certificates.json`, `mutation_parity.json`, `lean_verdicts.txt` | certificates, corruptions, verdicts printed by Lean |
