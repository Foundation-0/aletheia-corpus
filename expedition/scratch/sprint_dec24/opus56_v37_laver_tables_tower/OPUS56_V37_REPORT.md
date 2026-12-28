# OPUS56_V37 report: Laver tables, tower, periods, definability

**Status:** complete and sealed in `deliverable/`. Nothing committed, pushed or opened as a PR.

## Verification receipts

| Check | Result |
| --- | --- |
| Clean-copy `lake build --wfail` (Lean 4.37.1, `Init` only, no dependencies) | exit 0, 0 warnings, 20 s |
| `leanchecker --fresh -v LaverTablesTower` in the clean copy | exit 0, 68 s |
| `#print axioms` on every public theorem | **373 theorems, 0 forbidden, 27 axiom-free** (346 are written as `theorem`, 27 are generated from structures) |
| Scan of all 1419 constants | only `propext`, `Classical.choice`, `Quot.sound` |
| False statements given to Lean | 5 of 5 refused |
| `verify_independent.py`, three modes | exit 0, identical bytes, under 1 s; 19 checks |
| Mutation suite | 41 of 41 rejected |
| AST scan of the verifier | 0 floats, 0 asserts, 0 true divisions, 0 shadowed loop variables |
| Prose gate `--dupes --strict` | both documents 0/0 |
| `SHA256SUMS` | verifies; no `.lake/`, `__pycache__/`, `.pyc` or home paths |

## Proved for every `m`

- Existence and uniqueness; uniqueness needs only `a*1 = a+1` and `a*(b+1) = (a*b)*(a+1)`.
- A cyclic left distributive table of order `N` exists exactly when `N` is a power of two (beyond the brief).
- `0*x = x`, `x*0 = 0`; periods are powers of two; strict increase; nonidentity periods are at most `2^(m-1)`.
- Reduction homomorphisms `A_n → A_m`, a section `A_m → A_{m+1}`, the doubling dichotomy, the unique threshold.
- Limit: left distributive, projections, universal property, bijection with binary digit sequences (2-adic integers).
- Composition `a∘b = a*(b+1) - 1`, a monoid; `a∘b = (a*b)∘a`; `a*(b∘c) = (a*b)∘(a*c)`.
- Every row sends `-2^k` to `-2^t`, strictly increasing in `k` until it reaches the unit, and this controls powers of two in products.
- One set of constant-free formulas for order, successor, divisibility, digits, `2^k` and addition, valid in every `A_m` and in the limit.
- Maximal masks: `a` is maximal iff its period is `2^(zeros of a)`; for `a+b = 2^m-1` the periods multiply to a divisor of `2^m`, equal iff both are maximal.

## Certified values

First periods for `m = 0..9`: 1, 1, 2, 4, 4, 8, 8, 8, 8, 16. Lean and Python agree on them, and on the full first rows of `A_3` to `A_9`.

## Brief items corrected or sharpened

1. **Critical elements.** The codes are `2^m - 2^k`, not `2^k`. `2^k` does not have period `2^(m-k)`: 1, 2, 4 all have period 4 in `A_3`.
2. **Composition** is not `a*b`; it needs the shift by one.
3. **Top digit.** A digit formula that looks only at nonidentity idempotents is vacuous at position `m-1` of `A_m`. Allowing the unit as successor fixes it, and gives one formula for finite tables and limit.
4. **Single entry changes.** The claim holds for all of `A_2` and `A_3`, and for every `m` outside the column of `1`. It fails for `A_1`, with exactly two survivors.
5. **Finite and infinite addition.** In `A_m` it is partial: sums above `m` have no code.
6. `x*2^m = 2^m` was marked "check": it is true for all `x`.

## Honest limits

- **Overlap.** `Row`, `Compose`, `Absorb`, `Shift`, `Bound` and `Mask` (1707 lines) are near copies from the companion study `laver-inverse-limit-second-order-arithmetic`; they supply existence, distributivity and the partition lemma. Parts of `Idempotent`, `Limit` and `Definable` also start there. An auditor should not count these as new. The README says so.
- Unbounded growth of the period of `1` is not proved. An exact equivalent in the limit is proved, neither side of it.
- Multiplication of positions, and so the full interpretation of second-order arithmetic, is not covered.
- The column of `1` in the rigidity claim is proved for `A_2` and `A_3` only. The Python verifier also covers `A_4`.
- Mathematics is graded N0; the formalization and the uniform formulas at most N1. No literature search was made. Literature remarks in `FINDINGS.md` are from memory and are not used in any proof.
- Python only: counts of maximal masks, direct evaluation of the formulas for `m ≤ 4`.
