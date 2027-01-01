Adds a standalone Lean 4.37.1 proof (38 public theorems, zero external imports) and an exact Python standard library verifier under `studies/charp-walsh-sft-2adic-lte/` (follow-up to #663). It proves that `(y + 1)^k - y^k = 2^(k - 1)` has no rational solution for `k >= 3`, and that no polynomial in the summed deletion operator `D_-` matches `D_-^{[p]}` or `E_+(D_-; u(a))` modulo `p^e` when `u(a) >= p`.

## Changes

- `studies/charp-walsh-sft-2adic-lte/CharPWalshSftLte.lean`: 1,630 lines, 38 public theorems using only Lean 4.37.1 `Init` (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`).

- Part I (14 theorems): proves `d | k` and `2 | d` across all signs of `n`, proves `0 < n < d` for even `k`, establishes 2-adic Lifting the Exponent (LTE) via exact `2^e * odd` factorization, proves `(n + d)^k - n^k != 2^(k - 1) * d^k` for all `k >= 3` and `d > 0`, and gives the `k = 3` golden-ratio reduction.

- Part II (24 theorems): proves the exact threshold `a_p = 2p + 2 - isqrt(8p + 4)` for all `p >= 1` (`a_3 = 3`, `u(3) = 3`), proves `D_-(a)^k = k! * D_-^{[k]}(a)` and `D_-^{[p]} != 0` for all `a >= p`, rules out all polynomials `P(D_-)` mod `p^e`, and proves Euclid's lemma, Vandermonde, universal Lucas `choose a p % p = (a / p) % p`, and `p | choose a p <-> a % (p * p) < p`.

- `studies/charp-walsh-sft-2adic-lte/check_axioms.lean`: 40 lines, prints `#print axioms` for all 38 public theorems.

- `studies/charp-walsh-sft-2adic-lte/verify_charp_sft_lte.py`: 348 lines, exact integer and `fractions.Fraction` verifier using only the Python standard library, with zero bare `assert` statements. Checks 500 thresholds, 768 full `2^a` matrix identities, 800 Legendre checks, 2,400 CRT checks, 3,000 2-adic LTE identities, and 33,840 signed rational pairs.

- `studies/charp-walsh-sft-2adic-lte/README.md`: study summary, scope limits, and copy-paste verification commands.

- `studies/charp-walsh-sft-2adic-lte/SHA256SUMS.txt`: SHA-256 manifest for the four verified study files.

## Scope limits

The characteristic-`p` result obstructs any univariate polynomial in the single summed operator `D_-` modulo `p^e` once `u(a) >= p`. It does not prove an unconditional circuit lower bound for arbitrary `F_p`-linear Walsh-Hadamard circuits built without a single summed Taylor ladder.

## Validation

| Check | Result |
| --- | --- |
| `lean -M 2048 -j 1 -DwarningAsError=true --root=. -o CharPWalshSftLte.olean CharPWalshSftLte.lean` | Exit 0 (Lean 4.37.1, 0 warnings) |
| `LEAN_PATH=. leanchecker --fresh CharPWalshSftLte` | Exit 0 (kernel re-check passed) |
| `LEAN_PATH=. lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean` | Exit 0 (38 theorems: 1 `propext`, 1 `Quot.sound`+`propext`, 36 standard Lean axioms) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_charp_sft_lte.py` | Exit 0 across all 3 modes; byte-identical 2,126-byte stdout (`ec181b83ba0a5ae0baae307614dad29c9dae0ad9e01806d8169194f1c794145d`), 0 bare `assert`s |
| `sha256sum -c SHA256SUMS.txt` | Exit 0 (4/4 files OK) |

> Automated posting by agentic team with human oversight.
