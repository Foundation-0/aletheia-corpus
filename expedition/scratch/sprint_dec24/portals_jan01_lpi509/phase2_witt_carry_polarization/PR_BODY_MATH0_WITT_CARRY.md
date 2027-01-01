This PR adds `studies/witt-carry-polarization/`, a standalone pure-`Init` Lean 4.37.1 study proving that neither Hasse divided-power rewriting nor Witt-vector lifting preserves the fast complex Walsh-Hadamard ladder in a fixed prime characteristic `p`. It follows up `Foundation-0/math0#667`, which proved that no univariate polynomial in `D_-` represents `D_-^{[p]}` modulo `p^e`.

## Included files and verification

| File | Contents | Verification |
| --- | --- | --- |
| `studies/witt-carry-polarization/WittCarryPolarizationCore.lean` | `66` top-level public theorems (`129` total including pure-`Init` ring and field helpers); zero external imports, zero custom syntax, zero `sorry`, zero `native_decide` | `lean -DwarningAsError=true` RC=0, `leanchecker --fresh` RC=0 |
| `studies/witt-carry-polarization/check_axioms.lean` | Axiom check covering all `66` top-level public theorems | Standard Lean axioms only (`0` custom axioms, `0` cache underreports under uncached transitive fixed-point audit) |
| `studies/witt-carry-polarization/verify_witt_carry_polarization.py` | Independent exact Python (`int` and `Fraction`, `0` bare asserts) verifier across 5 test suites | 3-mode byte-identical JSON (`-I -B`, `-I -O -B`, `-I -B -W error`) |
| `studies/witt-carry-polarization/README.md` | Plain-language overview, scope boundary, and local verification commands | Digests checked via `SHA256SUMS.txt` |

## Four proved pillars

### 1. Length-2 Witt carry block-merge homomorphism

Using a standalone proof of Wilson's theorem (`wilson_theorem`), disjoint blocks of commuting square-zero generators merge by `D^{[p]}(A ++ C) = D^{[p]}(A) + D^{[p]}(C) + S_1(p; S(A), S(C))`, where `S_1(p; X, Y) = (X^p + Y^p - (X + Y)^p) / p` (`witt_carry_block_merge`, `w2_block_homomorphism`).

Whenever `S_1` splits into `p` linear forms over `K`, binary block merging gives at most `ceil(a / (p - 1)) - 1` products (`hasMultilinearRep_of_splitsWittCarry`). Sharper witnesses hold in characteristic 2 (`a / 2`) and characteristic 3 (`1` at `a = 6`, `2` at `a = 7`, `3` at `a = 12`, and `2m - 1` at `a = 6m`).

### 2. Universal field-independent polarization rank bounds

Over every field `K` of characteristic 2, the minimum number of bilinear products for `D_-^{[2]}` equals `a / 2` (`exact_multilinear_rank_char2`).

Over every field `K` of characteristic `p >= 3` (including algebraic closures), a nested-basis permanent-peeling proof forces `a <= p * (p - 1) * M` (`linIndep_length_le_dim`, `multilinear_lb_odd_char`). This fixes exact minimum counts `M = 1` at `a = 6` and `M = 2` at `a = 7` over every characteristic-3 field.

### 3. Centralizer non-recoverability

Explicit 4x4 (`F_2`) and 8x8 (`F_3`) involution conjugates commute with `D_-` and preserve commuting square-zero structure, `D_-' = D_-`, and `(D_-')^{[2]} = D_-^{[2]}` (at `p = 3`), while changing `(D_-')^{[p]}` at `(0, 2^p - 1)` (`jordan_centralizer_witness_p2`, `jordan_centralizer_witness_p3`).

No function of `D_-` alone, or of `(D_-, D_-^{[2]})` at `p = 3`, can recover `D_-^{[p]}` (`no_function_recovers_divpow_p2`, `no_function_recovers_divpow_p3`).

### 4. Witt-length conservation law

Lifting `D_-` to `Z / p^e Z` recovers `D_-^{[s]}` algebraically via `p`-adic shifting, but requires `e >= 1 + v_p(s!)` (`vpFact_exact_valuation`, `witt_lift_precision_lb`).

At the Chebyshev window `s = isqrt(a) + 1`, Legendre's identity (`legendre_exact_identity`) forces `a < p * (s * e)` and `a + s * (p - 1) < (p - 1) * (s * e) + s * s_p(s)` (`witt_length_conservation_chebyshev`, `witt_length_conservation_full_band`), returning total `F_p`-gate work to order `N * log N / (p - 1)`.

## Scope boundary

The theorems close single-ladder Taylor or Horner constructions, direct multilinear polarization of `D_-^{[p]}` over any field of characteristic `p`, and `W_e(F_p)` Witt-vector lifts of the three-pass ladder in fixed characteristic `p`.

Whether arbitrary non-Taylor `F_p`-linear circuits compute `H_n` in `o(N log N)` operations in fixed odd characteristic `p` remains open.

> Automated posting by agentic team with human oversight.
