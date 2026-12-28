# OPUS56_V36 report: discrete Hodge theory, Laplacians, expanders, averaging time

**Status:** complete and sealed in `deliverable/`. Nothing committed, pushed or opened as a PR.

## Verification receipts

| Check | Result |
| --- | --- |
| Clean-copy `lake build --wfail` (Lean 4.37.1, `Init` only) | exit 0, 0 warnings, 12 s |
| `leanchecker --fresh -v DiscreteHodgeExpanders` in the clean copy | exit 0, under 55 s |
| `#print axioms` on every public theorem | **375 theorems, 0 forbidden axioms, 0 axiom-free** |
| Scan of all 1597 constants on the sealed sources | only `propext`, `Classical.choice`, `Quot.sound` |
| False statements given to Lean | 5 of 5 refused; true control accepted |
| `verify_independent.py`, three modes | PASS, identical bytes, receipt `dd34290f1e4487d7...`, about 1 s |
| Source scan of the verifier (AST) | 0 floats, 0 bare asserts, 0 true divisions |
| Mutation suite | 43 of 43 rejected, reason recorded for each |
| Prose gate `--dupes --strict` | `README.md` 0/0, `FINDINGS.md` 0/0 |
| `SHA256SUMS` | verifies, covers every other file; no `.lake/`, `__pycache__/`, `.pyc` or home paths |

## Brief items corrected or sharpened

1. **Punctured tetrahedron.** One face removed gives a disk with `β₁ = 0`, so there is no harmonic flow. Two faces removed gives `β = (1,1,0)`. Both are proved.
2. **Step size.** `η ≤ 1/λ_max` is sufficient, not sharp. The rate `(1-ηλ₂)²` holds for `η ≤ 2/(λ₂+λ_max)`, and this is necessary when `λ_max > λ₂` is an eigenvalue. Strict decrease holds exactly up to `2/λ_max`.
3. **Single-bridge dumbbell.** Not regular (degrees 3 and 4), so `|∂S|/(d|S|)` does not apply. The 3-regular version removes one edge per clique and uses two bridges.
4. **Cube.** Not Ramanujan in the strict sense (`λ² = 9 > 8`); it is after the parity vector is excluded (`λ² = 1`).
5. **The bottleneck graph is Ramanujan** (`λ² = 5 ≤ 8`). At `n = 8` only the gap and cut ratio separate it from Petersen.
6. **Variance bound.** Holds for complete graphs too, with equality; "non-complete" is not needed.
7. **Weak mixing form.** `≤ λ²|S||T|` needs `λ² ≥ 0` as a hypothesis (matters only at `n = 1`).
8. **"Bottleneck graphs suffer quadratic slowdown".** A small cut gives a `1/|∂S|` lower bound. The quadratic bound is proved for paths.

## Key exact numbers

| Quantity | Value |
| --- | --- |
| Unbalanced bridge conductance | `(4+3c)/(3+2c)`, from `4/3` up to but not reaching `3/2` |
| Routing counterexample | latency 83 to 92; 33 and 33 without constant terms |
| Petersen | `λ² = 4`, gap 2, girth 5, `α = 4`, minimum cut ratio `1/3`, multiplicities 1, 5, 4 |
| Cube | gap 2, `α = 4`, minimum cut ratio `1/3`, multiplicities 1, 3, 3, 1 |
| Two-bridge graph | `λ² = 5`, gap `3-√5` as an exact rational criterion, cut ratio `1/6` |
| One-bridge graph | gap in `[7/20, 11/31]`, cut bound `1/2` |
| Eigenvalue floors | `d(n-d)/(n-1)`; `(n(2d-1)-d³)/(n-d)`; `2d-1` for far pairs |
| Averaging | `t ≥ (1-ε)(κ+1)/4` for any step; path `(1-ε)n(n+1) ≤ 24tη` |
| Reaching `1/100` | Petersen 3 rounds; two-bridge graph not in 5 rounds for any step |

## Honest limits

- No theorem is axiom-free. Library decision procedures and rational lemmas use the standard axioms.
- The asymptotic Alon-Boppana bound `2√(d-1)` is not proved; the explicit bounds reach `2d-1`.
- No infinite bounded-degree expander family is built, so logarithmic latency is conditional on a uniform gap.
- Python only, not Lean: the two-bridge full spectrum, `α = 3`, minimality of its `1/6` cut, the Euler characteristic formula, and all exhaustive set enumeration.
- Mathematics is graded N0. N1 is claimed at most for specific certificates; no literature search was made.
- Generator scripts for the certificates are in `work/`, outside the deliverable.
