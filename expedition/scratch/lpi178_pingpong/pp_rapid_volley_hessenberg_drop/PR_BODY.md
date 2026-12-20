## Summary

Adds the study `studies/hessenberg-exponent-split-and-torus-drop/` with a pure-`Init`
Lean 4.36.0 formalization and an independent exact-arithmetic verification of the
lower-Hessenberg tilted lattice family, its cyclic quotient and exponent split, the
post-tiling torus drop, and the radical-free rational Sturm stability rule for
cubic 3-lens cells.

For `R >= 1`, `m >= 2`, let `d = R + 1`, `q = m^R`, `n = m^(R+1) + 1`, `N = n^R`,
and let `M_m^(R)` be the `d x d` lower-Hessenberg Toeplitz matrix with entries
`1` on the superdiagonal, `(-1)^(i-j) m^(R-(i-j))` on and below the diagonal, and
`0` above the superdiagonal.

## Results

- **Tilted lattice (`latticeGoals`):** `det M_m^(R) = n^R`, every leading minor is
  `m^(d-k) n^(k-1)`, `lambda_1^(infinity) = q`, the quotient is cyclic
  `Z^d / Lambda ~= C_N` via `adj(M)[0][R] = (-1)^R`, axis periods are `N` and
  `n^(R+1-j)`, and the cyclic peak family satisfies
  `D_{m^R}(C_{(m^(R+1)+1)^R}) = R + 2`. The exponent separates `R = 1`
  (`n M^{-1}` integral) from `R >= 2` (`(n M^{-1})[0][R] = (-1)^R / n^(R-1)`).
- **Torus drop (`torusGoals`):** `mu(m^(R+1)+1, R, R+1) < m^R` for all `R >= 2`,
  `m >= 2`; unconditional pigeonhole proof for `m = 2` and all `R >= 2`, universal
  canonical-generator witness with norm `m^R - m + 1`, even-`R` divisor ceiling
  `n / 3`, and exact search values `mu(9,2,3) = 3`, `mu(28,2,3) = 8`,
  `mu(17,3,4) = 7`.
- **Rational Sturm stability:** the stable cubic `T(s) = 1 - 5s + 6s^2 - 2s^3` on
  `[0, 2]` has Bernstein coefficients `(1, -7/3, 7/3, -1)`, so the cubic Bernstein
  box test fails, while exact `Fraction` Sturm root counting on `2 - T` and `2 + T`
  certifies `|T| <= 1`. Two unstable cubic witnesses are rejected.

## What is proved in Lean

47 kernel-checked theorems over `Init` only:

- `lean/HessenbergBasic.lean` (12): entry formulas, below-diagonal cancellation,
  the key entry identity `M(i-1,j) + m M(i,j)`, and the target propositions.
- `lean/HessenbergDet.lean` (14): determinant locality, cut invariance, column
  entries, and row-0 behavior.
- `lean/WindowBounds.lean` (21): counting, window, overlap, and mass lemmas.

All audited theorems depend only on `[propext, Classical.choice, Quot.sound]`.
No `sorry`, custom `axiom`, `native_decide`, `partial`, or `unsafe`.

## Verification

```
lake build                              # 13 jobs, OK
leanchecker -v HessenbergBasic HessenbergDet WindowBounds          # all OK
leanchecker -v --fresh HessenbergBasic HessenbergDet WindowBounds  # all OK
cd scripts && bash audit_r4.sh
```

The independent verifier contains 11,371 exact integer/`Fraction` checks
(0 floats, 0 bare asserts), with byte-identical stdout across `-I -B`,
`-I -O -B`, and `-I -B -W error`:

```
a11974cc62f6547345bb72fb6644c35c642c833189a8397d548a7c482a2e73b8
```

## Scope

The Lean files define `latticeGoals` and `torusGoals` and prove the component
lemmas listed above. The full conjunction proofs, the general rational Sturm rule,
and the all-parameter torus drop are established in the study memo and checked
computationally; they are not yet mechanized end-to-end in Lean.

## Files

```
studies/hessenberg-exponent-split-and-torus-drop/
  README.md
  VERIFICATION_RECEIPT.md
  lean-toolchain
  lakefile.toml
  lake-manifest.json
  lean/{HessenbergBasic,HessenbergDet,WindowBounds,CheckAxioms}.lean
  scripts/{verify_independent.py,audit_r4.sh}
  logs/{lean_build,leanchecker,axioms,verify_r4}.log
```
