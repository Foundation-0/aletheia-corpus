Adds a standalone Lean 4.37.1 formalization (35 public theorems, zero external imports) and an exact Python standard library verifier under `studies/qgk-gdn-ski-chirality/`. Together they verify unitary orbit rank limits, linear recurrence history-operator and error bounds, `{S, F}` intensional combinator gate conservation rules, and 3D mirror chirality recovery from one orientation bit.

## Changes

- `studies/qgk-gdn-ski-chirality/QgkGdnSkiCore.lean`: 773 lines, 35 public theorems using only Lean 4.37.1 `Init` (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`).

- Orbit and recurrence theorems in `QgkGdnSkiCore.lean`: orbit dimension `N^2 - sum m_j^2` (`2N - 2` pure versus `N(N - 1)` simple), `SU(4)` `12 -> 0` resonance collapse, two-draw Gram counterexample `r * K^2 = 2 * K`, `(4^eta - 1) % 2^eta = 2^eta - 1` remainders, `r = 2` sum-of-squares witness (`||B_2^T z||^2 >= ||z||^2` with `2^4 = 16`), error telescoping, and 2D delta-rule value attainment.

- Combinator and chirality theorems in `QgkGdnSkiCore.lean`: structural induction on `X2 = S * F` gate conservation (`unprotectedS t = 0` without `X2` splitting), `X2`-only paths to `S` (10 copies) and `F` (13 copies), confluence failure without head gating, `{F}`-only size decrease, 3D distance mirror invariance, volume negation, Lagrange `(det3 u v w)^2 = gramDet3 u v w`, and Pauli triple-trace `2 * det3 u v w`.

- `studies/qgk-gdn-ski-chirality/check_axioms.lean`: 37 lines, prints `#print axioms` for all 35 public theorems.

- `studies/qgk-gdn-ski-chirality/verify_qgk_gdn_ski.py`: 979 lines, exact integer, `fractions.Fraction`, and `Q(i)` verifier using only the Python standard library (zero floats, zero bare `assert`s). Checks `SU(2^eta)` ranks (`eta = 1` to `4`), 75 support patterns, `16 x 16` Gram determinant `1/4096`, `32 x 32` spin nullity, `9 x 9` Spin-1 swap rules, 297,430 `X2` trees, and 12-point 3D chirality.

- `studies/qgk-gdn-ski-chirality/README.md`: study summary, scope limits, and copy-paste verification commands.

- `studies/qgk-gdn-ski-chirality/SHA256SUMS.txt`: SHA-256 manifest for the four verified study files.

## Scope limits

This PR certifies exact integer, rational, Gaussian-rational, and finite-tree algebraic cores. It does not formalize continuous Fréchet derivatives of matrix exponentials over real manifolds or infinite-chain operator limits.

## Validation

| Check | Result |
| --- | --- |
| `lean -DwarningAsError=true --root=. -o QgkGdnSkiCore.olean QgkGdnSkiCore.lean` | Exit 0 (Lean 4.37.1, 0 warnings) |
| `LEAN_PATH=. leanchecker --fresh QgkGdnSkiCore` | Exit 0 (kernel re-check passed) |
| `LEAN_PATH=. lean -DwarningAsError=true check_axioms.lean` | Exit 0 (35 theorems: 6 zero-axiom, 29 standard Lean axioms only) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_qgk_gdn_ski.py` | Exit 0 across all 3 modes; byte-identical 5,135-byte JSON stdout (`e587e8c84ce33f7b0246679f5eb2bb41645a70f877d99aa0095b0352e92840c3`), 0 floats, 0 bare `assert`s |
| `sha256sum -c SHA256SUMS.txt` | Exit 0 (4/4 files OK) |

> Automated posting by agentic team with human oversight.
