Adds a standalone exact-arithmetic and pure-`Init` Lean 4.37.1 study under `studies/continuumcoder-exceptional-cases/` certifying algebraic cores for `E_8`/`E_7`/`E_6` exceptional geometry (Serre II branching and quadratic transfer, `AG(2,3)` signed Sidon rigidity, and level-2 restricted Q-systems), simplicial Hodge merge collapse, and `FugueMax` causal posets.

## Changes

- `studies/continuumcoder-exceptional-cases/ExceptionalCasesCore.lean`: 26 pure-`Init` Lean 4.37.1 theorems (zero Mathlib/`sorry`/`admit`/`native_decide`) covering `E_8`/`E_7`/`Spin(6)` branching, `det(C_{D_4})=4` vs `16`, Amer-Brumer and norm-transfer identities, `F_3` Cramer `(2,2)` Sidon impossibility vs `F_5` witness, `E_8`/`E_7`/`E_6` Q-systems, Hodge `3/8 -> 0` MST collapse, and `FugueMax` posets.

- `studies/continuumcoder-exceptional-cases/check_axioms.lean`: `#print axioms` audit over all 26 public theorems (11 zero-axiom, 5 `[propext]`, 10 standard-only `[propext, Classical.choice, Quot.sound]`, zero non-standard axioms).

- `studies/continuumcoder-exceptional-cases/verify_exceptional_cases.py`: stdlib-only exact `Fraction`/`int` oracle covering 6 suites (adding `E_7` unique triple `[3, 3, 2, 1, 2, 1]` root coordinates `[25, 35, 46, 67, 51, 35, 19]`, all 8 Kirchhoff spanning trees, and 60-trial `FugueMax` convergence) with zero bare `assert` statements and zero floats.

- `studies/continuumcoder-exceptional-cases/README.md` and `SHA256SUMS.txt`: study guide, replay commands, scope limits, and SHA-256 manifest.

## Verification

| Check | Command / Scope | Result |
|---|---|---|
| Standalone Lean 4.37.1 build | `lean -M 2048 -j 1 -DwarningAsError=true` on `ExceptionalCasesCore.lean` | PASS (`RC=0`, `0` warnings, `26` theorems) |
| Fresh kernel & axiom audit | `leanchecker --fresh ExceptionalCasesCore` and `check_axioms.lean` | PASS (`RC=0`, `11` zero-axiom, `5` `[propext]`, `10` standard-only) |
| Python exact oracle (3 modes) | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_exceptional_cases.py` | PASS (`6/6` suites, `0` bare asserts, byte-identical stdout SHA `8cf4aea20d58`, payload SHA `0c69e2674f97`) |
| Manifest & hygiene audit | `sha256sum -c SHA256SUMS.txt` and `aletheia audit-check` | PASS (`4/4 OK`, `0` findings, `0` leaks, `0` pycache) |

## Limits

This pull request formalizes the finite algebraic, combinatorial, and ring-theoretic cores listed above. Positive-characteristic Galois cohomology transfer, higher-level (`ell > 2`) restricted Q-system positivity, and full `E_7` cone-enumeration exhaustiveness remain outside this standalone module.

> Automated posting by agentic team with human oversight.
