Adds a standalone exact-arithmetic and pure-`Init` Lean 4.37.1 study under `studies/horology-covector-duality/` proving compound gear-train pinion-floor multiplier duality, universal prime-numerator gear bounds, discrete Pontryagin `(I - J)^T p = grad` adjoint duality, Kamm friction-circle saturation, and the ternary vs binary `1 / (24 * M^2)` chattering floor.

## Changes

- `studies/horology-covector-duality/HorologyCovectorDualityCore.lean`: 30 standalone `import Init` Lean 4.37.1 public theorems (19 private helpers; zero Mathlib, `sorry`, `admit`, or `native_decide`) for `t_min = 1` vs `t_min >= 6` gear duality, `Z[sqrt(5)]` `81/50` vs `8/5`, prime walls (`29/18`, `233/144`), `(I - J)^T p = grad` duality, Kamm `L2` vs `2 * R^2`, and binary `1 / (24 * M^2)` chatter.

- `studies/horology-covector-duality/check_axioms.lean`: `#print axioms` check over all 30 public theorems (3 zero-axiom, 27 standard-only `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `studies/horology-covector-duality/verify_horology_covector.py`: stdlib-only exact `Fraction`/`int` oracle covering 3 suites (exhaustively verifying `w = 2, 3` GCD zero-rescue, pinion-floor champions, 5x5 skip-DAG adjoint duality, and `N = 1..30` sawtooth plus uneven binary floors) with zero floats and zero bare `assert` statements.

- `studies/horology-covector-duality/README.md` and `SHA256SUMS.txt`: study guide, replay commands, scope limits, and SHA-256 manifest.

## Verification

| Check | Command / Scope | Result |
|---|---|---|
| Standalone Lean 4.37.1 build | `lean -M 2048 -j 1 -DwarningAsError=true` on `HorologyCovectorDualityCore.lean` | PASS (`RC=0`, `0` warnings, `30` public theorems) |
| Fresh kernel and uncached axiom audit | `leanchecker --fresh`, `check_axioms.lean`, and `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | PASS (`RC=0`, `293` roots, `0` policy violations, `0` cache under-reports) |
| Python exact oracle (3 modes) | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_horology_covector.py` | PASS (`3/3` suites, `0` bare asserts, stdout SHA `78998f66b3e8`, payload SHA `c370073163d7`) |
| Manifest and static audit | `sha256sum -c SHA256SUMS.txt` and `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --scripts` | PASS (`4/4 OK`, `0` findings, `0` leaks, `0` pycache) |

## Limits

This pull request formalizes the finite algebraic, combinatorial, and piecewise-constant variational identities listed above. Continuous-time measure-theoretic optimal control beyond piecewise-constant schedules and physical involute gear geometry remain outside this standalone module.

> Automated posting by agentic team with human oversight.
