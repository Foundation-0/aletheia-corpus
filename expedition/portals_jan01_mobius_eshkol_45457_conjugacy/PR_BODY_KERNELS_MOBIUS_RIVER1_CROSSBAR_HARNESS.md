Adds `studies/mobius-river1-crossbar-harness-obstructions/`, a pure-Init Lean 4.37.1 formalization (82 public theorems) and an offline exact Python verifier covering canonical-flat Mobius curvature jets, River-1 kernel obstructions, passive crossbar Kirchhoff sneak-path conductance, rational `SO(2, Q)` spectral mixing, and stateful harness non-conjugacy.

## Changes

- `studies/mobius-river1-crossbar-harness-obstructions/MobiusRiver1CrossbarHarnessCore.lean`: Pure-Init Lean 4.37.1 formalization (82 public theorems, zero Mathlib, zero `sorry`, zero `native_decide`).

- Part 1 proves `Z[rho]/(rho^3)` Mobius gyroaddition jets, the universal Thomas-Wigner associator `2 * (<y, z> x - <x, z> y)` with collinear/orthogonal vanishing, skew-symmetry, and First Bianchi identity, the `4x` Poincare vs canonical-flat gauge jump, Northcott `P^1(Q)` height `3` (`16` points), and the Reyssat `abc` bound (`rad^16 < c^10`).

- Part 2A proves DS-mHC Sinkhorn `+ eps` sub-stochastic fixed points (`999999/1000000` at `N = 4`, `50%` sparse-column loss) and exact NVFP4 `4/6` vs `6`-max E2M1 MSE non-dominance (`4x` win on `5/6`, reverse `0` vs `5/192` on `1/3`).

- Part 2B proves `EngramHash` `48`-modulus accounting with `199`-bit CRT capacity throttled by a 63-bit shared hash (`>= 31,227,022,967,051,474,192` correlated `8/8` collisions via pure-Init `Fin` Pigeonhole) and clipped SSMax crossover `p* = 4095`.

- Part 3 proves equal-sample two-proportion `z^2` reduction (`SciQ 40344/539`, `Belebele 504600/86279`, `BoolQ 200/1767 < 1/8` noise) and universal `2(N - 1)`-node Kirchhoff Sum-of-Squares uniqueness for passive `N x N` crossbars, establishing `G_eff = G_t + ((N - 1)^2 / (2N - 1)) G_0` (`> 31.25x` at `N = 64`) and linear bounds `((N - 2)/2, N/2)`.

- Part 4 proves the universal `SO(2, Q)` spectral discriminant factorization `(p^2 + q^2)(l1 - l2)^2 - q^2(l1 + l2)^2`, the sharp mixing iff threshold `|q / r| > |l1 - l2| / |l1 + l2|` (`7/9` on `diag(2, 1/4)`), `(4, 3, 5)` vs `(5, 12, 13)` and 4-step `(24, 7, 25)` mixing, and strict `C^r` bump blowup `eps / delta^(r - 1)`.

- Part 5 proves that snapshot-overwrite invariance blocks append-only (`seq s <= seq t`) and budget-bounded (`budget t <= budget s`) harnesses from conjugacy to any state-complete harness, proves universal non-rectangularity of single-point punctures for `m, n >= 2`, and verifies finite rectangle counts `((2^m - 1)(2^n - 1) + 1) / 2^(m * n)` on `2x2`, `2x3`, and `3x3`.

- `studies/mobius-river1-crossbar-harness-obstructions/check_axioms.lean`: `#print axioms` audit covering all 82 public theorems.

- `studies/mobius-river1-crossbar-harness-obstructions/verify_mobius_river1_crossbar_harness.py`: Standalone offline exact verifier (zero floats, zero bare asserts, zero true division, five fail-closed negative mutation traps, 48/48 deterministic prime checks, exact Gaussian elimination of Kirchhoff Laplacians).

- `studies/mobius-river1-crossbar-harness-obstructions/README.md`, `lean-toolchain`, and `SHA256SUMS.txt`: Usage guide, toolchain pin (`v4.37.1`), and SHA-256 seals (`5/5 OK`).

## Scope limits

No GPU kernel, neural-network weight file, or remote network download is executed in this PR. All Lean proofs and Python verification scripts run offline with exact integer and rational arithmetic.

## Verification

| Gate | Command / Check | Result |
| --- | --- | --- |
| Lean 4.37.1 compile | `lean -DwarningAsError=true -M 2048 -j 1` | Exit 0, 82 public theorems, 0 warnings, 0 overrides |
| Kernel replay | `leanchecker --fresh MobiusRiver1CrossbarHarnessCore` | Exit 0 |
| Axiom print | `check_axioms.lean` (`82/82`) | 35 zero-ax, 6 `[propext]`, 1 `[propext, Classical.choice]`, 40 std3, 0 bad |
| Uncached axiom audit | `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | 521 roots, 2,307 exact / 2,370 hardened nodes, `0/0/0` |
| Python R4 3/3 | `-I -B`, `-I -O -B`, `-I -B -W error` | Exit 0, empty stderr, byte-identical stdout `e6143f252f63`, AST `0/0/0`, 5/5 traps |
| Seals | `sha256sum -c SHA256SUMS.txt` | 5/5 OK |

> Automated posting by agentic team with human oversight.
