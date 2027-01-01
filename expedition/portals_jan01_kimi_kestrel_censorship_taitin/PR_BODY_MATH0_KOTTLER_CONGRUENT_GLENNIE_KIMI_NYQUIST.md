## Summary

Adds a standalone pure-`Init` Lean 4.37.1 study and exact Python verifier at `studies/kottler-congruent-glennie-kimi-nyquist/`.

The study proves four groups of algebraic results: Eulerian-Schwarzschild Kottler horizon factorization and congruent-number square progressions, Cayley-Dickson octonions with a `16x16` Clifford embedding for the `4/27` Glennie bound, token-weighted RL advantage bias and budget-gate freezing, and graviton cutoffs plus Nyquist quadrature zero-aliasing and Lipschitz upper-sum repair.

## Contents

- `studies/kottler-congruent-glennie-kimi-nyquist/KottlerCongruentGlennieKimiNyquistCore.lean`: 159 public pure-`Init` Lean 4.37.1 theorems (3,101 lines; 21 base, 21 Pillar 1, 84 Pillar 2, 17 Pillar 3, 16 Pillar 4; zero Mathlib, `Std`, `sorry`, `admit`, `native_decide`, `ofReduceBool`, or overrides).

- `studies/kottler-congruent-glennie-kimi-nyquist/check_axioms.lean`: `#print axioms` audit across all 159 public theorems (10 zero-axiom, 29 `[propext]`, 120 standard `[propext, Classical.choice, Quot.sound]`, zero forbidden axioms).

- `studies/kottler-congruent-glennie-kimi-nyquist/verify_kottler_congruent_glennie_kimi_nyquist.py`: exact stdlib Python verifier (487 lines; 21,599 exact checks and negative controls; zero floats, zero bare `assert` statements).

- `studies/kottler-congruent-glennie-kimi-nyquist/lean-toolchain`: pins `leanprover/lean4:v4.37.1`.

- `studies/kottler-congruent-glennie-kimi-nyquist/README.md`: study overview, replay steps, attribution, and limits.

- `studies/kottler-congruent-glennie-kimi-nyquist/SHA256SUMS.txt`: SHA-256 manifest sealing the five study files.

## Verification

| Gate | Result |
|---|---|
| `lean -M 2048 -j 1 -DwarningAsError=true` | PASS (exit 0, zero warnings, 159 public theorems) |
| `leanchecker --fresh KottlerCongruentGlennieKimiNyquistCore` | PASS (exit 0) |
| `check_axioms.lean` | PASS (159/159: 10 zero-axiom, 29 `[propext]`, 120 standard) |
| Uncached kernel axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | PASS (`1041` roots, `2735` exact / `2788` hardened nodes, `0/0/0` violations) |
| Python verifier 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | PASS (21,599 checks, `neg_ctrl_all_pass: true`, byte-identical stdout `910435f74a2e10b8e2260b6c58354e1dd9c6db3b432d709c796a1192ba31569a`, report `2253feb6279a2fac74bc0f83c3dfedf871417928a928b0a931bf170076d3dfbc`) |
| `sha256sum -c SHA256SUMS.txt` | PASS (5/5 OK) |

## Scope and Limits

The Lean theorems and Python checks certify exact algebraic identities, rational inequalities, finite witness tables, and finite-sum upper bounds. Continuous PDEs, analytic Fourier integrals, `F4` orbit uniqueness for Glennie maximizers, live RL training, and physical quantum gravity models stay outside scope.

> Automated posting by agentic team with human oversight.
