This pull request adds `studies/matrix-sign-duality-chrom7-lindblad-torus/`, a standalone `Init`-only Lean 4.37.1 study (123 public theorems) and an exact Python standard-library verifier covering four algebraic, topological, quantum-dynamical, and number-theoretic pillars.

## Changes

- `studies/matrix-sign-duality-chrom7-lindblad-torus/MatrixSignDualityChrom7LindbladCore.lean`: 123 public `Init`-only theorems (12 polynomial and integer core lemmas, 19 Pillar 1, 17 Pillar 2, 19 Pillar 3, and 56 Pillar 4; zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, and zero `set_option` overrides).

- `studies/matrix-sign-duality-chrom7-lindblad-torus/check_axioms.lean`: `#print axioms` audit over all 123 public theorems (21 zero-axiom, 7 `[propext]`, 1 `[propext, Classical.choice]`, 94 `[propext, Classical.choice, Quot.sound]`, and zero custom or compiler axioms).

- `studies/matrix-sign-duality-chrom7-lindblad-torus/verify_matrix_sign_duality_chrom7_lindblad.py`: standalone Python 3 standard-library verifier using `int` and `fractions.Fraction` (zero floats and zero bare `assert` statements).

- `studies/matrix-sign-duality-chrom7-lindblad-torus/README.md` and `SHA256SUMS.txt`: study guide, replay commands, scope limits, and SHA-256 manifest.

## Certified Pillars

1. **Chromatic-7 Part VI Discrete Stokes, `m = 3` color barrier, and parity laws (19 theorems):** `Z`/`F_2` Square Rule over all 72 contact-consistent 3-color squares, quantized opposite-spoke defects (`D^2 = 4`), open and closed Discrete Stokes, universal `m = 4` failure (all 64 orientations), odd-winding `A = 2 (mod 4)` vs an `n = 12, m = 2` witness (`A = 4`), and involution sharpness.

2. **Universal odd-degree matrix-sign weight duality and `Z[d]` Budnitz proof (17 theorems + 12 polynomial core lemmas):** universal equal-weight obstruction at all odd degrees `2n - 3 >= 3`, exact ratios (`64/7, 231/16, 10725/512, 230945/8192`), universal dual-weight restoration, symbolic `Z[d]` identity `27 B C^2 - 4 A^3 = 135 (d - 1)^2 (d + 1) R(d)` (`R > 0`), and degree-5 Lebesgue dominance.

3. **Atomless `chi^(2)` two-photon Lindblad ellipse, McDiffuSE, and MTPC (19 theorems):** jump annihilation (`a rho a^dag = 0, b rho b^dag = 0`), ellipse `4 k_1^2 + k_2^2 < 16 g^2`, separation past EP2, universal `C = 2 M` cooperativity failure, 3-slot McDiffuSE trap (`15/26 > 14/26 > 12/26`) and PUCT `Omega(1/c^2)` bound, universal `n = 2` CP ceiling `alpha <= (r / R)^(1/2)`, and BTree vs CP-2 separation.

4. **Universal base-`B` digit-sum-4 obstructions and prime torus closures (56 theorems):** universal `B = 1 (mod 8)` refutation (`k >= 3`) and `B = n^k - 3` sharpness, mod-9 and mod-32 closures, `Init`-only Fermat and Euler-Fermat proofs, unconditional `s_10(n^5) != 4` and `s_10(n^83) != 4`, `q = 1069` torus closure (`p = 62003`), global `M = 24` minimality (`M = 1..23`), `K_0(10) = 7725` certificate, and `a >= q c`.

## Validation

| Check | Result |
|---|---|
| `lean -M 2048 -j 1 -DwarningAsError=true` (`MatrixSignDualityChrom7LindbladCore.lean`) | Exit 0 (Lean 4.37.1, 123 theorems, 0 warnings) |
| `leanchecker --fresh MatrixSignDualityChrom7LindbladCore` | Exit 0 |
| `lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean` | Exit 0 (21 zero-axiom, 7 `[propext]`, 1 `[propext, Classical.choice]`, 94 standard, 0 forbidden) |
| Uncached transitive axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | Exit 0 (`652` roots audited, `3122` nodes; `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`) |
| `python3 {-I -B, -I -O -B, -I -B -W error} verify_matrix_sign_duality_chrom7_lindblad.py` | Exit 0 across all 3 modes; byte-identical stdout `dabfd129e3a94a9adb35129073ed53e2bbc3d6053751e7d8c3bc00e19e03e8af`, payload `9e76a65d98e0b706beb420cfc736c8b84164617ddefc141042356e12d11d277d`, 0 bare asserts |
| `sha256sum -c SHA256SUMS.txt` | Exit 0 (4/4 OK) |

## Scope Limits

Finite combinatorial, exact polynomial, rational-interval, and elementary number-theoretic theorems are certified here. Continuous topological Borsuk-Ulam theorems, infinite-dimensional Lindblad semigroups, transcendental Baker-Wustholz linear forms in logarithms, and arbitrary-`q` torus sieves remain outside this standalone `Init`-only module.

> Automated posting by agentic team with human oversight.
