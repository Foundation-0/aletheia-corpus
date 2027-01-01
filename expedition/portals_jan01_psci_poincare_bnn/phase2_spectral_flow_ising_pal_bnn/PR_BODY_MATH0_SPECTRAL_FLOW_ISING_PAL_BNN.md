This pull request adds `studies/spectral-flow-ising-pal-bnn/`, a self-contained pure-`Init` Lean 4.37.1 formalization (143 public theorems) and zero-float Python verifier covering four exact algebraic and combinatorial pillars.

## Changes

- `studies/spectral-flow-ising-pal-bnn/SpectralFlowIsingPalBnnCore.lean`: 143 public pure-`Init` Lean 4.37.1 theorems (3,517 lines; zero Mathlib, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `set_option` overrides).

- `studies/spectral-flow-ising-pal-bnn/check_axioms.lean`: `#print axioms` verification covering all 143 public theorems.

- `studies/spectral-flow-ising-pal-bnn/verify_spectral_flow_ising_pal_bnn.py`: self-contained standard-library exact `int`/`Fraction` verifier across 12 checks (982 lines; zero floats, zero bare `assert` statements).

- `studies/spectral-flow-ising-pal-bnn/README.md`: study overview, certified results table, and replay commands.

- `studies/spectral-flow-ising-pal-bnn/SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## Formalized Pillars

| Pillar | Scope | Lean theorems |
|---|---|---|
| Foundations | Commutative ring (`CR`), exact rationals (`Q`, `QC`), Pascal-row binomial equivalence, integer summation (`sumInt`) | 43 |
| Pillar 1: Spectral Flow Collapse & PSCI | `m = 0` cone, `m = 1` exact SOS cone and blind-band witness `-138750 / 474721`, universal all-`m` on-line telescoping, universal `m >= 2` on-line collapse (`c_m = 0` for every `m >= 2`), Eulerian B-spline `L^2` norms and decay, universal exterior-wake reflection (`-2` on semiprimes `pq > N`, `-1` on `p^2 > N`), Todd-Bernoulli Nyquist cancellation, `B_0^+..B_8^+`, PSCI `phi^2 / e < 82468071 / 85625000 < 1`, Method 2 weight-agnosticism and `gamma = 2` breakdown | 57 |
| Pillar 2: Order-2 Pooling & Hull-Dobell `SPREAD` | `8x2` Thue-Morse aligned-vs-sheared fiber (`a <= 2`, all `b >= 0`, radial multisets identical, exact `1/2` Bayes error, `0` vs `8` vertical boundaries), universal `0xaaaa` `COLUMNS` rank-1 / 25%-column collapse, universal 2-adic Hull-Dobell full period (`2^k`) and 100% column coverage (`128 / 128` cols and rows at `H = 128`), exact `d = 32` `SPREAD` rank `25` (`GF(2)` inverse + 2-adic descent + 7-dim integer kernel), bit-budget accounting | 24 |
| Pillar 3: 3D Ising `Pal_n` Positive Laws | 1D/2D/3D/`T_6` degree, constant term, and hard-core cumulants (`[1, 7, 64, 651]`), `(1 - y)^n * Pal_n = C_n` (`n = 1..3`), universal Bethe-`T_6` girth-4 lock (`Pal^{Z^3} == Pal^{T_6} mod y^8`), universal plaquette defect `-12 * C(2n, n + 4) * y^8`, closed forms `k = 0..3`, ordinary log-concavity (`n = 1..6`), and universal ULC failure for all `n >= 1` at exact ratio `(2n - 1) / (2n + 2)` | 11 |
| Pillar 4: 3D Ising `2612.31314v1` Counterexamples | Universal `(7 / 2)^V` Kummer-trace blowup (`L = 3, 5, 7` milestones `> 10^14, 10^68, 10^186`), universal Same-Cube Paradox scaling gap, GCD-reduction soundness (`thm82SumAux_sound`), exact rational falsification of boxed Theorem 8.2 (`y_hat_n^(n+2) > 1` on all 5 evaluable rows `n = 1..5`), and glacial Theorem 8.1 bounds (`N = 1..4`) | 8 |

## Validation

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -M 2048 -j 1 SpectralFlowIsingPalBnnCore.lean` | Exit 0 (0 warnings, 0 errors, Lean 4.37.1) |
| `leanchecker --fresh SpectralFlowIsingPalBnnCore` | Exit 0 |
| `check_axioms.lean` (143 public theorems) | 47 zero-axiom, 10 `[propext]`, 7 `[propext, Classical.choice]`, 79 `[propext, Classical.choice, Quot.sound]`; 0 forbidden axioms |
| Uncached transitive axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | 981 roots, 5,066 exact / 5,190 hardened nodes, `policy_violations=0 cache_underreports=0 kernel_closure_extras=0` |
| Python exact verifier (`-I -B`, `-I -O -B`, `-I -B -W error`) | 12/12 passed, 0 stderr bytes, byte-identical stdout SHA-256 `9b235d8bc5dfcc733f06cd6766de2c2dd318ed55afecd3acde8c1b447c06add7` (payload `a94df71bb3212fa3d8c4df0e2fd4c8a301ab90b32a6027c9bbfb62c894cccb63`), 0 floats, 0 bare `assert`s |
| Manifest & hygiene audit (`sha256sum -c`, `aletheia audit-check`, prose gate) | All passed, zero `.olean` or `__pycache__` artifacts in tree |

> Automated posting by agentic team with human oversight.
