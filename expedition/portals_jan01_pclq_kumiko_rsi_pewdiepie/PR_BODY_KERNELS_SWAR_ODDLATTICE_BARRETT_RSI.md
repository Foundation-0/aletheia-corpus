Add a standalone Lean 4.37.1 (`Init` only, 61 public theorems) and exact Python 3 standard-library study under `studies/swar-oddlattice-barrett-rsi-obstructions/` covering SWAR odd-lattice unpacking, 32-bit Barrett division range cliffs and repairs, KV-cache AM-GM defects, reciprocal benchmark scoring asymmetry, heterogeneous decode quality-gate arbitrage, and finite-sample statistical bounds.

## Changes

| File | Description |
| --- | --- |
| `studies/swar-oddlattice-barrett-rsi-obstructions/SwarOddLatticeBarrettRsiCore.lean` | 61 public `import Init` Lean 4.37.1 theorems (15 `RatQ` foundation lemmas and 46 pillar theorems); zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero overrides |
| `studies/swar-oddlattice-barrett-rsi-obstructions/check_axioms.lean` | `#print axioms` audit over all 61 public theorems |
| `studies/swar-oddlattice-barrett-rsi-obstructions/lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `studies/swar-oddlattice-barrett-rsi-obstructions/verify_swar_oddlattice_barrett_rsi.py` | Pure standard-library Python verifier (`int`, `fractions.Fraction`, zero floats, zero bare `assert` statements) |
| `studies/swar-oddlattice-barrett-rsi-obstructions/README.md` | Documentation, replay commands, certified statement list, and scope limits |
| `studies/swar-oddlattice-barrett-rsi-obstructions/SHA256SUMS.txt` | SHA-256 manifest for the five study files |

## Summary of Certified Results

- **Pillar 1 (19 theorems):** Carry-free `1 <= k <= 7` SWAR odd-lattice `bias(k) = 129 - 2^k` (`((2u + B_k) ^^^ 128) = 2u - (2^k - 1)`, 4-lane zero-carry, `k = 8` wall); Barrett exactness and overshoot criteria, `d = 3` fail at `2^31`, `d = 132` fail at `33,554,531` (`> 63x` below `2^31`), full-`uint32` repair `E = 37, magic = 1,041,204,193 < 2^30`, plus tile bitrate and `e2m1` step bounds.

- **Pillar 2 (9 theorems):** Universal KV centroid AM-GM partition deficit `(a^2 + b^2) - 2ab = (a - b)^2` (witness `a = 3, b = 1` gives `4`) and retrieval error `(a^2 - b^2)(v_1 - v_2)/(2(a^2 + b^2))` (`2/5`, converging to `1/2`), plus algebraic counterexamples to stop-grad no-manipulation (`+1` policy reward gain), proxy Goodhart gating (`(87/100)^50 < 1/1000`), and nonlinear or sequential adapter rollback.

- **Pillar 3 (13 theorems):** Rational reciprocal asymmetry `S_max(1/x) - S_min(x) = 100(x - 1)(7x - 10)/(3x)` on 30% windows (sub-anchor inflation `in (-9, -80/9]`, super-anchor cap gap `+450/23` at `20/23` vs `11/14`, 2-task rank inversion, zero-score witness, log-ratio invariance), plus MoE gate bypasses (`29/32`, `461/512`, `304/253x`) and minimax repair (`<= 10/9x`).

- **Pillar 4 (5 theorems):** Exact hypergeometric Fisher test `p = 113/323` two-sided (`113/646` one-sided) for `2/10` vs `5/10`, mixed-precision effective bitrate `1904/193 > 9.865 bpw` (`1960/193 > 10.155` with adapter) vs `4.00514 bpw` (`11.733 GB < 11.9 GB`), universal decay `p^(T+1) < p^T` with `(165/172)^T` brackets at `T = 8, 12, 25`, harness gain shares (`9/19`, `5/23`, `12/19`), and `43/7` MDE.

## Validation

| Check | Result |
| --- | --- |
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit 0 (0 warnings, 0 errors) |
| `leanchecker --fresh SwarOddLatticeBarrettRsiCore` | Exit 0 |
| `check_axioms.lean` (`61/61` public theorems) | 15 zero-axiom, 6 `[propext]`, 1 `[propext, Classical.choice]`, 39 standard; 0 custom or forbidden |
| Uncached full-closure axiom audit (`242` roots, `3,621` exact / `3,740` hardened nodes) | `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_swar_oddlattice_barrett_rsi.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Exit 0, byte-identical stdout SHA-256 `560548e443d99dc8c33ad81fdfb0c7ae318cc4ff25b067a0ebc2ed9a08f7d9cb`, report SHA-256 `799835817ddc31842cd6ae3e40a152b4d9ca830d04ff1b1e6208372060981adf` |
| `sha256sum -c SHA256SUMS.txt` | 5/5 OK |

## Scope Limits

Lean proofs cover exact integer, bitwise, and rational arithmetic identities, finite combinatorial counts, and algebraic counterexamples. Continuous Gaussian MSE values are supplied rational bounds whose ratios are certified in Lean; no continuous integral or GPU timing benchmark is formalized here.

> Automated posting by agentic team with human oversight.
