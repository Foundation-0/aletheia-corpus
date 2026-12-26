# LPI-360 · Verification receipt

- [Why-peel and Stage 1 protocol](LPI360_TIME_QUOTIENT_WHY_PEEL_AND_ML.md) SHA-256 `725f8d77d619b96db9d1df056c45a3c1148cd9a54a978087f9c52f3bf77905b2`
- [Lean source](TimeQuotientMetriplectic.lean) SHA-256 `b2ada9de907a2f874b0c883f1b014ba51797110a98ec3e80271d849b921987b7`
- [Exact verifier](verify_time_quotient_metriplectic.py) SHA-256 `1be7e832a3b6b773f3694e5a7674f9f0305b4013dc7edbb3db41cf59dfd64dbe`
- Lean 4.33.1 · read-only math0 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` · build in `/tmp/lpi360_lean_check` with `-DwarningAsError=true` passed.
- Object SHA-256 `e3acf28a1fd7125f981ba388cb75f5156be967e3f90958b7cee7f834630fa1f7` · `$HOME/.local/bin/leanchecker --fresh TimeQuotientMetriplectic` exited 0.
- All 54 named theorems audited with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` appear. Zero forbidden declarations or placeholders.
- Source-order axiom output SHA-256 `fc7832664323439e70b6c2f4dbe8d81171eedf7e367edb8eb170cc1009d8cd8b`
- Python 3.14.8 · `-I -B`, `-I -O -B`, `-I -B -W error` and combined `-I -O -B -W error` all exited 0 with empty stderr and identical 1,867-byte stdout.
- Stdout SHA-256 `7150a86f944c8fe82239190105230e17661855224f91b7237e1ce7504626d928`
- Canonical witnesses SHA-256 `1abaf45c4d44ba31730272191b2a6c624b1d74f80ae817980422891240b5e31b`
- 14,379 finite checks with integers and fractions. Zero floats or bare assertions. See the report for replay commands.

## Findings

- Reversal pairs entropy changes of opposite sign. A quotient alone supplies no preferred arrow.
- The Schwarzschild static rate vanishes while infall crosses in finite proper time. Equilibrium constrains allowed entropy variations.
- Symmetric linear flows exclude oscillatory modes. Nonlinear gradients can spiral. A contracting flow can have an expansive generator.
- A frozen LLG chart gives a scaled turn. Strict GENERIC is realized with an energy reservoir.
- Repeated bounded kicks have sharp gain $S_k$. Exact worst-case decoding needs $c^k d>2\epsilon S_k$. Damping attenuates useful amplitude too.
- For $A=1,B=9$ the proxy minimum is 16 at $c=3/4$. Stage 1 is specified only. The prior #557 run hash discrepancy is documented in §6.
- N0 priority. No new GPU run or Claude use. The two protected Lean source hashes were unchanged.
