# LPI-355 · Verified locally
Both original sources are unchanged. Build and replay ran in `/tmp/lpi355_lean_check`.
## SHA-256
- `Unlocks1337.lean` — `970ea95b22fb62892c8903d98ba359fddb21fecb4e6de4863817cfad5c560df1`
- `verify_1337_unlocks.py` — `2dd839851268bdf1be4dd8a7bffce22d6b64ab6ccc5409f45a0c9e1e66f76e16`
- `UNLOCKS_1337_SYNTHESIS.md` — `0f77a5e69effe1e7a5d8a0218dfe4b743962bb7ddd5ea49649e4805717f1b1be`
- Isolated `Unlocks1337.olean` — `45b773d07c560e4881e2a588add0f6035687d7ef69791187e81def7fd5351ee2`
- All three stdout streams — `96ed6fbbf5e12935c4d6747f3bc0e53bab2dcd38cda563cb34929a4b51ceb690`
## Checks
- Lean 4.33.1 with math0 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. `-DwarningAsError=true` passed with empty log.
- Zero occurrences of `sorry`, `admit`, `axiom`, `implemented_by`, `opaque` in the Lean source.
- 177 theorem declarations + 9 lemmas = 186 named proofs. `#print axioms` passed for all 186, including private helpers.
- All 472 module declarations audited, including 413 theorem-kind entries with generated proofs. Only `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker Unlocks1337` and `$HOME/.local/bin/leanchecker --fresh Unlocks1337` both exited 0.
- Python 3.14.8 used integers and Fractions. No assert statements or floats. Instrumented division and power checks passed.
- `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` each exited 0 with empty stderr and identical 2491-byte stdout.
- Matched 40 source signatures and 7 quoted output lines verbatim. Seven supplemental Lean checks in the synthesis passed separately.
## Results
- Induction coefficient ≥ 1/38. Mixed PSD bound exp(V/40), diagonal and permanent exp(V/39). Upstream induction ≥ 1/48 and final exp(V/50).
- Erdős 36 on the restricted 34-cell word has a cubic drop versus quartic in #2929. At t = 1/8192 the gain factor exceeds 12288.
- Asymmetric 32-state total 203/2 → 106 → 217/2. Tight paths and matching dual flow certify optimality.
- The word and flow data come from Python. The supplement checks the finite peak and flow separately from the original general theorems.
- No external publication. Upstream sharing awaits PI sign-off.
