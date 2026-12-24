# Stage Receipt: m-adic Minkowski peaks and odd-prime p-adic period law

- **Branch:** `feat/m-adic-minkowski-peaks-and-padic-period-law`
- **Commit SHA:** `9f60e7239319f6c45243cdad4d6ca83236586e27`
- **Theorems:** 102 named theorems (60 `MinkowskiPeaks`, 42 `PadicPeriodLaw`); `CheckAxioms.lean` audited 494 compiled theorem declarations.
- **Lean build / audit:** `./verify_lean.sh` exit 0; `lake build` 7 jobs; all dependencies in `[propext, Classical.choice, Quot.sound]`; `leanchecker -v` and `leanchecker --fresh` PASS on both modules.
- **Python verifier:** 3-mode R4 parity exit 0 on all runs, byte-identical SHA-256 `4913ffac350cccafd6b1c63d1aaebdbebe31b2db3c3924be6c9f2ad0b65eb27d`; `ALL CHECKS PASSED: 932152`.
- **Hygiene scan:** 0 hits across all staged files (required + extended patterns); no `.lake`, `__pycache__`, or `.olean` staged.
- **Files staged:** 10 source/doc files under `studies/m-adic-minkowski-peaks-and-padic-period-law/`.
- **Push/PR:** Not performed; ready for coordinator.

**Suggested PR title:** Formalize m-adic Minkowski peaks and the odd-prime p-adic period law

**Summary:** Adds pure-`Init` Lean 4.36.0 proofs of the weighted Davenport constant duality bridge, the infinite m-adic Minkowski equality and peak family, universal divisor ceiling, all-rank isolated dyadic peaks, the rank-two ternary peak at n = 27, and the unconditional odd-prime p-adic period law including p | c, with dependency audit and an independent exact-integer Python verifier.
