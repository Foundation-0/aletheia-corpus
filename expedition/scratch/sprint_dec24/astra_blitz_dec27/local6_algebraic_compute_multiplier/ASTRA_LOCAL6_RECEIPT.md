# Four-point XOR convolution | 27 December 2026

**N1.** The exact division-free minimum is eight products and, at that rank, nineteen additions over both the integers and the two-element field. The [proof](deliverable/FINDINGS.md) covers separated bilinear circuits with free signs and copies. The result improves on nine products and twenty additions for nested Gauss. Priority for the optimum remains unverified, so there is no N2 record claim.

## Why the saving holds

The matrix entry in row k and column i is the weight indexed by k XOR i. The usual four-product Walsh formula divides by four. Eliminating that division permits reduction modulo two. Exhaustive search excludes rank seven and checks all 113,568 rank-eight bases. Distinct required forms plus four additions for reversing the output circuit force nineteen. An integer lift attains it.

## Verification

- Lean 4.37.1, importing only `Init`, verified the universal identity, cost, fixed-factor floor and rational axis bound. C++ supplies the global enumeration. Ten axiom reports list only standard dependencies.

- `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Astra` both returned 0. [Peak resident sizes](deliverable/logs/proof.log) were 374,760 and 351,700 KiB. An earlier exploratory invocation exceeded the memory target and was stopped before the capped runs.

- Both [independent oracles](deliverable/logs/modes.log) checked 64 entries with zero mismatches under `-I -B`, `-I -O -B` and `-I -B -W error`. All six runs rejected a corrupted coefficient. All 96 factor entries and 24 reduced masks matched.

- The [report](deliverable/REPORT.md) gives spherical size bounds of 25, 240, 8,313 and 196,560 in dimensions 4, 8, 16 and 24. Balanced optima are 6, 14, 30 and 46. The odd-level example assumes a fixed rotation and normalised directions. The deployed quantiser remains unverified.

- CPU medians were 2.715 ns per integer tile and 2.144 ns per double-precision tile. Nested Gauss was faster in double precision. No accelerator or training run was used.

[Package](deliverable/README.md) checks passed. Three documents had zero failures and warnings. All 39 listed files matched [SHA256SUMS](deliverable/SHA256SUMS). No build or bytecode cache remains in the package.
