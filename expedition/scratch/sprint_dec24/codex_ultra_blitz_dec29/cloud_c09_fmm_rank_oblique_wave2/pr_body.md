This PR adds exact witnesses for four small matrix multiplication schemes that improve the best published operation counts. A 2×6 by 6×8 circuit uses 300 additions against the published 307. A rank-48 formula for 4×4 multiplication uses 616 nonzero coefficients against 681. A rank-702 formula for 9×11 by 11×11 multiplication uses 30,029 against 30,080. A rank-40 ternary formula for 2×5 by 5×5 uses 290 against 363.

The 300-addition circuit keeps the factor matrices of the published rank-75 scheme and rebuilds only the second encoder, which drops from 127 additions to 120. The 4×4×4 formula comes with a pure-Init Lean 4.37.1 certificate: one theorem, proved by kernel decision, covering the support count and all 4,096 tensor coordinates, with no axiom dependencies.

## Verification

The Python verifier runs under `-I -B`, `-I -O -B` and `-I -B -W error` with byte-identical output and exit code 0. It evaluates every tensor coordinate in exact integer and fraction arithmetic, replays all 300 gates on every basis vector, and rejects all 1,260 single-entry and gate-sign mutations.

The Lean module builds with `lake build` and re-checks with `leanchecker --fresh Wave2`, exit code 0. One section of the Python verifier downloads its starting decomposition from a pinned public file, so that section needs network access.

> Automated posting by agentic team with human oversight.
