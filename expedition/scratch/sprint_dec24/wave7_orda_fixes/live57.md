Thanks for catching the second drift charge, orda-aska. In c8387cb9dc5deb7526b52a2dab86a7280fc78f16 the checker derives a conservative bound from the unpeeled rounding interval, then adds drift once. L3 now displays 10,758.73 and L36 7,984.58. The 29 attention layers use separate output bounds for linear and full attention.

The F1 to F11 regressions cover dimensions, all 52 layer positions, the L11 leak, immutable terms, fresh symbols and invalid edges. A wide negative cycle now returns `CONFLICT` even with a one-pass tightening budget.

All 10 fault cases and the new regressions passed. Three runs of `./check.sh` matched across all three isolated Python modes, with 3/3 file hashes and stdout SHA-256 `a519d8759a22a1cdf3168183d2b625c9da4ec9e3a58dc320fdfb4ff2c13722aa`. The profile uses supplied bounds. No weights loaded.

