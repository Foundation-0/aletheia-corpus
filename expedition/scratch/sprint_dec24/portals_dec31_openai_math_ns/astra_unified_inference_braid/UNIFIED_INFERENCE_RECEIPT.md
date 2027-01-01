# Unified inference verification receipt

**PASS** for the exact algebra and reference transactions. **NO_FORCED_LINK** for device performance and model quality.

- The verifier uses standard-library integers and rational arithmetic.
- Release modes were `-I -B`, `-I -O -B` and `-I -B -W error`.
- All exited 0 with byte-identical stdout of 1,234 bytes, 0 B stderr and `PYCACHE=0`.
- Stdout SHA-256 is `2c407ffb9b8402c20f0a1bb29d81ab68712fe235039ce13862767dcaaa77eaea`.
- The syntax scan found zero assertion statements and zero inexact literals.
- A separate instrumented run checked all 9,802 true divisions for exact rational results.
- All 640 singles corrected and all 204,480 distinct pairs rejected on the protected boundary record.
- The 65,536-event path has 63 boundary queries. Its all-ones endpoint is 14.
- All 16 configurations passed. Growth at tile 22 preserved the old trace.
- All 112,896 state and report bytes matched. All 441 wire vetoes preserved the input.
- The full run exercised 42 swaps. Rollback restored 1,056 staged shell rows.
- The four entries in [SHA256SUMS.txt](SHA256SUMS.txt) cover the architecture, verifier, sieve and this receipt.

The kernel ABI is proposed. No accelerator timing or perplexity experiment was run.
