# Two-pass analytic verification receipt

- [Proofs and literal erratum](TWOPASS_ANALYTIC_THEOREMS.md) cover the sharp box bounds, both shear thresholds, dwell extrema and three-dimensional cascades.
- [T1–T4 false-bedrock sieve](SOP27_WHY_PEEL_TWOPASS_ANALYTIC.md) records counterexamples and scope.
- [Exact verifier](verify_twopass_analytic_theorems.py) uses the standard library and integer or rational arithmetic.
- `TOTAL_CHECKS=35307 MATCHED_NULLS=2072 FAILURES=0`
- Modes `-I -B`, `-I -O -B` and `-I -B -W error` produced byte-identical stdout.
- Stdout SHA-256 `7215e7bec0838b150b256a9966930c84f660fbb7dda017355a3df72ab6d0951a`
- Each mode had `0 B` stderr and `PYCACHE=0`.
- Syntax audit found zero bare assertions and zero floating literals. Every executed division used rational arithmetic.
- PR #67 at `73a0548055e3c24ab7afffa0427bd8cd951a1d2b` needs the single-pass correction. The patch passed on a copy and rejected the restored factor 16.
- The originals remain unchanged. `NO_FORCED_LINK` to continuum instability.
- `sha256sum -c SHA256SUMS.txt` verifies the four files, including this receipt.

