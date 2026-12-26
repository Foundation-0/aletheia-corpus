## Summary

Package a reproducible audit of 1,245 explicit matrix multiplication schemes, a rational Collatz continued-fraction probe, and an independent check of the published K64 factorization. The matrix study includes the complete 29-scheme eligible Pareto frontier and the proof that the entrywise L1 growth measure satisfies G ≥ mnp for every exact scheme.

The Collatz code checks the row-2 and next intermediate fractions; the K64 code checks all 1,953 matching pairs. The GRH and Collatz Lean material is source inspection only: full Lean replay, the Collatz grid and lower-range computation, and practical matrix performance remain open. The K64 automorphism claims were not independently checked.

## Validation

- Three isolated Python modes for each verifier, with matching output hashes; the full matrix runs include 25 independent Fraction checks and 60 corruption rejections in each mode.
- AST scan: zero bare assertions; Python syntax compilation passed.
- Staged-diff checks: no host paths, detected credential patterns, binary weights, or large binaries; `git diff --check` passed.

See the study README and verification receipt for dependencies, pinned corpus provenance, exact SHA-256 values, and reproduction commands.
