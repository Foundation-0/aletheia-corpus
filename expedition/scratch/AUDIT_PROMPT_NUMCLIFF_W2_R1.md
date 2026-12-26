You are an independent adversarial mathematical and software reviewer conducting a strict read-only audit of a self-contained numerical verification study staged in the current directory. Use parallel read_file calls ONLY (no shell commands, no edits). Inspect these files:
1. studies/binary64-cliff-atlas-w2/exact_tier2_core.h
2. studies/binary64-cliff-atlas-w2/exact_tier2_core.c
3. studies/binary64-cliff-atlas-w2/exact_cliff_guard.c
4. studies/binary64-cliff-atlas-w2/exact_cliff_guard.py
5. studies/binary64-cliff-atlas-w2/compare_scipy_w2.py
6. studies/binary64-cliff-atlas-w2/test_mutations_w2.py
7. studies/binary64-cliff-atlas-w2/check.sh
8. studies/binary64-cliff-atlas-w2/README.md
9. studies/binary64-cliff-atlas-w2/w2_10600_benchmark_report.json
10. studies/binary64-cliff-atlas-w2/deploy/daytona_baseten_manifest.json
11. studies/binary64-cliff-atlas-w2/deploy/run_offhost_shards.py
12. .github/workflows/verify-binary64-cliff-atlas-w2.yml

Audit rigorously for:
(A) Mathematical soundness of Tier-1 fast-float guard bounds vs Tier-2 exact escalation: can Tier-1 ever return a certified verdict with the wrong sign (false safe or false unsafe) for any valid IEEE-754 binary64 input without escalating? Check Cholesky / Rump-Oishi / Gershgorin / pivot / orbital quadratic / AC nose guard bounds closely.
(B) Exactness and overflow safety of Tier-2 C11 arithmetic and exact parity with the Python exact reference.
(C) Benchmark honesty and numerical fidelity: verify README.md figures match w2_10600_benchmark_report.json verbatim, check for overstated claims, hidden caveats, or synthetic-vs-real conflation.
(D) Test/mutation/CI soundness and cleanliness (no vacuous checks, no leaked internal IDs or host paths).

Output a concise report (<100 lines) with:
- VERDICT: PASS | PASS_WITH_MINOR_NOTES | FAIL
- CRITICAL_DEFECTS (with exact file:line citations, or NONE)
- MINOR_NOTES (with exact file:line citations, or NONE)
- BRIEF_ASSESSMENT (4 bullets covering A, B, C, D).
