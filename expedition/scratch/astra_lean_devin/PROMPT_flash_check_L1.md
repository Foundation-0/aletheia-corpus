Perform a concise read-only anti-vacuity and signature-fidelity sanity check on `ProbFormerShift.lean` (against `LOCKED_SIGNATURES.json`).
Check:
1. All 25 locked theorems (`int_roundtrip` through `varQ_constant_zero`) are non-trivial, non-vacuous, and mathematically faithful to `ProbFormer` `Eq.(33)` shift-invariance obstruction & exact centered + `Q/K`-factorized repair.
2. `uA`, `covA`, `eq33Var`, and `repairedVar` are independently defined (not made true by definition), and `constant_ten_counterexample` (`25 > 0` vs `0`) & `nonconstant_ratio_counterexample` (`1 -> 5` with fixed denominator `1/2`) are genuine concrete counterexamples.
3. Zero forbidden escapes (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `Float`, `import`, `set_option`).
Reply with a compact JSON object: `{"module": "ProbFormerShift", "locked_checked": 25, "vacuous_count": <int>, "forbidden_count": <int>, "verdict": "PASS"|"FAIL", "notes": "<=120 chars"}`.
