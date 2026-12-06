Perform a concise read-only anti-vacuity and signature-fidelity sanity check on `OpenMathLifts.lean` (against `LOCKED_SIGNATURES.json`).
Check:
1. All 40 locked theorems across the 4 clean-room families (`A`: 12 FSTW `1606.05050` ring/trace/shift theorems; `B`: 6 Friesen-Hamed-Lee-Theis `1208.2920` circulant fooling-set + explicit rank-`<=4m` factorization theorems; `C`: 10 Zabolotskii `OEIS A061313` Stern-Brocot / Hirzebruch CF theorems; `D`: 12 Sloan-Szorenyi-Turan `ECCC TR05-023` star-tournament minimal volume + circulant attainment theorems) are genuinely universal, non-trivial, and non-vacuous.
2. Zero forbidden escapes (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `Float`, `import`, `set_option`).
Reply with a compact JSON object: `{"module": "OpenMathLifts", "locked_checked": 40, "vacuous_count": <int>, "forbidden_count": <int>, "verdict": "PASS"|"FAIL", "notes": "<=120 chars"}`.
