# Strike C1 summary: hexagon:2612.04215v1

**Headline: L(28) = 14,189,300,403,201 is VERIFIED. All four claims hold; no counterexample or gap found.**

| # | Claim | Verdict | Basis |
|---|---|---|---|
| 1 | A(2^m) = tau(m) - 1, m >= 2 | VERIFIED | Lean, all m; Python, m <= 64 |
| 2 | A(2^m + 1) = tau(odd part of m), m >= 1 | VERIFIED | Lean, all m; Python, m <= 64; no edge-case bug |
| 3 | Density >= 1/(8D^2); k = 3, D = 168 | VERIFIED | Proof read by hand; class is N = 148 mod 168 (Lean) |
| 4 | L(28) = 14,189,300,403,201 | VERIFIED | A = 28 in Lean; minimality by exhaustive sieve |

**Minimality sweep:** every integer in [3, H] covered in 64 s by our own C code.
- All four rows of the paper's Table 1 are reproduced exactly.
- The 354,724,730,553 accumulated terms equal the closed form.
- OEIS a(26) and a(27) were recovered as positive controls.

**R4:** 269 checks, 0 failures, exit 0 in all 3 modes, byte-identical output (`277bd305...f2413b`).

**Lean:** 4.37.1, no Mathlib, no `sorry`, standard axioms only, `leanchecker --fresh` exit 0.

**Limits:** minimality is computational, not a Lean proof, and uses the paper's filtering method.
The Python run validates the sieve log; it does not redo the sweep. The density limit is not in Lean.

**Novelty:** N0 (replication). The witness itself is Husnain Raza's 2024 OEIS upper bound.
Details: `STRIKE_C1_REPORT.md`.
