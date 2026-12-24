# Claims Ledger — `BoundedStepPeriodicity`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomaly #29 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Bit-parallel kernel certification of D=12 period-177 Roth escape (56/177 > 6/19 by 2/3363, explicit d=13 witness) and k=6, D=11 period-89 (58/89, explicit d=12 witness) | Lean 4.35.0 kernel (`roth_escape_D12_period177`, `k6_D11_period89_certified`) | Kernel-proved |
| C2 | Universal Prime-Step Two-Digit Cantor Plateau Law: for EVERY prime p, beta_p(p^2 - 1) >= (p-1)^2/p^2 (certifying k=7, D=48: 36/49), plus Cantor tripling and doubling reversal | Lean 4.35.0 kernel (`two_digit_cantor_avoids_pAP`, `prime_cantor2_instances`, `cantor_tripling_3ap_free`, `doubling_reversal_exact`) | Kernel-proved |
| C3 | Exact sparse 2-step minimizer beta_3({1,3}) = 4/7 < 2/3 = beta_3({1,2}) proved for ALL N via 64-state and 16-state De Bruijn Karp potentials | Lean 4.35.0 kernel (`karp13_verified` [0 axioms], `sparse13_upper_bound_all_N`, `sparse13_lower_witness_period7`, `sparse12_upper_bound_all_N`, `sparse12_lower_witness_period3`) | Kernel-proved |
| C4 | Independent Python exact bitmask + Karp/SPFA verification across all sparse 2-step pairs ({1,3}=4/7, {2,3}={3,4}=3/5, {1,2}={1,4}={1,5}={2,5}=2/3) | Independent Python oracle (`scripts/verify_bounded_step.py`) | Computationally cross-checked (100% match) |
