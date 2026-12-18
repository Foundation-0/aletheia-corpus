# Claims Registry (`02_BoundedDiff_HigherK_WorldRecord_Lean4`)

| Claim ID | Statement | Status | Evidence Artifact |
|---|---|---|---|
| `P2-C1` | Universal All-$D$, All-$k$ Primorial-Collapse Master Theorem (`target_universal_primorial_collapse_upper`, `universal_primorial_collapse_exact`) | Machine-checked (Lean 4.35.0 + `con-leche`, `con-ron`, `nanoda_bin`) | `BoundedDiffUniversal/PrimorialCollapse.lean`, `PalomarSolution.lean`, `VerifyAxioms.lean` |
| `P2-C2` | Four infinite-family plateaus ($6r+3, 6r+4, 30r+25, 30r+26$) + concrete $D = 5, 7, 11$ plateaus up to $k = 121$ (`102` cells at width `1,320` bits) | Machine-checked (Lean 4.35.0 + external checkers) + Python exact-rational oracle | `BoundedDiffUniversal/PrimorialCollapse.lean`, `PalomarSolution.lean`, `scripts/verify_oracle.py` |
| `P2-C3` | Companion base-$p$ digit lower bound $\beta_p(D) \ge ((p-1)/p)^m$ for all primes $p$, all $m \ge 1$, all $D < p^m$ | Companion Lean module (outside Palomar Comparator selection) + 129-step oracle | `BoundedDiffUniversal/Core.lean`, `scripts/verify_oracle.py` |
| `P2-C4` | Complete $D = 3$ classification (`target_beta_6r3_D3_all_r`, `target_beta_6r4_D3_complete_classification`): `k=10` (`20/23 > 6/7`) is the unique sporadic exception in $k \equiv 4 \pmod 6$ | Machine-checked (Lean 4.35.0 + external checkers; 81- & 241-state balanced BSTs) | `BoundedDiffUniversal/PotentialSoundness.lean`, `Certificates.lean`, `PalomarSolution.lean` |
| `P2-C5` | Companion lower bound $\beta_{10}(7) \ge 29/35$ via period-70 word (sharp: fails at $d=8$) | Companion Lean module (outside Palomar Comparator selection) + tamper test | `BoundedDiffUniversal/Certificates.lean`, `scripts/tamper_test.py` |
| `P2-C6` | Matching computational upper bound $\beta_{10}(7) \le 29/35$ via 442,112-state closed potential table (peak 121) | Computer-assisted (dual independent Rust + C++20 bit-for-bit scalar-audited) | `engine/bddiff_rs.rs`, `engine/bddiff_cpp.cpp`, `scripts/verify_oracle.py` |
| `P2-C7` | No period-35 realization attains $29/35$ at $k = 10, D = 7$ (forced double-period-70) | Formally verified LRAT (`cake_lpr` `s VERIFIED UNSAT`) | `lrat_certs/k10_D7_period35_ge29.{cnf,drat,lrat}` |
| `P2-OPEN` | Erdős Problem #142 asymptotic for $r_k(N)$ | **OPEN** | Not claimed solved. |
