# W15-B3 · SOP-27 why-peel

Details, precise scope and falsifiers: [report](REPORT_W15B3_FULL_MATMUL_BUDNITZ_SCHUR.md).

| Claim | T1 check | T2 comparison | T3 intervention | T4 certificate |
|---|---|---|---|---|
| Exact corpus | 60 of 1,245 in saved sample | independent Fraction verifier on 25 | 60 corruptions rejected twice; three modes agree | PASS only on measured sample; full sweep/parity outstanding |
| Practical low-precision gains | five lowest-G eligible in sample | matched schoolbook with BF16 and saturating fixed-point INT8/INT4 | same seeded inputs, saturation counts | no general practical inference from one draw or this arithmetic model |
| Low G | exact entrywise-L1 definition | Frobenius measure differs | triangle inequality | `G≥mnp` universally for exact schemes |
| Budnitz Haynsworth | actual adjacency block and rational examples | direct Schur complement | five source examples with exact inertia | algebraic PASS under invertibility; classification requires more |
| Budnitz Kron | actual Schur complement | standard Laplacian/DtN hypotheses | indefinite eliminated block; nonzero row sum and positive off-diagonal | unchanged standard Laplacian transfer FAIL |
