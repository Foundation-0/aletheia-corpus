# n0sys R3 fix receipt

| Finding | Resolution and bundle references |
|---|---|
| P0-1 | Ground the union proof closure under the destination's assumptions. The exact transfer, refuter and counter-refuter cases pass in both models. `n0sys/adjudicate.py:451`, `n0sys/independent_checks.py:602`, `n0sys/verify_phase1.py:1785`, `n0sys/independent_checks.py:1332`, `INTERFACE_CONTRACT.md:111`. |
| P1-1 | Expand each attack source once. The duplicate-edge counterexample and 240 seeded comparisons pass. `n0sys/adjudicate.py:248`, `n0sys/independent_checks.py:501`, `n0sys/independent_checks.py:1382`, `n0sys/verify_phase1.py:1841`. |
| P1-2 | Both Phase 0 paths apply grounded conflict rules, context filters and transfer-only guards. `n0sys/verify_phase0.py:1246`, `n0sys/verify_phase0.py:1754`, `n0sys/verify_phase0.py:3352`. |
| P1-3 | Implementation mutations exercise transfer context, worklist deduplication, guards and certificate binding. `n0sys/verify_phase1.py:2526`, `n0sys/verify_phase1.py:2544`, `PHASE1_REPORT.md:156`. |
| P1-4 | Correct the transfer, closure hash and factorization claims and pin the reviewed fixtures. `fixtures/F1_conditional_vs_unconditional.json:1`, `fixtures/F4_verge_schur_9_2.json:1`, `fixtures/F6_pairwise_impossibility_G1_G2.json:1`, `fixtures/benchmark.py:11`. |
| P2-1 | Malformed UTF-8 and excessive nesting raise `RunnerError`. `n0sys/runner.py:74`, `n0sys/runner.py:83`, `n0sys/verify_phase0.py:3061`. |
| P2-2 | A configured retrieval plugin returning `None` records a rejection. `n0sys/runner.py:216`, `n0sys/verify_phase0.py:3121`. |
| P2-3 | Map callback `incompatible_assumptions` to the query rejection status. `n0sys/adjudicate.py:395`, `n0sys/verify_phase1.py:1886`. |
| P2-4 | List `conflict_self_loop` as an exception and the closure hash mismatch as an integrity label. `INTERFACE_CONTRACT.md:330`. |
| P2-5 | Count scanned files and scan both generated seal texts before writing. `n0sys/run_r4.py:334`, `n0sys/run_r4.py:816`, `n0sys/verify_phase1.py:1988`. |
| P2-6 | State the synthetic witness and supplied attack dependencies, and the discovery benchmark's status. `PHASE1_REPORT.md:9`, `n0sys/verify_phase1.py:1899`. |
| P2-7 | Recompute sweep totals and compare the F6 expected block to derived results. `n0sys/verify_phase1.py:1208`, `n0sys/verify_phase1.py:1404`, `n0sys/independent_checks.py:961`, `n0sys/independent_checks.py:1033`. |
| P2-8 | Three matched claims reach arithmetic. The zero denominator is rejected at claim insertion and by the direct arithmetic verifier. `fixtures/F4_verge_schur_9_2.json:1`, `n0sys/verify_phase0.py:2022`. |
| P2-9 | Model, vendor and CLI names are covered by manual review. `INTERFACE_CONTRACT.md:245`. |
| P2-10 | Describe edge sequence numbers and scope that can be empty. `README.md:24`. |

Checks passed 151/151 (67 Phase 0, 57 Phase 1, 27 independent). Mutants killed 158/158 (88 Phase 0 and 70 Phase 1). Implementation and input 55, assertion sensitivity 103, survivors 0, misattributed 0, crashes 0. Both injected crash controls passed.

R4 write and all three checks exited 0. Identical check stdout SHA-256 `7a2e0187241d4dcd646abdf1cd870c7ae01bae5facb940ffa7ef0d15d5733586`, stderr 0 bytes. Read-only checks saw zero mtime or SHA changes and zero filesystem write events across 34 files.

`SHA256SUMS.txt` verified 33/33 entries, with SHA-256 `067ac9dffdc11a3a757cea25a33672539ab4fd6ea38e26115fae985b68d0b06a`. Apros strict with duplicate checking 0/0 (failures/warnings) across six Markdown files. `PYCACHE=0`.
