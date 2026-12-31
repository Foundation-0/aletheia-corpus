# n0sys Phase 1 R4 audit fix receipt

| Finding | Fix and evidence |
|---|---|
| P1-1 | Withdrawal follows attacker and counter-attacker proof closure. Both counterexamples have explicit witnesses. `n0sys/adjudicate.py:254`, `n0sys/independent_checks.py:514`, `n0sys/verify_phase1.py:2233` |
| P1-2 | Refutations follow canonical claim identity across records. Retractions stay record-specific. `n0sys/adjudicate.py:233`, `n0sys/independent_checks.py:501`, `n0sys/verify_phase1.py:2275` |
| P1-3 | A node certificate must match its typed claim and statement before adapter approval. The runner rejects the unrelated certificate for `1=0`. `n0sys/runner.py:162`, `n0sys/verge_adapter.py:524`, `n0sys/verify_phase0.py:3173` |
| P1-4 | Writes validate record types and prepare return copies before append. Rejected writes preserve sequence and readability. `n0sys/graph.py:268`, `n0sys/graph.py:497`, `n0sys/verify_phase1.py:2345` |
| P1-5 | Standalone support abstains and incompatible premises retain their status. Parity compares four two-node graphs, proof edges and promotions. `n0sys/independent_checks.py:538`, `n0sys/verify_phase1.py:1879` |
| P1-6 | Coverage uses named implementation kills. Mutants exercise the new guards, original assumptions, interval witnesses, ray, LDL, pivots and budgets. `n0sys/verification_receipts.py:94`, `n0sys/verify_phase0.py:4124`, `n0sys/verify_phase1.py:2990` |
| P2-1 | The contract marks subject labels and extra payload fields as unverified metadata. `INTERFACE_CONTRACT.md:26` |
| P2-2 | Inapplicable attacks appear in diagnostic reasons. `n0sys/adjudicate.py:247` |
| P2-3 | Edge replay and query closure follow the documented reference sets. `n0sys/graph.py:198`, `INTERFACE_CONTRACT.md:302` |
| P2-4 | Retrieval exceptions get an error marker. `n0sys/runner.py:222` |
| P2-5 | Witness attributes are read-only and wire copies are detached. `n0sys/adjudicate.py:83` |
| P2-6 | Depth limits and pre-append copies guard writes. Snapshot recursion fails cleanly. `n0sys/schema.py:67`, `n0sys/graph.py:136`, `n0sys/verify_phase1.py:2345` |
| P2-7 | Runtime lint catches shell and dynamic execution calls and imports. `n0sys/run_r4.py:256`, `n0sys/verify_phase1.py:2412` |
| P2-8 | Child timeouts and UTF-8 decoding failures produce diagnostics. `n0sys/run_r4.py:233`, `n0sys/run_r4.py:634` |
| P2-9 | Lint and cleanliness detect absolute user paths on POSIX and Windows. `n0sys/run_r4.py:92`, `n0sys/run_r4.py:363` |
| P2-10 | Report details come from parsed scores and counts. `n0sys/independent_checks.py:790`, `n0sys/independent_checks.py:821`, `n0sys/independent_checks.py:1268` |
| P2-11 | Mutation documentation describes verifier edits and implementation patches. `n0sys/mutate_phase0.py:3`, `n0sys/mutate_phase1.py:3`, `n0sys/verify_phase0.py:3577` |
| P2-12 | The report gives measured campaign totals. `PHASE1_REPORT.md:156` |
| P2-13 | Fixture and check labels describe the behaviours they test. `fixtures/F3_misleading_vocabulary.json:1`, `n0sys/verify_phase0.py:2545`, `n0sys/verify_phase0.py:2892` |
| P2-14 | The documented minimum is Python 3.11. `README.md:20`, `INTERFACE_CONTRACT.md:3` |
| Counts | Checks passed 67 Phase 0, 62 Phase 1 and 27 independent, 156 total. Mutants killed 112 in Phase 0 and 89 in Phase 1, 201 total. Phase 0 and Phase 1 implementation kills were 31 and 59, covering 14/67 and 32/62 checks. Zero survivors, misattributions, crashes or crash-as-kill. |
| Seal | R4 write and all three check modes exited 0. Check stdout SHA-256 `4719f170410ebde94fa5cf7978340577b37802c15b8bb8f55aaf56a39e2c09e2` matched in all modes with empty stderr and identical inventories, mtimes and digests. The unprivileged 0444/0555 copy passed and was removed. `SHA256SUMS.txt` 33/33 OK, SHA-256 `24fda40c76956d547ac0dc2d5a42568442639abcbb03bf4f781467f8088b8db4`. Apros 0/0. PYCACHE=0. |
