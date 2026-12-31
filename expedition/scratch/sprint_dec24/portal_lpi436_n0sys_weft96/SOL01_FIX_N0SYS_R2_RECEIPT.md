# n0sys Phase 0 and Phase 1 audit receipt

Findings covered: P0 8/8, P1 18/18, P2 5/5.

| Finding and source | Finding and source |
|---|---|
| P0-01 `n0sys/adjudicate.py:323`, `n0sys/verify_phase1.py:1626` | P0-02 `n0sys/adjudicate.py:305`, `n0sys/verify_phase1.py:1656` |
| P0-03 `n0sys/graph.py:340`, `n0sys/verify_phase1.py:1682` | P0-04 `n0sys/verge_adapter.py:739`, `n0sys/verify_phase1.py:1711` |
| P0-05 `n0sys/adjudicate.py:279`, `n0sys/verify_phase1.py:1733` | P0-06 `n0sys/graph.py:136`, `n0sys/verify_phase1.py:1760` |
| P0-07 `n0sys/run_r4.py:784`, `n0sys/verify_phase1.py:1780` | P0-08 `n0sys/mutation_support.py:12`, `n0sys/mutate_phase0.py:167`, `n0sys/mutate_phase1.py:141`, `n0sys/verify_phase1.py:1818` |
| P1-01 `n0sys/graph.py:268` | P1-02 `n0sys/graph.py:497`, `n0sys/adjudicate.py:234` |
| P1-03 `n0sys/graph.py:398`, `n0sys/adjudicate.py:305`, `n0sys/adjudicate.py:363` | P1-04 `n0sys/graph.py:162`, `n0sys/graph.py:149` |
| P1-05 `n0sys/schema.py:109`, `n0sys/graph.py:777` | P1-06 `n0sys/adjudicate.py:428`, `n0sys/verify_phase0.py:3070` |
| P1-07 `n0sys/runner.py:241`, `n0sys/runner.py:474` | P1-08 `fixtures/benchmark.py:22`, `n0sys/verify_phase0.py:1478` |
| P1-09 `n0sys/verify_phase0.py:509`, `n0sys/verify_phase0.py:3462` | P1-10 `n0sys/verify_phase1.py:1147`, `n0sys/independent_checks.py:845` |
| P1-11 `n0sys/verify_phase1.py:1390`, `n0sys/independent_checks.py:1196` | P1-12 `n0sys/verify_phase1.py:480`, `n0sys/verify_phase1.py:1510` |
| P1-13 `n0sys/verify_phase1.py:535`, `PHASE1_REPORT.md:74` | P1-14 `n0sys/independent_checks.py:205`, `n0sys/independent_checks.py:475` |
| P1-15 `n0sys/mutation_support.py:37`, `n0sys/verify_phase1.py:2158` | P1-16 `n0sys/verify_phase1.py:2375`, `n0sys/independent_checks.py:1379` |
| P1-17 `n0sys/run_r4.py:211`, `n0sys/run_r4.py:615`, `n0sys/run_r4.py:812` | P1-18 `n0sys/run_r4.py:583`, `n0sys/verify_phase1.py:1570` |
| P2-01 `PHASE1_REPORT.md:41` | P2-02 `PHASE1_REPORT.md:6` |
| P2-03 `INTERFACE_CONTRACT.md:271`, `docs/PHASE0_SCHEMA.md:136` | P2-04 `n0sys/run_r4.py:333`, `n0sys/run_r4.py:607` |
| P2-05 `fixtures/known_answers.py:291` |  |

- Checks passed: Phase 0 66/66, Phase 1 53/53, independent 28/28.
- Mutation kills: Phase 0 85/85 (8 semantic, 77 assertion sensitivity). Phase 1 55/55 (20 semantic, 35 assertion sensitivity).
- Both injected RuntimeError controls classified as crashes. R4 write and all three checks exited 0.

- Three-mode R4 stdout SHA-256 `2bd1dffb464226d062c273153c570f64eff60e51c2a3e6ea6117ad03bce9d91b`. All three stderr streams were empty.
- SHA256SUMS.txt verified 32/32 entries. SHA-256 `9c5914bf0aff2c9aa588a0effe91a9740e56564e6c6cbcece940463fd27138f8`.
- Apros 0/0 across all six bundle Markdown files. `PYCACHE=0`.
