# SHIP RECEIPT — OPUS-68C (`J_3(O)` G_9 supremum) -> Foundation-0/math0#528

Timestamp: 2026-12-31T06:35Z. Delta audit: `AUDIT_OPUS68C_DELTA_VERDICT.md` (`30491a87ceeb`), `PASS_WITH_FIXES | P0:0 | P1:0 | P2:3`.

## Live ship
- PR: https://github.com/Foundation-0/math0/pull/528 (OPEN)
- Branch: `study/j3o-g9-supremum`
- Commit: `b756cffa77e52f71cc31354c9e93e4b8b00f1d0b` (author `shahid arifuddin <shahid@askaconsult.com>`, zero trailers: public-ship hygiene keeps vendor/CLI names out of public git history)
- Path: `studies/j3o-g9-supremum/` (7 files: `MANUSCRIPT.md`, `README.md`, `verify_j3o_g9_supremum.py`, `mutate_j3o_g9_supremum.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`)
- #54 comment: https://github.com/Foundation-0/math0/issues/54#issuecomment-8246522119

## CI (3/3 GREEN)
| Check | Result | Elapsed |
|---|---|---|
| CodeQL | pass | 2s |
| Analyze (actions) | pass | 44s |
| Analyze (python) | pass | 3m50s |

## P2 fixes (all 3 confirmed)
- P2-A: `verify_j3o_g9_supremum.py:613` note now `|e m-conj(e) p| form equals 4 e^T adj(S1) e`, matching the polynomial at lines 608-612 and `MANUSCRIPT.md:91,115`; S-group replay prints the corrected note and passes.
- P2-B: mutation case 90 (`K.N_derivative_vanishes_at_both_witnesses`) now mutates `80/81 -> 80/82` (case 79 keeps `79/81`). Programmatic check: 107 cases, every old text occurs exactly once, 107 distinct mutated sources, baseline distinct from all. Full harness: mutants 107, killed 107, survivors 0, misattributed 0, baselines 11, cli 5, problems 0.
- P2-C: clean public `README.md` (apros 0/0) replaces the internal report; `run_r4.py` receipt now pins `README.md`; `MANUSCRIPT.md:288` states the strict local maximum explicitly on the normalized spheres `{tr X = 0, tr X² = 2}`; zero `REPORT.md` references remain; `SHA256SUMS.txt` covers all 6 files.

## Verification runs
- Staged: `run_r4.py --write` RC=0 (R4 PASS), then `--check` RC=0 (R4 PASS; verify 84/84 checks, 2875 items, failed 0; mutate 107/107 killed; 3 modes byte-identical, empty stderr). `sha256sum -c SHA256SUMS.txt` 6/6 OK, RC=0. 0 `__pycache__`/`.pyc`.
- Fresh shallow clone (deleted after): HEAD `b756cffa77e52f71cc31354c9e93e4b8b00f1d0b` match; `sha256sum -c SHA256SUMS.txt` 6/6 OK; `run_r4.py --check` RC=0 (R4 PASS, same counts); 0 `__pycache__`.

## SHA256SUMS.txt (6/6 OK)
- `MANUSCRIPT.md` 2bd060b0906b141ebb37da2dcee564aa56c391d27f58f15ba74db7ccd306b1c6
- `README.md` 713235bbf383d3f670c1f0a2e87bac3a18c9cef72bd0fc2ebd78afa6a17c3607
- `verify_j3o_g9_supremum.py` e64e83f29c4b549dc0b7ddbade2773e551d0287f92b381d7476661ebaecb8881
- `mutate_j3o_g9_supremum.py` bd3c8cd2c424dc30029e54c894e158c4c1d5f0a55b000e6351757f347e53b3f1
- `run_r4.py` 9f792a068701f03e874a911ccd04b6e002103cd3b3e425952ff4551f151368f9
- `R4_RECEIPT.json` 0bb7d236096ceae6aa092fd5353e158fe2b8c759ab85b733d0ee8a4b9ed3707c

## Gates
- apros gate `--dupes --strict`: staged `README.md` 0/0, staged PR body 0/0, staged #54 comment 0/0; live PR body 0/0, live #54 comment 0/0 (all `0 failure(s), 0 warning(s)`, rc=0).
- Leak scan 0 hits (staged tree + PR body + #54 comment, and both live texts): no `/home/` or `/Users/` paths, no internal IDs, no model/vendor/CLI names, no `__pycache__`/`.pyc`, no em dashes, no `@`-mentions.
- `aletheia diagnose`: status=HEALTHY, health_score 100.0, alert_count 0, warning_count 0, 12/12 anti-cave patterns CLEAR.

## Canon updates (post-edit SHA-256)
- `cartography/UPSTREAM_PR_QUEUE.md` 0053aa0694e74710f7d50603ed162b348f9627362c0f5b62770993415d5ff3f6 (section P row added)
- `cartography/PI_IDEAS_LEDGER.md` 9448b32ce0877c564704b5f50ee0f8bd325921540fdd9366b962139dd55bdadb (LPI-437 progress line)
- `verification/AUDIT_LOG.md` c3ed6347d10cdad5d837212387c73e51a812387e6a6d7825e76178d34fd87892 (entry `AUDIT-OPUS68C-SHIP-20261231`)
- `cartography/EXPERIMENTATION_QUEUE.md` c058147e0694d2daa09e30284228f5a4d61f9f5212ec05905528d1b9b91e8f63 (row `EXP-DEC31-OPUS68-J3O-G9-SUPREMUM` -> `DONE / SHIPPED`; open rows 6 -> 5, cap `<= 25` respected)

## Cleanup
- `STAGING_OPUS68_DELETED_OK`: both staging directories (`pr_stage/opus68_math0`, `pr_stage/opus68_math0_fresh`) verified absent.
