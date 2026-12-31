# Fix Receipt: Butson Non-Abelian Group Cores BH(15,12) / BH(17,12), Round R1

Verdict AUDIT_OPUS114_BUTSON_NONABELIAN_R1 (P0:0, P1:0, P2:12): all 12 P2 findings closed; bundle resealed and replayed.

P2 status, items 1-4: (1) twisted non-abelian control N=9, K=C4, h=2 in both engines; (2) unpinned N=7 brute-force control in both engines; (3) hit printed before census rejection; (4) search-scope mutants reach |K|=7,8 and group classification, with rejection reasons checked.

P2 status, items 5-8: (5) partial modes print PROBE-PASS, not bare PASS; (6) twelve exception classes scored, oversized-integer certificate exits CERT-REJECT; (7) per-child process groups with killpg, no orphaned grandchild; (8) mutator exit codes match README (10/11/12/13, harness crash 1).

P2 status, items 9-12: (9) scanner rejects format_map and computed-string % formats; (10) prose states twelfth-root entries, untouched general existence, both group cases, and the title names the alphabet; (11) product form c_uv and transposition validity stated; (12) platform stated (Python 3.14 on Linux, scanner needs 3.10+, /dev/shm Linux-specific).

Seal testing caught the "first three lags" mutant passing as a no-op (C8 lag 4 is redundant given the sum and other lags); it was replaced with "first two lags", verified killing both engines. Harness timeouts were raised to fit the enlarged suite (bundle child 900s, outer 1800s, mutator child 600s).

Verification:
- apros --dupes --strict on README.md and MANUSCRIPT.md: exit 0, 0 failure(s), 0 warning(s).
- --seal exit 0; sha256sum -c SHA256SUMS.txt: 8/8 OK; exactly 9 files; PYCACHE=0.

- 3-mode parity (-I -B, -I -O -B, -I -B -W error) plus 0444/0555 read-only copy replay: all exit 0 with 0B stderr and byte-identical stdout, shared SHA-256 12a984599d50604f78d8730bd046d2d142ebfb46e195033cb21ae962bf4567cc; RO copy chmod -R u+w and deleted afterward.

- BUNDLE_RECEIPT.json: math_mutations=40 (20 per engine), certificate_tampers=34 (17 per engine), crash_controls=48, crash_as_kill=0, scoring_self_check=2 per engine; cases=5, triples=148, groups {6:2, 14:2, 16:14}, witness_entries=49; wall times: elapsed 62.0s, engines 11.4-11.7s, mutations 46.1-46.3s per mode.
