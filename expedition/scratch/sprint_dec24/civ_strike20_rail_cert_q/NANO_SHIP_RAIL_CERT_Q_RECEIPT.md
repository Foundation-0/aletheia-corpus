# NANO SHIP RECEIPT: RailCert-Q to [REDACTED_SECRET:private_org_ref]

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/44 (open, base main)
- Branch: study/railcert-q-exact-rational-interlocking
- Commit: 5c6e1b3b6e00e0a582b02c83141120a5a1741861
- Path: studies/railcert-q-exact-rational-interlocking/ (13 files: 4 py, 5 certs JSON, 3 md, SHA256SUMS)
- 3-flag parity: `-I -B`, `-I -O -B`, `-I -B -W error` all exit 0, clean stderr, byte-identical logs, RESULT: ALL PASS
- Metrics: 522/522 mutants killed (all 3 pin configs), 26/26 sabotaged engines, 12/12 crippled verifiers, 128/128 cells, 15990 sampled divisions
- SHA256SUMS: regenerated, 12 entries incl. certs/* and AUDIT_ROUND2.md; `sha256sum -c` exit 0, 12/12 OK
- run_all.py change: one line, manifest() whitelists AUDIT_ROUND2.md (required so runner exit 0 with audit file present)
- apros gate: README.md, FINDINGS.md, AUDIT_ROUND2.md, PR body all PASS 0 failures / 0 warnings (--dupes --strict)
- Live PR body read-back: matches local, gate PASS 0/0, automated-posting line present once
- Forbidden-content audit: zero /home/ paths, zero internal IDs, zero vendor/CLI names, zero em-dashes in all committed files
- CI: hunt-verify `verify` check PASS in 9s (run 52093102780)
- Cleanup: /tmp/ship_rail_cert_q_def and all temp files removed
- Note: commit message uses no co-author trailer to keep vendor/CLI names out of the shipment
