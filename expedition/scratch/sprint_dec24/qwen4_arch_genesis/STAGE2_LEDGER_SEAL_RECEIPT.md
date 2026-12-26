# FC-Net v2 Stage-2 ledger seal receipt

- 2026-12-26: `AUDIT_LOG.md` appended with the Law-4 record; `LPI-370` remains `ALIVE` with the Stage-3 pivot.
- RTX 3080 Stage 2: `OVERALL=FAIL` on seeds 370/371; historical run `stage2-20261226T145615Z-131598-6509`.
- Queue: Stage-2 closed record added; Stage-3 queued. No Stage-2 active row existed at seal time, so this was not a literal row replacement.
- Open table rows `18 -> 19`; with the existing LPI-347 reserved program slot, WIP `19 -> 20/25`. The old `25/25` header was stale.
- Appended snippet SHA-256 `33f461339f9942860ba312810e9d067e0f1b3fec6c923f26671cbbde3b3f2348`; raw host home paths `0`.
- Temp-copy `aletheia audit-check --safety-scan --safety-max-file-bytes 33554432`: PASS, `leak_count=0`, `safety_findings_count=0`; host-hygiene scan also PASS.
- Verdict SHA-256 `de67db07f80d54ac01d7dd04782bf5cef32101dd80df933809a5128aab891924` matches the eight-entry manifest; the other seven files were not read or rehashed. The `8/8 OK` record is supplied historical evidence.
- This seal: GPU jobs `0`, Claude calls `0`, `lake build` `0`, `git push` `0`.
