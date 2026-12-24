# W14-B2 ledger and corpus sync receipt (2026-12-20)

- `cartography/PI_IDEAS_LEDGER.md` SHA-256: `0807d544b12e84e20451559937119e88378f1a2253a201da96584cecc4315cbe`
- `cartography/EXPERIMENTATION_QUEUE.md` SHA-256: `bbec0e7c866fd8beec4ae0501ddbeb21982870be29406533331b2ac6293dd895`
- `cartography/UPSTREAM_PR_QUEUE.md` SHA-256: `58da32ebc2e52809b8e422450d3eeccff95ebbb57055c5ab5a194302128e1515`
- `cartography/frontier_portals.md` SHA-256: `06d7b51cc585a7afc7a1f7d46cc0b5eab001ea9b07231c9c59334df1a114a3e5`
- `verification/AUDIT_LOG.md` SHA-256: `5169c26a21d373c33320acdbee1c05d7db470b1db1eaec8760e0b4c57e9a7bc0`
- WIP: 25/25 active table rows (`QUEUED`, `IN_PROGRESS`, `READY`); waitlisted rows excluded.
- Weft W13-C5: 331/331 dispositioned, 0 pending, HOLD / CONDITIONAL ONLY; #275 synthetic upgrade and #242 merged synthetic CG require real-model evidence.
- `aletheia audit-check --safety-scan`: PASS on five extracted W14-B sections and edited PI/queue rows; whole-file historical findings remain in PI, portals and audit log.
- Canonical compiler: PASS in `[REDACTED_SECRET:unix_home_path]/w14b2-corpus-stage`, `--include-torus --stage-label w14b2`; 72,528 files, 7,340,480,184 bytes.
- `--verify-only`: PASS in `-I -B`, `-I -O -B`, `-I -B -W error`; outputs byte-identical SHA-256 `cb80d4b2834717e99dc22fc4842cd9ff4af6c28a48573d79f062c33fd14a777f`.
- `sha256sum -c SHA256SUMS`: PASS, 72,527 entries; SHA256SUMS SHA-256 `dd02a19ad4fdcc1a5bea05f6b867d39f839235a5d5283e96186539acd629c211`.
- Scrub receipt: PASS, 0 live secrets; SHA-256 `d62010f2636751b72a0886b094a2abe04e8dedccde7a99c826245973c1199507`. Receipt has no conflict-count field; checkout has 0 unmerged Git entries.
- Git index: all 72,528 stage files present, blob contents match stage; original checkout clean.
- Local branch `corpus-w14b2-ledger-sync`, commit `827e6cc17eee533223a124a334fd3144df7eb99c` (Ahraz Arifuddin as author and committer).
- Push NOT attempted: branch diverges from fetched `origin/main` (`1e85ffe7160fe763abe102ed4db64afbe9da883e`), 83 ahead / 9 behind; no force-push.
- Prior incomplete stages `[REDACTED_SECRET:unix_home_path]/w14b-corpus-stage` and `/tmp/w14b-corpus-stage` preserved.
