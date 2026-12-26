# W21 SOP-8 Corpus and Queue Receipt

- Date: 2026-12-21
- WIP: 19/25 open (11 IN_PROGRESS, 7 QUEUED, 1 READY); both source and compiled queue verified.
- Wave 2A, Wave 2B, Wave 2C and E1-EigenSWA-Tangent present; prior completed rows closed.
- Compiler: exit 0, stage `w21-corpus-sync-dec21`.
- `SECRET_SCRUB_RECEIPT.json`: 0 live secrets remaining; 1,168,758 redactions.
- `-I -B --verify-only`: exit 0.
- `-I -O -B --verify-only`: exit 0.
- `-I -B -W error --verify-only`: exit 0.
- All 3 verifier outputs byte-identical; 77,070 files verified.
- `sha256sum -c SHA256SUMS`: exit 0, 77,069 OK, 0 mismatches, 0 missing/unlisted drift.
- Git index coverage: 77,070 files including SHA256SUMS, 0 missing or extra.
- Commit: `8803eff00bc431e8fe3704bfb522b06f25316b8a` (Ahraz Arifuddin).
- Branch: `corpus-sync-123-dec08-harvest`; push exit 0; remote head verified.
- PR: https://github.com/Foundation-0/aletheia-corpus/pull/5 (OPEN).
- GitHub accepted the push with advisory large-file warnings for archived shards.
