# SOP-8 morning corpus sync receipt

- Verified 2026-12-25T13:28:05Z. CPU only, with CUDA hidden.
- `wave2_prep/SHA256SUMS` passed 43/43 checks. 0 unlisted files, 0 bytecode cache directories, 0 weight files.
- Updated `verification/AUDIT_LOG.md` SHA-256 is `9ea031e8025328983ea800720f93fd8fe86496fcbfd8273437731af53636c39c`. The corpus copy contains the wrap-up entry.
- `Foundation-0/aletheia-corpus` commit `1e3ee3dae404cbc542b5aca7c2bc6ffe1c453722` pushed to `origin/corpus/sync-2026-12-24-clean`. The live remote head matches and the checkout is clean. [PR #6](https://github.com/Foundation-0/aletheia-corpus/pull/6) is open and mergeable with 0 conflicts.
- Corpus `SHA256SUMS` digest is `0c3579b4cb6d80251e5e1a76770657d1c0d92048777cdb79e29c7280e5a85d55`. Direct `sha256sum -c SHA256SUMS` passed 88,744/88,744.
- Compiler `--verify-only` passed 3/3 in isolated modes `-I -B`, `-I -O -B`, and `-I -B -W error`.
- `SECRET_SCRUB_RECEIPT.json` records `passed=true` and `live_secrets_remaining=0`.
