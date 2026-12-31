# SOP-8 Corpus Sync Receipt — 2026-12-31

- Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`
- Commit SHA: `ed1ae0527a35c8edc56dbf3d57ec3dedd896aa3b`
- Branch: `corpus/sync-2026-12-24-clean` (pushed; local HEAD == remote SHA, 0 conflicts, no force-push)
- PR: none needed — direct push to clean branch succeeded
- `git status --short`: clean
- `sha256sum -c SHA256SUMS`: RC=0, 276,964/276,964 files OK (100%)
- `3x -I --verify-only` (via kaizen_mechanical_sync.py): verify=3/3 PASS
- Corpus compile: OK (t=74s)
- `SECRET_SCRUB_RECEIPT.json`: `post_scrub_verification.live_secrets_remaining = 0` (276,959 files scanned, 2,658,312 redactions)
- Sync script exit RC=1 due to unrelated non-corpus items: webidx rebuild FAIL(rc=2), manifest 56/64 files listed, dirty repo `aletheia-s168-velocity-engine` — corpus tasks all OK
