# STATUS: SYNCED

- Repo: [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus
- Branch: corpus/sync-2026-12-24-clean
- Pushed commit: f9d05208a92c04be02c652d9bcaf96bb88a1f95b
- Author: shahid arifuddin <shahid@askaconsult.com> (no Co-Authored-By)
- Compiler diff: excludes *.act, *.act.part*, .bin shards, and work/activations/ in both fresh scan and carry_forward; py_compile normal/-O/-W error all rc=0
- .act count (incl. *.act.part*): 0
- SECRET_SCRUB_RECEIPT.json live_secrets_remaining: 0 (post_scrub_verification.passed=true)
- 3x --verify-only: PASS (all rc=0, valid=true, live_secrets_remaining=0)
- SHA256SUMS: 155746 entries; sha256sum -c --quiet rc=0
- git status --short: clean; remote HEAD matches local HEAD
