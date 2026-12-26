# Tracker and corpus sync receipt

- Foundation tracker: https://github.com/Foundation-0/f0/issues/82#issuecomment-8092217121
- Silicon tracker: https://github.com/siliconcordat/.github/issues/7#issuecomment-8092217123
- `verify_apros_gate.py --dupes`: each draft 0 failures, 0 warnings; posted text read back and matched.
- Corpus branch: `corpus/sync-2026-12-24-clean`, clean and equal to remote head `0476dac65b00c25001fd483f5b3a863a0c95960f`.
- Existing PR: https://github.com/Foundation-0/aletheia-corpus/pull/6; branch is 6 commits ahead of main and 0 behind.
- Snapshot verification: three isolated `--verify-only` modes passed; `sha256sum -c --quiet SHA256SUMS` passed; receipt reports 0 live secrets.
- Status: existing snapshot verified and already pushed. No fresh compilation, commit, or push; newer source changes have not been synced.
