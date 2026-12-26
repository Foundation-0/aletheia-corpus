# RECEIPT: SOP-26 silent-fallback audit for ext_worker_run.py (STAGED, live file not modified)
- base (live) ext_worker_run.py: 4a01ce6ca6f0169b3dbfaf9ae0b21b8df83c1fefad8634354dc751b1067d0888
- staged ext_worker_run.py: 512bc78256e6bdfe95256c741fb08a42ee152637b1992f135a1cd88802177c22
- ext_worker_run_fallback.patch: 6ca0bcc4dcf92e028195934bcd66b6094428f74912177037f75dce2f97d4bb24
- test_fallback_audit.py: d9a62e34b7b0573d48db9d8ec6296dc184e80050a11a7b90e101cbda8c2dcc18
- R4 tests: 22/22 in each of -I -B, -I -O -B, -I -B -W error; rc=0/0/0; stdout sha256 fd54379c789bfb5a33bd1372dc3c443657bad19a293e619d68f3fb4c9d3253d6 in all 3
- Existing plugin suites on a patched mirror: 82/82 (context_hygiene 69, dynamic_ext_cli_pool 9, ext_worker_pgroup 4), same as unpatched
- Mutation check: 15/15 single-edit mutants killed. Replay of 34 real claude logs: 4 flagged (M3, M4 on Opus 5.6 and Sonnet 5.6), 30 pure
- Hygiene: 0 bare asserts, 0 en/em dashes in all 4 files
- Apply: patch -d ~/.gemini/config/plugins/aletheia-research -p1 < ext_worker_run_fallback.patch
## Behavior beyond the spec
- UNVERIFIED row (not pure) when only Haiku helpers or "<synthetic>" client messages were logged; rc is unchanged.
- "<synthetic>" never counts as a fallback. Aliases such as "opus" resolve through the init event (fixture-tested only).
- Counts are stream events, not API turns; "claude-" is dropped inside counts= to fit the 160-column row.
## Limits
- A subagent deliberately run on another non-Haiku model is flagged as a fallback, per the spec.
- Not run against a live claude process; end-to-end tests use a fake claude executable.
