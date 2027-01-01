# Ship receipt: math0 swarm34 comparator wave 5

PR: https://github.com/Foundation-0/math0/pull/603
Branch: `studies/comparator-wave5-crouzeix-permutation-trace` from `main`.
Commit: `152444c` (8 files, 2523 insertions).

`verify_comparator_wave5.py` patched: `sources()` skips gracefully when
`refs/` is absent; all math and mutation checks still run standalone.
Independent verifier needed no patch. One A4 failure fixed in
FULL_SOLVES.md. Zero em dashes, /home/ paths, campaign IDs, model/vendor
names (except retained `openai/math`).

Both verifiers: RC=0, byte-identical stdout, 0 B stderr, PYCACHE=0 across
`-I -B`, `-I -O -B`, `-I -B -W error`. SHA256SUMS.txt (7 files) PASS 100%.

Apros gate `--dupes --strict`: 0 failures on all 5 .md files (67 A8
warn-only paragraph-length warnings inherent to dense math). PR body 0/0
locally and live. Cleanup: `/tmp/ship_math0_swarm34` removed.
