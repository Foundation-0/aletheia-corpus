# Kaizen Hybrid A+B Receipt (LPI-315, 2026-12-24)
**Verdict:** built, wired, verified. Open: `kaizen-core.md` pointer; corpus compile + `--push` not run on the real corpus.

| File (under `aletheia-research/`) | Change | SHA-256 (first 16) |
|---|---|---|
| `scripts/kaizen_mechanical_sync.py` | reworked draft | `2876092d03b56a7e` |
| `profiles/kaizen-ephemeral.md` | created | `6d4d4c3fb44625e6` |
| `scripts/reanchor_receipt.py` | +2 lines of output | `5fb5bd6191b70979` |
| `scripts/post_compaction_reanchor.py` | +coordinator-only directive | `1960a608cebcc662` |
| `scripts/worker_profile_loader.py`, `profiles/README.md` | register new role | `d66fc9cd93cb645c`, `55b7d2e811e78b07` |

**3-flag runs** (`--skip-corpus --delta-manifest-out /tmp/test_kaizen_delta.json`, 0 asserts, 0 B stderr, valid JSON, file deleted):
`-I -B` rc=0 9.8s (incl. 4.5s WebIdx/RAG rebuild) | `-I -O -B` rc=0 5.3s | `-I -B -W error` rc=0 7.1s. `--self-test` passes in all 3.
**Draft defects fixed:** self-test failed; scan stopped at 20,000 entries (missed recent scratch work); `--push` ignored failed verify / live secrets;
`--dry-run` wrote files; board kept oldest 40 messages; watermark could point at an unwritten manifest or undo a concurrent scanner advance.
**Push gates** (sandbox repo, stub compiler, 8/8): held on live secrets, failed verify, `main`, or uncommitted `tools/` edits.
**Watermark:** all existing fields intact after merge. Test cursor rolled back, so the first real sync covers 2026-12-15 onward (~39,950 files, newest 400 listed).
**`reanchor_receipt.py`:** rc=0, 16 lines, 1,307 B:
`kaizen_delta: new_files=39954 since=2026-12-15T21:34:47Z`
**`agy plugin validate --strict`:** `✔ Validation passed`, rc=0. `rules/AGENTS.md` untouched at 23,994 B.
**Plugin tests:** 8 of 9 test files pass. `test_breakthrough_autopeel.py` 19/20: `test_surprise_baseline` uses a 2026-12-19 fixture now outside
the 72h lookback; script and test unchanged since 12-18, not touched here.

**Not done**
- `profiles/kaizen-core.md` untouched (`4f8473af11a5ea4f`): the speedup job that owns it was still running. It still tells workers to persist.
- No real corpus compile or push: that same job is editing the compiler. The post-compaction command omits `--push` on purpose.
- Rollback copies: `~/.cache/aletheia-kaizen/backups/lpi315-hybrid-ab/`
