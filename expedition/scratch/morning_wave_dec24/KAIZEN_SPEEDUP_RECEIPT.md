# Kaizen speedup receipt: incremental + multiprocess `compile_aletheia_corpus.py` (2026-12-24)

**Result: DONE, with one expected follow-up.** The live repo's `--verify-only` returns `SHA256_MISMATCH` on `tools/compile_aletheia_corpus.py` until the next build, because `SHA256SUMS` pins the compiler's own hash and was left at the baseline as instructed. Not committed, not pushed.

| Step (84,085 files, 11.14 GB, 8 workers) | Before | After |
| --- | ---: | ---: |
| Build, nothing changed | 1,010 s (16m50s, frozen snapshot, other jobs running) | **10.8 s** (84,242 hits, 0 misses) |
| Build, 1 new file | same | **10.6 s** (1 miss) |
| Build, cold cache | same | 143 s and 171 s (other jobs running) |
| `--verify-only`, `-I -B` / `-I -O -B` / `-I -B -W error` | 213 s / 208 s / not measured | **1.99 / 1.93 / 1.95 s** (3.0 to 3.8 s under load) |
| `--full-verify` (every byte) | 213 s | 47 s idle, 68 s under load |

## Parity
- **Live baseline:** run from staging before install, `--full-verify` and all 3 fast modes passed against `SHA256SUMS` `51087176ab37...`, redactions 1,275,245, live secrets 0. All 4 stdouts identical (`f671e659c679...`).
- **Old vs new build:** a live rebuild cannot give `51087176...` (sources have moved since 07:02 and the compiler hash is in the file), so both compilers built the same frozen source snapshot. All 84,117 compiled/static files, `SHA256SUMS` (`6777e7067759...`), `SECRET_SCRUB_RECEIPT.json` (`326ac32339e1...`), `CORPUS_MANIFEST.json` and `README.md` are byte-identical. Snapshot redactions: 1,280,915; live secrets 0.
- **Live `git diff`:** only `tools/compile_aletheia_corpus.py`. `SHA256SUMS` `51087176ab37...` and scrub receipt `5bc6e2f93484...` unchanged.

## Leak-prevention checks
- One-file test on the snapshot: a planted fake token was redacted, only that file and the 4 root files were rewritten, and removing the source purged it and restored the exact prior `SHA256SUMS`.
- Synthetic suite, all pass, each build compared with the old compiler: same-size edit with restored mtime, tampered output, removed sources, planted symlink/hardlink/key/stray dir, file/dir swaps, corrupt cache, failed build cannot verify.
- Stricter than the brief: cache also keys on ctime, file mode, home path and Python version. Fast verify trusts earlier recorded scans for unchanged files, so keep running `--full-verify`.
- `--self-test` identical to old in all 3 modes; 0 bare asserts, 0 warnings, 0 `__pycache__`.

## Files
- `tools/compile_aletheia_corpus.py`: `7b794e5dac63...` -> `4611cccf682bae77cdb61482e19a217546e6c0368d3a4bffaf8eda6a8eabc8ca`
- `profiles/kaizen-core.md`: `7d76ff6214b9058b072d10c407b11bcac2771b53e2add560e6dfc0bea859e871`; `AGENTS.md` untouched. `agy plugin validate --strict`: PASS (rc 0).
- **Needs a fix elsewhere:** `kaizen_mechanical_sync.py:691` builds without `--include-torus`, which would drop `torus-knot-analysis/` tracks and change the stage label. Not edited (another worker owns it).
