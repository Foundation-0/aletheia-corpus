# Task: AUTHORIZED — Implement Full Incremental-Sync + Multiprocess Speedup (Option b) in `compile_aletheia_corpus.py`

Your diagnosis nailed the exact root cause:
- `build()` (line 2632) calls `_clean_managed_dirs()` (`shutil.rmtree()` on 11.13 GB / 84,085 files) on EVERY run, then single-threadedly re-scrubs and re-hashes all 84,085 files, and `--verify-only` re-scans all 11.13 GB 3 more times.
- Clarification on digest: `a0637356c7c7` is the git commit SHA of `aletheia-corpus`; the on-disk `SHA256SUMS` file's SHA-256 baseline is indeed `51087176ab37...` (`84,084` lines, `total_redactions=1,275,245`, `live_secrets=0`) — THAT exact on-disk baseline is our bit-identical parity target!

**FULL INCREMENTAL-SYNC + MULTIPROCESS (`build()` + `--verify-only` + `--full-verify` + `profiles/kaizen-core.md`) IS AUTHORIZED — proceed directly to implementation and benchmarking without pausing!**

## Security-First Incremental-Sync Design (Zero Weakening of Leak Prevention!)
1. **Replace Nuke-and-Rebuild (`_clean_managed_dirs`) with Exact Set-Diff Sync (when `--no-cache` / `--full-rebuild` is NOT passed):**
   - Compute the exact planned destination file set `planned_relpaths` first (using the exact same include/exclude/pinning/size/secret rules!).
   - **Delete EVERY stale file/dir/symlink** inside managed top dirs that is NOT in `planned_relpaths` (prune empty dirs too). That guarantees newly excluded files, private files, or removed sources are ALWAYS purged immediately — 100% equivalent to `_clean_managed_dirs()`!
   - Keep `--full-rebuild` / `--no-cache` flag that still runs full `_clean_managed_dirs()` + fresh scrub when explicitly requested.
2. **Cache Key & Invalidation (`$HOME/.cache/aletheia-corpus-cache/incremental_manifest_v1.sqlite`):**
   - Compute `compiler_sha256` from `compile_aletheia_corpus.py` itself (+ any external policy/rule file it loads, if any). Any edit to scrubbing/exclusion rules automatically invalidates ALL cached entries!
   - Key each file by `(dest_relpath, src_path, src_size, src_mtime_ns, compiler_sha256)`.
   - On cache HIT **ONLY IF** the existing destination file exists on disk as a regular file with matching `(dest_size, dest_mtime_ns)` AND cached `live_secrets == 0`: skip re-reading/re-scrubbing/rewriting that file, and reuse its exact cached `(dest_sha256, bytes_scanned, redaction_counts, live_secrets)` to build `SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json`, and `CORPUS_MANIFEST.json`.
   - For ANY cache MISS (new file, modified `src_mtime_ns`/`src_size`, missing/modified destination file, or changed `compiler_sha256`): run the FULL scrub + secret scan + write + SHA-256 hash, updating the SQLite cache cleanly!
3. **Multiprocess Parallelism (`ProcessPoolExecutor`, `--workers N`, default `min(8, os.cpu_count() or 4)`):**
   - Run uncached/miss file scrubbing & hashing in parallel across workers (respecting `OMP_NUM_THREADS=1`), then assemble outputs in strictly deterministic sorted order (`dest_relpath`) so outputs are 100% bit-identical regardless of `--workers`.
4. **Fast Incremental `--verify-only` + `--full-verify`:**
   - `--verify-only` (default): builds `planned_relpaths`, verifies 0 stale/unexpected managed files exist, fully re-scrubs & re-hashes ALL cache misses + deterministic 256-file full-byte spot-check, verifies `(dest_size, dest_mtime_ns)` on all cached files, and verifies resulting `SHA256SUMS` + `SECRET_SCRUB_RECEIPT.json` (`live_secrets == 0`) match disk cleanly!
   - `--full-verify`: bypasses cache and full-byte re-scrubs/re-hashes all 84K files (parallelized across `--workers N`!).
   - R4 clean: ZERO bare `assert`s, ZERO warnings under `python3 -I -B -W error`, ZERO `__pycache__`.
5. **Update `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/kaizen-core.md`:**
   - Document the fast incremental cache (`--workers auto`, default fast `--verify-only`, periodic `--full-verify`) and explicitly add the rule that `@coordinator` NEVER blocks user replies waiting on `@kaizen-core` (report user deliverables first; Kaizen syncs asynchronously).
   - **DO NOT touch `AGENTS.md`**!
6. **Verify & Benchmark End-to-End:**
   - Verify `git diff` in `publish/aletheia-corpus` shows ONLY `tools/compile_aletheia_corpus.py` changed (ZERO spurious diffs in `SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json`, or any of the 84,085 corpus files — exact `51087176ab37...` match!).
   - Benchmark:
     (a) Warm incremental `build()` timing (after cache populated — verify exact `SHA256SUMS` SHA-256 == `51087176ab37...`, `total_redactions == 1,275,245`, `live_secrets == 0`),
     (b) 3× `--verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`) timings & bit-identical stdout/manifest check,
     (c) Clean negative test: temporarily touch/modify 1 tiny dummy scratch or verify a 1-file miss triggers real re-scrubbing without touching the other 84K files (clean up any temp test file so corpus stays bit-identical!),
     (d) `agy plugin validate --strict` PASS,
     (e) Remove any `/tmp/baseline_*.txt` scratch files created during profiling.
   - Do NOT `git push` `aletheia-corpus`.
7. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/KAIZEN_SPEEDUP_RECEIPT.md` (`<= 30 lines`) with exact before/after timings, bit-identical `SHA256SUMS` + `SECRET_SCRUB_RECEIPT.json` parity proof, 3× `-I` flags proof, modified files + SHAs, and `agy plugin validate --strict` verdict.
