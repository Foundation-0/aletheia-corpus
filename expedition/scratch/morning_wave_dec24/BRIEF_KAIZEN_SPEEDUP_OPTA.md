# Task: SOP-26 Option A — Speed Up `compile_aletheia_corpus.py` (4,104 lines: 28 min -> <20s)

The PI flagged that `@kaizen-core` took ~28 minutes on Cycle 135 because `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py` single-threadedly re-reads, regex-scrubs, and re-hashes all `84,085` files (`11.136 GB`) FOUR times (1 real compile + 3 `--verify-only` passes) even when only ~100 files changed.

## Fast Surgical Navigation (DO NOT read all 4,104 lines linearly!)
Use `rg -n "def |verify_only|SHA256SUMS|SECRET_SCRUB|redaction|sha256|main\("` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py` first to jump straight to:
- source-file walking / staging / scrubbing loop,
- SHA256SUMS & `SECRET_SCRUB_RECEIPT.json` generation,
- `--verify-only` execution path.

## Required Option A Implementation (100% Bit-Identical & Zero-Secret Safe!)
1. **Incremental Content/Stat Cache (outside git repo):**
   - Store a clean SQLite (or JSON) cache at `$HOME/.cache/aletheia-corpus-cache/incremental_manifest_v1.sqlite` (overrideable via `--cache-path`, bypassable via `--no-cache` / `--full-verify`).
   - Key cache entries by `(src_path, src_size, src_mtime_ns, compiler_sha256)` — computing `compiler_sha256` from the `compile_aletheia_corpus.py` file itself so any rule/regex change automatically invalidates the cache!
   - On a cache HIT where the destination file in the corpus already exists and matches `(dest_size, dest_mtime_ns)` (or `dest_size` + cached `dest_sha256` verified on `--full-verify`), skip re-reading, re-scrubbing, and re-hashing the unchanged source & destination bytes, while restoring the EXACT cached `(dest_sha256, redaction_counts, secret_hits, byte_size, metadata)` so `SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json`, and all counts are **100% BIT-IDENTICAL**!
2. **Multiprocess Parallel Scrubbing/Hashing (`ProcessPoolExecutor`):**
   - Parallelize uncached/changed files across `min(8, os.cpu_count() or 4)` workers (`--workers N`, default auto; `--workers 1` for serial debug), sorting results deterministically by canonical relative path so output ordering is 100% bit-identical across runs and Python flags (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. **Fast Incremental `--verify-only` + `--full-verify`:**
   - Default `--verify-only` checks: (a) all changed/added/deleted files since cache, (b) stat+size integrity of all 84K destination files + `SHA256SUMS` presence, and (c) deterministic seeded full-byte re-hash spot-check (e.g., 256 files) — running in **<10 seconds** per flag mode!
   - Add `--full-verify` flag to run the full cold 84K-file re-hash + re-scrub when desired (e.g., daily audit).
   - Maintain R4 hygiene: ZERO bare `assert`s, zero warnings under `python3 -I -B -W error`, zero `__pycache__`.
4. **Update Kaizen Profile (Non-Blocking Reporting):**
   - Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/kaizen-core.md` and update its corpus-sync step to note the fast incremental cache + `--full-verify` option, AND explicitly add the standing rule that `@coordinator` NEVER blocks user-facing replies waiting on `@kaizen-core` (report deliverables first, run Kaizen asynchronously).
   - **DO NOT touch `AGENTS.md`** (already at 23,994 B of <24,000 B!).
5. **Rigorous Verification & Benchmark:**
   - Save the current `SHA256SUMS` hash and `SECRET_SCRUB_RECEIPT.json` summary from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` BEFORE testing.
   - Run warm cache population + verify that running all 3 flag modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `--verify-only` produces **bit-identical** outputs (`0` secrets, `0` warnings, matching `SHA256SUMS` digest vs `a0637356c7c7`), and record exact wall-clock timings (`before: ~28 min` vs `after: Xs`)!
   - Run `agy plugin validate --strict` and verify `PASS`.
   - Do NOT git push `aletheia-corpus` yet (leave changes cleanly verified on disk so we can commit/push on next cycle or after PI sign-off).
6. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/KAIZEN_SPEEDUP_RECEIPT.md` (`<= 30 lines`) with exact before/after timings, `3x -I` bit-identical parity proof, modified files + SHAs, and `agy plugin validate --strict` result.
