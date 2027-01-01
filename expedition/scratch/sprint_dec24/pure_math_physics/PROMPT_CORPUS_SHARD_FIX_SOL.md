You are a Systems Engineering Worker (Aletheia SOP-8 / SOP-26 Systemic Root-Cause Fix).
Problem: `Foundation-0/aletheia-corpus` compilation just failed with:
`ERROR [POST_VERIFY_SIZE_LIMIT]: CORPUS_MANIFEST.json exceeds 95 MiB: 103781483`

Root cause: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py` shards large payload files above 90 MiB, but writes `CORPUS_MANIFEST.json` as one monolithic file (which has now crossed the 95 MiB ceiling / GitHub 100 MB per-file hard limit).

Task:
1. Inspect how `compile_aletheia_corpus.py` writes, reads, verifies, and hashes `CORPUS_MANIFEST.json` (and whether any other tool in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` reads `CORPUS_MANIFEST.json` — check via `rg -n CORPUS_MANIFEST [REDACTED_SECRET:unix_home_path]/Projects/expedition/ [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/`).
2. Implement a clean, permanent, deterministic, pure-stdlib systemic fix in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py` (with zero bare `assert`s, full `-I -B`, `-I -O -B`, `-I -B -W error` parity!):
   - First check if `CORPUS_MANIFEST.json` is currently pretty-printed (`indent=2`) AND also implement automatic deterministic sharding when the compact serialized manifest exceeds a safe threshold (e.g. `45 MiB`, writing a small index `CORPUS_MANIFEST.json` with `sharded: true, shards: [...]` + `CORPUS_MANIFEST.part001.json`, `CORPUS_MANIFEST.part002.json`, ... each strictly `< 45 MiB`, OR compact JSON when under `45 MiB` and sharded above `45 MiB`, while keeping `--verify-only` and `--self-test` 100% consistent with BOTH compact and sharded forms!).
   - Make sure `SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json`, and `README.md` remain 100% consistent and every single file in `publish/aletheia-corpus` is strictly `< 95 MiB` (ideally `< 50 MiB` for manifest shards so it scales 10x!).
   - Check if `kaizen_mechanical_sync.py` or any plugin script parses `CORPUS_MANIFEST.json` and ensure backward compatibility (e.g. top-level summary fields `stage_label`, `file_count`, `total_bytes`, `schema_version`, `sharded`, `shards` stay right in `CORPUS_MANIFEST.json`!).
3. Run the FULL SOP-8 verification sequence:
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py --self-test`
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py --stage-label "nye-2026-wave2-5prs-12lean"`
   - `3x -I --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`)
   - `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus && sha256sum -c SHA256SUMS --quiet)`
   - Verify `SECRET_SCRUB_RECEIPT.json` shows `0` residual/leaked secrets AND verify NO file in `publish/aletheia-corpus` (outside `.git/`) exceeds `95 MiB` (`find ... -size +95M`).
4. Commit the clean fix + synced corpus on branch `corpus/sync-2026-12-24-clean` (do NOT push if sandbox blocks network; if `git push` succeeds cleanly standalone, push it; otherwise report commit SHA ready for standalone push!).
5. Write compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CORPUS_SHARD_FIX_RECEIPT.md` with root cause, new `CORPUS_MANIFEST.json` size/shard layout, `3x -I --verify-only` + `sha256sum -c` + `SECRET_SCRUB_RECEIPT.json` `0` secrets proof, commit SHA, and push status.
