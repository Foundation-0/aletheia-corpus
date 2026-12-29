# Fix `aletheia-corpus` 25 GiB `.act.part*` Sweep Bug & Run Clean SOP-8 Corpus Sync

## Root Cause (DO NOT DELETE LOCAL ACTIVATIONS ON DISK!)
Earlier commit `9d602d247` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` accidentally swept in `408` raw float activation files (`gpu_strike16_balanced_release/work/activations/*.act.part*`, ~25 GiB), causing `git pack-objects` to spike to 16 GiB RAM and fail/stall upload.
**CRITICAL:** Do NOT delete `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/gpu_strike16_balanced_release/work/activations/` on disk! Fix the corpus compiler's exclusion rules instead.

## Exact Steps
1. Locate the corpus compiler script used to build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (check `scripts/`, `tools/`, and `$HOME/.gemini/config/plugins/aletheia-research/scripts/`).
2. Patch the compiler's exclude rules cleanly so it ALWAYS excludes:
   - `*.act`, `*.act.part*`, `work/activations/`, `activations/`
   - Raw weight/tensor/checkpoint binaries (`*.safetensors`, `*.bin`, `*.pt`, `*.pth`, `*.gguf`, `*.npz`, `*.npy`, `*.ckpt`) if not already excluded
   - Keep existing secret scrubbing and manifest checks 100% intact.
3. Reset `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` cleanly back to `origin/corpus/sync-2026-12-24-clean` (first confirm `git branch`, `git status`, and `origin/corpus/sync-2026-12-24-clean` exist!).
4. Re-run the corpus compiler cleanly (with `PYTHONDONTWRITEBYTECODE=1`) and run ALL required SOP-8 checks:
   - Confirm ZERO `.act` / `.act.part*` files and ZERO files `> 25 MiB` inside `publish/aletheia-corpus`!
   - Confirm `SECRET_SCRUB_RECEIPT.json` reports `0` secrets.
   - Run `3x -I --verify-only` (if supported by compiler) and `sha256sum -c SHA256SUMS` (must exit 0).
5. Commit cleanly (author `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`) and push cleanly with memory-bounded pack flags:
   `git -c pack.threads=1 -c pack.windowMemory=128m -c pack.packSizeLimit=256m push origin HEAD`
   (Confirm push exits 0 cleanly and remote HEAD matches local HEAD!)

Write a concise receipt (`<= 25 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CORPUS_FIX_SYNC_RECEIPT.md` detailing the compiler file patched, old vs new staged size/file count, `0` `.act` files, `0` secrets, `SHA256SUMS` status, and pushed commit SHA.
