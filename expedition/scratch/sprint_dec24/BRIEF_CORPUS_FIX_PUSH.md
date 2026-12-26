# Task: Fix 15 GiB `.build` Leak in `compile_aletheia_corpus.py` + Record `kernels#47` + Recompile, 3x Verify & Push `Foundation-0/aletheia-corpus#6` (H4=0, ZERO GPU, ZERO Lake)

STRICT RULES:
- ZERO GPU, ZERO `lake build`, ZERO Claude (`H4=0`).
- Do NOT delete `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/door2_zeta_record/.build` in `expedition/` — fix the compiler exclude rules so `.build` is skipped cleanly during compilation!

## Steps
1. **Log `Moissanite-Labs/kernels#47` in `cartography/UPSTREAM_PR_QUEUE.md`:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/KERNELS_STEP0_PR_RECEIPT.md` and append a concise row matching existing table style for `Moissanite-Labs/kernels#47` (`OPEN`, commit `04554ebf881ae5d7b921c0c43984f32377ae9b93`, `studies/sm86-copy-calibration/`, `60` source-only files, `59/59` `SHA256SUMS`, `3×` R4 `2b8d7026...`, `apros --dupes 0/0`).
2. **Fix `.build` / `obj` / `generated` Build-Artifact Exclusion Systemically:**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py` exclude/skip directory rules.
   - Commit `bbc915a5c` (unpushed, `[ahead 1]` over `origin/corpus/sync-2026-12-24-clean` `0476dac65`) accidentally swept `36,288` files (`15 GiB` raw / `2.20 GiB` compressed) from `expedition/scratch/sprint_dec24/door2_zeta_record/.build`, triggering GitHub's `2.00 GiB` HTTP 500 push cap!
   - Reset `corpus/sync-2026-12-24-clean` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` back to `origin/corpus/sync-2026-12-24-clean` (`0476dac65`) cleanly (ONLY that unpushed auto-commit `bbc915a5c`), and verify `git status` is clean at `0476dac65`.
   - Patch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py` to exclude build-artifact directory names `.build`, `obj`, `generated`, `CMakeFiles` (while keeping ALL real research reports/code/proofs/CSVs/JSONs!). Also add `.build` to the noise-dir filter in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` (and verify `--dry-run --skip-corpus` still exits 0 across `-I -B`, `-I -O -B`, `-I -B -W error`).
   - Run `python3 -I -B tools/compile_aletheia_corpus.py --self-test` if supported, and confirm 0 bare `assert`s added.
3. **Fresh SOP-8 Compile, 3× R4 Verify, Checksums, Secret Scrub & Push:**
   - Run in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`:
     - `python3 -I -B tools/compile_aletheia_corpus.py --include-torus`
     - Verify ZERO `.build/` files were staged into `expedition/`!
     - `3×` R4 verify: `python3 -I -B tools/compile_aletheia_corpus.py --verify-only`, `python3 -I -O -B tools/compile_aletheia_corpus.py --verify-only`, `python3 -I -B -W error tools/compile_aletheia_corpus.py --verify-only` (all RC=0!).
     - `sha256sum -c --status SHA256SUMS` (RC=0!).
     - Confirm `SECRET_SCRUB_RECEIPT.json` shows `0` live secrets & `0` privkeys.
   - Commit cleanly on `corpus/sync-2026-12-24-clean` (commit the compiler exclude fix + compiled corpus update cleanly — check `git diff --stat` / pack size is lean and well under GitHub's 2 GiB cap!).
   - Push cleanly: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus push origin corpus/sync-2026-12-24-clean` and confirm exit 0 and `Foundation-0/aletheia-corpus#6` updated on GitHub!
4. **Receipt:**
   - Write a compact (`<=25` lines) receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CORPUS_FIX_PUSH_RECEIPT.md` with new commit SHA, file count, size, `3×` R4 verify status, `SHA256SUMS` OK, `0` secrets, and confirmed push status.
