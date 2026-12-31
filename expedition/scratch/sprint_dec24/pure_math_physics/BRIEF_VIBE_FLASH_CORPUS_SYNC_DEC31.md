# SOP-8 `aletheia-corpus` Sync (2026-12-31 Early UTC Wave)

Run a clean, CPU-only SOP-8 `Foundation-0/aletheia-corpus` sync capturing our newly landed verified wave (`Moissanite-Labs/kernels#109` @ `219f28eb` + `#103#issuecomment-8238816950`, `Foundation-0/math0#518` @ `b6de6027` + `#54#issuecomment-8238942030` + `1337isnot1337/solved-conjectures#3657#issuecomment-8238943167`, `ASTRA-71-PREP` `PASS_CPU_READY_FOR_GPU` @ `91b0a05de028`, and SOP-26 `LPI-434` permanent `opus-5-5`/`sonnet-5-5` retirement).

## Hard Constraints
1. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), ZERO edits to active worker dirs (`astra70_*`, `astra71_*`, `opus62_*`), ZERO Lean builds.**
2. **Stage in `$HOME/.cache/pr_stage/corpus_sync_dec31/`** (or the canonical `aletheia-corpus` repo path if clean — check `git status` and branch `corpus/sync-2026-12-24-clean` first; DO NOT push directly to `main`, push to branch `corpus/sync-2026-12-24-clean`!).
3. **Run the secret-scrubbed corpus compiler** from `$HOME/Projects/expedition` (`tools/compile_aletheia_corpus.py` or the exact compiler used in the prior `CORPUS_SYNC_DEC30_NIGHT_RECEIPT.md` — read `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CORPUS_SYNC_DEC30_NIGHT_RECEIPT.md` first to mirror the exact proven pipeline!).
4. **Mandatory Verification Gates (ALL must exit 0):**
   - `3x -I --verify-only` (RC=0)
   - `sha256sum -c SHA256SUMS` (RC=0)
   - `SECRET_SCRUB_RECEIPT.json` (`0` live secrets, `0` `/home/<user>` leaks, `0` Meta `HOLD_PRIVATE_TOS` raw)
   - Push to `origin corpus/sync-2026-12-24-clean` cleanly (`0` conflicts).
5. **Quick `orda-aska` Delta Check (read-only `gh`):** Check if `orda-aska` posted any new commits/comments since `2026-12-30T20:00Z` on `Foundation-0/continuum#101/#102/#104/#106` — report ONLY factual delta in the receipt (do NOT post any comment unless strictly needed; just log in the receipt so coordinator decides).
6. **Cleanup & Receipt:** Remove any temporary staging dir under `$HOME/.cache/pr_stage/corpus_sync_dec31/` if created, and write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CORPUS_SYNC_DEC31_00Z_RECEIPT.md` (`<= 40` lines) with commit SHA, `3x --verify-only` status, `sha256sum -c` status, `SECRET_SCRUB_RECEIPT.json` zero-secret confirmation, and `orda-aska` delta check.
