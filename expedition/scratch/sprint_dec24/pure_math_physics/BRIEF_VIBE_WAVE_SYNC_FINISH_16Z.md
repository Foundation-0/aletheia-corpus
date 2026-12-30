# Finish SOP-7/8 Wave Sync & Push `Foundation-0/aletheia-corpus` (Dec 30 16Z)

The previous wave-sync worker already updated the ledgers/crystal and completed all 3 runs of `compile_aletheia_corpus` (`/tmp/corpus_compile_16z.log`, `/tmp/corpus_compile_16z_r2.log`, `/tmp/corpus_compile_16z_r3.log`, all `COMPILE_RC=0`). Your job is ONLY to verify those artifacts, commit & push `Foundation-0/aletheia-corpus`, and write the concise receipt!

## Exact Steps (Target <= 5 Minutes)
1. **Verify Ledgers & Crystal Integrity:**
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/crystal_formula_check.py"` (must exit `0`).
   - Check open WIP count in `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (must be `<= 25`).
   - Check `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`, `frontier_portals.md`, and `verification/AUDIT_LOG.md` are intact and reflect the Dec 30 16Z wave (`physics0#41/#42`, `math0#508`, `kernels#98/#99`, HF `ahrazzle/quantum-error-detection-certificates`, HF `ahrazzle/frustrated-quantum-magnet-certificates` v2, `ASTRA-41`, `ASTRA-42-GPU`). Do NOT edit expedition files unless `crystal_formula_check.py` fails or WIP > 25 (if you do NOT edit expedition files, you do NOT need to re-run `compile_aletheia_corpus`!).
2. **Verify `publish/aletheia-corpus` Compilation & Scrub Safety:**
   - Inspect `/tmp/corpus_compile_16z.log`, `/tmp/corpus_compile_16z_r2.log`, `/tmp/corpus_compile_16z_r3.log` and confirm `3x` `COMPILE_RC=0` and `status: "OK"`.
   - Inspect `$HOME/Projects/expedition/publish/aletheia-corpus/SECRET_SCRUB_RECEIPT.json`: confirm **0 unredacted / leaked secrets** (verify `secrets_remaining` / `unredacted` / `errors` == 0; benign placeholder skips are normal).
   - Run `(cd "$HOME/Projects/expedition/publish/aletheia-corpus" && sha256sum -c --quiet SHA256SUMS)` (must exit `0`, 0 failures!).
   - Check `git -C "$HOME/Projects/expedition/publish/aletheia-corpus" status -s` and ensure no untracked temporary junk or secret files exist.
3. **Commit & Push `Foundation-0/aletheia-corpus`:**
   - Stage changes, commit on `corpus/sync-2026-12-24-clean` with a concise, factual commit message summarizing the Dec 30 16Z closed wave (`physics0#41/#42`, `math0#508`, `kernels#98/#99`, HF QEC `f7bedee3` & HF Magnets v2 `6585a3e1`, `ASTRA-41`, `ASTRA-42-GPU`, WIP count, `0` secrets).
   - Push to `origin corpus/sync-2026-12-24-clean` (0 conflicts, clean `git status`).
   - Remove `/tmp/corpus_compile_16z*.log`.
4. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WAVE_SYNC_DEC30_16Z_RECEIPT.md` (<= 50 lines) reporting:
   - `Foundation-0/aletheia-corpus` commit SHA & branch & push confirmation
   - `3x` compiler verify-only status + `SHA256SUMS` pass status
   - `SECRET_SCRUB_RECEIPT.json` secret count (`0` leaks) + total tracked files
   - `crystal_formula_check.py` exit status + equation count
   - `EXPERIMENTATION_QUEUE.md` open WIP count (`<= 25`)
   - Summary of wave entries logged.
