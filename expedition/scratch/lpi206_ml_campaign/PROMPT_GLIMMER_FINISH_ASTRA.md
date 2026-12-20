You are finishing the URGENT Muse Glimmer 1.5 (`Moissanite-Labs/siliglimmer`) unlock on local branch `feat/dyadic-pcwsc-schur-cathedral` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo` (0 Claude, 0 Neon, $0.00 cloud spend, DO NOT push to GitHub yet).

The previous `codex/gpt-6.3-astra` worker already created and modified the full implementation in `siliglimmer_repo`:
- Modified: `reference/PINNED_SOURCES.json`, `reference/readmes/silikernels.md`, `scripts/baseline_request.py`, `scripts/run_baseline.sh`
- New: `scripts/cathedral.py`, `scripts/dflash_sweep.py`, `scripts/evaluate_cathedral.py`, `scripts/h200.sh`, `scripts/vision_smoke.py`, `tests/`
- Verified empty-model checkpoint match: all 1,436 tensor names and 29,776,626,688 parameters.
It hit the 600s deadline right before completing the final 3x R4 test pass, hygiene check, git commit, and writing the final report + receipt.

Your exact mission:
1. Inspect `git status`, `git diff --stat`, and all new files in `scratch/lpi206_ml_campaign/siliglimmer_repo` (verify everything is complete, zero TODO stubs, zero bare `assert`s in new Python files).
2. Run ALL repo tests (both pre-existing tests if any and `tests/`) across ALL THREE R4 modes using `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""` — host GPU0 needs reset):
   - Mode A: `python3 -I -B`
   - Mode B: `python3 -I -O -B`
   - Mode C: `python3 -I -B -W error`
   Verify 0 failures, deterministic metric parity across all 3 modes, and fix any bug or warning if found!
3. Run a strict hygiene audit on ALL modified + untracked files in `siliglimmer_repo`:
   - 0 secrets / tokens / API keys
   - 0 `/home/` or username paths
   - 0 internal IDs (`LPI-`, `SOP-`, `EXP-`, `Track S`, `AUDIT-`, `CS-`, `KG-`)
   - `WEIGHTS=0` (no `.safetensors`, `.bin`, `.pt`, `.gguf` files)
4. Stage and commit cleanly on branch `feat/dyadic-pcwsc-schur-cathedral` with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   DO NOT `git push` yet!
5. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_T4_SILIGLIMMER_UNLOCK.md` (complete technical summary: exact bpw accounting before `6.51` vs after `<=4.50`, exact `0`-drift Dyadic-PC-WSC-Schur + Two-Gate Cathedral design, DFlash `1.4503x -> 1.8x` root cause & fix, 12-case OCR vision smoke details, 3x R4 test results, exact PR title/body draft with 0 internal IDs, and exact `<= $8.00` HF Jobs H200 launch command + `SOP-13` publish checklist for `ahrazzle/SiliGlimmer-1.5-...`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_T4.md` (STRICTLY <=25 lines: commit SHA, changed files, 3x R4 test verdict, exact bpw before->after, DFlash diagnosis, 12-case vision status, exact `<= $8.00` HF H200 command & ETA, and file SHAs).
