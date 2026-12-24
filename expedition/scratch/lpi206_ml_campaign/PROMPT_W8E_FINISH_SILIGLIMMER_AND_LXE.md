# W8-E: Unblock & Finalize (1) Run 4 Receipts on `Moissanite-Labs/siliglimmer#1` & (2) Verified `apros` 2-Entry PR Branch for `lxe/inference-optimization`

**CRITICAL CONSTRAINTS:**
- **DO NOT make any HF repo public!**
- **DO NOT push or open a PR on `lxe/inference-optimization` (3rd-party repo) yet!** Commit cleanly on a local branch only and write the finalized `LXE_PR_DRAFT_READY.md` for PI sign-off.
- **YOU MAY commit & push the live Run 4 non-weight receipts to OUR org PR `Moissanite-Labs/siliglimmer#1` (`feat/dyadic-pcwsc-schur-cathedral`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, standalone `git push`, `WEIGHTS=0`).**
- **MANDATORY:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (+ `source-examples.md`) and `lxe_inference_opt_repo/AGENTS.md` before finalizing any `lxe` prose!

## Task 1 — Push Live Run 4 Non-Weight Receipts to `Moissanite-Labs/siliglimmer#1`
1. Note from W8-D: `receipt.json` and `verification.json` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/glimmer_run4_receipts/` are byte-identical (`425,588 B`, SHA `a1d6c2e1a17b7a9c8bfa37368b9f81f562819f72f06f5e2cc526e1538fb4dd67`).
2. Copy ONLY `receipt.json` (single copy, no duplicate `verification.json`!), `cathedral_manifest.json`, and `SHA256SUMS` (total `< 500 KB`, `WEIGHTS=0`, ZERO `.safetensors`!) into `receipts/h200-run4-cathedral-7d1bfe96fc/` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo`.
3. Verify hygiene on added files (`0` `/home/` paths, `0` secrets, `0` internal IDs, `WEIGHTS=0`) and run `3x R4` offline tests (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) + scoped AST check on `quant/`, `scripts/`, `tests/` (`0` bare asserts).
4. Commit cleanly with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` and run standalone `git push origin feat/dyadic-pcwsc-schur-cathedral`. Record the exact new commit SHA and public GitHub blob/raw URLs!

## Task 2 — Finalize Verified 2-Entry `apros` PR Branch for `lxe/inference-optimization`
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/lxe_inference_opt_repo`:
   - Rename/switch cleanly to branch `feat/hamming-group-ball-and-dyadic-cathedral` based on `1ea87ed9a5f672b291ba14560996920e4e4f6117`.
   - Keep **Entry 1** accurately named as **Importance-Weighted Hamming-Lattice Group-Ball Quantization (`hA16BG128`)** (NO Hadamard mislabeling! Explicit scope/caveats: non-block tensor parity not recorded, differing block bitrates, BF16-reconstructed scoring, no serving speedup claimed).
   - Add **Entry 2**: **Dyadic Power-of-Two Schur Gauge + Entry-Dominant Cathedral Mixed-Precision (`siliglimmer-cathedral-v1`)**, linking the exact public GitHub commit SHA and Run 4 receipt files from Task 1 (`Moissanite-Labs/siliglimmer/pull/1`, commit `<NEW_SHA>`):
     - Exact live H200 numbers (`312/312` projection-error wins vs PC `-23.32%`, SQ `-21.93%`, searched SQ `-16.42%`, `4.4927 bpw` payload / `16.72 GB`, `reload_exact=true`, `16,384`-tok BF16 KL `0.05377 nats/tok`, paired 12-case OCR `11/12` quantised vs `11/12` BF16 with `12/12` paired identical & `11/11` retained, `case 0` exact).
     - Explicit honest caveats: packed loader reconstructs BF16 weights before inference (so packed storage size is not runtime VRAM footprint), no steady-state decode speedup claimed, H200 NVML telemetry (`124.54 Hz`, `84.03 Wh`) is uncontrolled full-run telemetry.
   - Ensure BOTH entries & PR body strictly follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (clear, direct, grounded, Raz's voice, zero AI filler, zero internal IDs) and `lxe/inference-optimization/AGENTS.md` (exact Markdown schema, source metadata, CC0 original-contribution terms).
2. Run `lxe`'s link generator, full test suite, and production build — ALL must pass cleanly! Scan our entire `git diff` for `0` internal IDs, `0` `/home/` paths, `0` secrets.
3. Commit cleanly on the local branch `feat/hamming-group-ball-and-dyadic-cathedral` with `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push or open PR on `lxe` yet!).
4. Overwrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/LXE_PR_DRAFT_READY.md` with the clean, ready-to-submit `apros`-polished PR title, body, changed file list, and exact verification results.
5. Write compact receipt (<=30 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W8E_LXE_READY.md`.
