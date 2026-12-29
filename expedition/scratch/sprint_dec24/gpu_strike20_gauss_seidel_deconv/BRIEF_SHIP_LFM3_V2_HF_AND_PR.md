# Ship LFM3-1.7B-SphereMap-LUT4-Deconv-v2 to Public HF (`ahrazzle/...`) + `Moissanite-Labs/kernels` PR

Blinded 7-gate audit + delta re-audit (`BLINDED_REAUDIT_LFM3_DECONV_V2.md`) returned **`# VERDICT: PASS`** (`176/176` cold GPU reload block hashes exact, `4/4` `verification.json` fixtures PASS, `15/15` staged `SHA256SUMS` OK, `71/71` deliverable `SHA256SUMS` OK, `apros 0/0` on staged `README.md`, `0` leaks).

## Mandatory Pre-Read
Before running any upload or writing PR text, read:
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Part 1: Publish to Public Hugging Face (`ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv-v2`)
1. Pre-flight check on `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/`:
   - Confirm `sha256sum -c SHA256SUMS` (`15/15 OK`, `0` strays).
   - Confirm `verify_apros_gate.py --dupes --strict README.md` (`0/0`, `RC=0`).
   - Confirm `0` host paths (`/home/`, `shahid`), `0` internal IDs (`GPU_STRIKE*`, `Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `AUDIT-*`, `#45*`), `0` em dashes in `README.md`.
2. Create public model repo `ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv-v2` (if not already present) and upload the entire staged directory using the `hf` CLI (or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `huggingface_hub` per `aletheia-hf-publish/SKILL.md` — NEVER `/usr/bin/python3`).
3. **Independent Remote Byte Verification:**
   - Query the live HF repo API (`HfApi().model_info("ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv-v2", files_metadata=True)`) and verify ALL 16 files (`15` payload files + `SHA256SUMS`, zero extra `.gitattributes` drift or missing files) match local byte sizes and LFS SHA-256 (for `model.safetensors`, verify exact SHA `91f2e25a...`!).
   - Fetch the live raw `README.md` from HF and verify its SHA-256 matches local staged `README.md` (`f808c7fe...`) byte-for-byte.
   - Record exact commit SHA and public URL `https://huggingface.co/ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv-v2`.

## Part 2: Ship Companion Study PR to `Moissanite-Labs/kernels`
1. Clone cleanly into task-local directory (NEVER `/tmp`):
   `WORK=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/ship_work`
   `git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Moissanite-Labs/kernels.git "$WORK/kernels"`
   Inspect the exact directory layout of existing `studies/` (`studies/lfm3-1.7b-*` from PR `#81` / `main`) so our new folder `studies/lfm3-1.7b-lut4-deconv-v2/` matches repo conventions cleanly!
2. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/` into `studies/lfm3-1.7b-lut4-deconv-v2/` with ZERO weights (`WEIGHTS=0`: no `.safetensors`, `.bin`, `.pt`), ZERO `__pycache__/`, and `deliverable/SHA256SUMS` intact (`71/71 OK`, `29/29 freeze.sha256 OK`).
   - Do NOT edit frozen `PROTOCOL.md` (preserve exact pre-test cryptographic freeze!).
   - Verify `0` host paths (`/home/`, `shahid`), `0` internal IDs, `0` secrets across every staged file in `studies/lfm3-1.7b-lut4-deconv-v2/`.
3. Check if `studies/lfm3-1.7b-lut4-deconv-v2/README.md` exists and passes `verify_apros_gate.py --dupes --strict`; if `deliverable/` has `REPORT.md` instead of `README.md` or needs a concise `README.md` (check first — do NOT break `SHA256SUMS`! If adding a new `README.md` or updating `README.md`, ONLY do so cleanly if needed and keep `deliverable/SHA256SUMS` accurate; better yet, inspect what files are in `deliverable/` first!).
4. Draft PR title & PR body in clean Raz voice (`apros`), linking `https://huggingface.co/ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv-v2` and including the exact verified numbers (KL `-27.39% / -27.20% / -20.18% / -21.76%` vs `A`, `+5.61 / +4.17 / +4.48 / +6.03 pp` vs `v1`, `56/56` vs `A`, `51/56` vs `v1`, `0/56` reflected-null wins, `0 B` delta, `0` extra inference FLOPs, honest `v2` vs `v1` PPL trade-off alongside baseline `A` PPL, and the exact GS-vs-M2 causal caveat!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on the PR body text file (`0` failures, `0` warnings, `RC=0`!).
5. Commit on branch `study/lfm3-1.7b-lut4-deconv-v2` with:
   `GIT_AUTHOR_NAME="shahid arifuddin" GIT_AUTHOR_EMAIL="shahid@askaconsult.com" GIT_COMMITTER_NAME="shahid arifuddin" GIT_COMMITTER_EMAIL="shahid@askaconsult.com"`
   (ZERO `Co-Authored-By` trailers!).
6. Verify `git archive HEAD -- studies/lfm3-1.7b-lut4-deconv-v2 | tar -x` passes `sha256sum -c SHA256SUMS` (`71/71 OK`).
7. Push branch and open PR on `Moissanite-Labs/kernels` via `gh pr create`. Record PR URL, commit SHA, and CI check status.
8. **Clean up:** delete `$WORK` (`ship_work/`) completely before exiting!

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/SHIP_LFM3_V2_RECEIPT.md` (`<= 30` lines) with:
- HF repo URL, commit SHA, remote file count & `model.safetensors` / `README.md` remote SHA-256 match.
- `Moissanite-Labs/kernels` PR URL, branch, commit SHA, `git archive HEAD` `SHA256SUMS` parity, `apros 0/0` check on PR body, leak scan (`0`), and confirmation `ship_work/` deleted.
