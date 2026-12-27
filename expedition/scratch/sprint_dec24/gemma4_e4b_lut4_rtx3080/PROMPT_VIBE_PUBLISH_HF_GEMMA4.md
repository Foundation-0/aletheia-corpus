# Publish Public HF Flagship #5 — `ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4` + Update `Moissanite-Labs/kernels#52`

The staged release `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/` passed every single content, integrity, numerical-consistency, licensing, leak-scan, and `apros 0/0` check in the independent blinded audit (`14/14` `SHA256SUMS`, `0` discrepancies, `0` leaks, `0` P0/P2). Publish it live to Hugging Face under `ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4` AND post a concise cross-silicon update to `Moissanite-Labs/kernels#52`.

## Mandatory Skill & Gate Requirements
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!
2. Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` or the `hf` CLI (NEVER `/usr/bin/python3` for `huggingface_hub`). Keep `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.
3. **NEVER leak** internal IDs (`Track S*`, `S63`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`), `/home/` paths, model/vendor/CLI names, or em-dashes (`—`).

## Exact Steps
1. **Verify Staged Release Pre-Upload:**
   - `cd [REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4 && sha256sum -c SHA256SUMS` (confirm `14/14` OK).
   - Confirm root `config.json`, `README.md`, `FINDINGS.md`, `model.safetensors`, `gemma4_lut4.py`, `eval_nvml_receipt.json`, `quant_manifest.json`, `LICENSE`, `NOTICE`, `NOTICE_UPSTREAM_LICENSE.txt`, and tokenizer files are present.
   - Re-verify `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/README.md --dupes --strict` (`0/0` PASS).
2. **Publish Public Repo `ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4`:**
   - Create/ensure public repo `ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4` (`private=False`, `repo_type="model"`).
   - Upload all 15 files (`14` listed in `SHA256SUMS` + `SHA256SUMS` itself) via `hf upload` (or `HfApi().upload_folder` from `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`) — check exact `publish_hf_artifact.sh` or `hf upload` guidance in `aletheia-hf-publish/SKILL.md`!
   - Verify remote repo metadata (`private == False`, exact commit SHA, root `config.json` present for `trackDownloads`, remote LFS `model.safetensors` exact byte size `6476741268` and exact SHA-256 `cc8f76de231789fe530e5b5741d9040ecddea0ea6f7ec65d4cb622caff5ac66a`!).
   - Download the live published Hub `README.md` back to `/tmp/live_hf_gemma4_readme.md` and verify `verify_apros_gate.py /tmp/live_hf_gemma4_readme.md --dupes --strict` exits `0` (`0/0` PASS)!
3. **Add to BOTH Public Collections:**
   - Add `ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4` (`item_type="model"`) to:
     - `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008`
     - `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`
   - Verify both collections list the new model cleanly.
4. **Post Cross-Silicon Update on `Moissanite-Labs/kernels#52`:**
   - Check if `kernels#52` already has our once-per-thread footer `> Automated posting by agentic team with human oversight.` (it does — do NOT duplicate the footer if already present on the thread, or verify `apros` rule!).
   - Draft `/tmp/kernels52_gemma4_comment.md` (`<= 25` lines) in Raz's crisp, concrete voice reporting that `H_64 + D_64 + LUT4 + selective W8` transferred cleanly to a second distinct architecture (`google/gemma-4-E4B-it`) on RTX 3080: `40.34 tok/s` (`1.309×` vs `30.81` IH-4), `1.9427 J/tok` (`-24.1%` vs `2.5580` IH-4, provisional NVML), `KL = 0.0595` (`-80.36%` vs `0.3028` IH-4; `15.3×` better than unrotated LUT4 `0.9090`), `Top-1 = 90.09%` (`+12.09 pp`), `PPL = 86.39` (vs `94.68` IH-4 and `87.34` BF16 across all 571/571 WikiText-2 test windows / 292,282 targets), `4.10 GiB` peak NVML, live at `https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4`.
   - Verify `verify_apros_gate.py /tmp/kernels52_gemma4_comment.md --dupes --strict` passes `0/0` BEFORE posting, post via `gh issue comment 52 --repo Moissanite-Labs/kernels --body-file /tmp/kernels52_gemma4_comment.md`, and re-verify the live posted comment `0/0`!
5. **Write Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_lut4_rtx3080/HF_PUBLISH_RECEIPT.md` (`<= 25` lines) with live HF URL, commit SHA, `private=False`, remote LFS byte size & SHA-256 verification, live Hub README `apros 0/0`, both collection confirmations, and live `kernels#52` comment URL.
