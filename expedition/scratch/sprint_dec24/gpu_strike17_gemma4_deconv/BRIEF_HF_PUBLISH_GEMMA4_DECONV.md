# Publish Audited `Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv` to Public Hugging Face (`SOP-13`)

## Goal
Publish the blinded-audited (`7/7 PASS`, `BLINDED_AUDIT_GEMMA4_DECONV_HF.md` SHA `3e24db583e93`) model package staged at:
`[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/`
to public Hugging Face model repository:
**`ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv`** (`repo_type="model"`, public).

Standing user approval is active for public Hugging Face uploads under `ahrazzle/...`.

## Mandatory Skill & Tooling Rules
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before uploading.
2. **Python environment:** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3`, and set `CUDA_VISIBLE_DEVICES=""` since no GPU is needed). Check `hf auth whoami` first.
3. **Do NOT mutate any audited file** in `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/` unless a pre-upload gate catches a real blocker (and if anything had to change, STOP and report instead of bypassing the blinded audit!).
4. **Pre-upload sanity checks (fast, read-only):**
   - Confirm `(cd [REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv && sha256sum -c SHA256SUMS)` -> `16/16 OK`, RC=0, exact 17 staged files (16 checksummed + `SHA256SUMS`, zero `__pycache__/`, `*.pyc`, `.DS_Store`, `*.log`).
   - Confirm `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/README.md` -> `0/0`, RC=0.
   - Confirm zero `[REDACTED_SECRET:unix_home_path]`, em dashes, secrets, or internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `GPU_STRIKE`, `K-1..K-4`) in `README.md`, `NOTICE`, `NOTICE_UPSTREAM_LICENSE.txt`, and `SHA256SUMS`.
5. **Upload (`SOP-13`):**
   - Check whether `ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv` exists; create it cleanly if not (`repo_type="model"`, public).
   - Upload the full directory `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/` using `HfApi.upload_folder` / `hf upload` (via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`), ensuring ALL 17 files (including `model.safetensors` `6,476,741,268 B`, `SHA256SUMS`, `README.md`, `LICENSE`, `NOTICE`, `NOTICE_UPSTREAM_LICENSE.txt`, `gemma4_lut4.py`, `quant_manifest.json`, `test_cpu.py`, `verify_gpu.py`, tokenizer/config files) are uploaded cleanly with a descriptive public commit message (zero internal IDs).
6. **Live Post-Upload Verification:**
   - Capture exact live HF commit SHA via `api.repo_info("ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv", repo_type="model", files_metadata=True)`.
   - Verify remote file count = `17` staged files (+ Hub `.gitattributes`).
   - Verify `model.safetensors` remote LFS `sha256` == `d75626c5969cf45b8afa651f3ff5b3ea644ee54411105b592ffa25e8548a6596` and remote `size` == `6476741268` bytes!
   - Download live `README.md`, `SHA256SUMS`, and all other non-LFS files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/hf_verify_tmp/` (NEVER `/tmp`), verify all `16/16` SHA-256 digests match `SHA256SUMS` (15 downloaded + `model.safetensors` LFS metadata), and confirm exact local-vs-live SHA-256 equality for `README.md` and `SHA256SUMS`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict .../hf_verify_tmp/README.md` -> `0/0` on the LIVE downloaded card!
   - Delete `hf_verify_tmp/` cleanly (`rm -rf .../hf_verify_tmp`) after verification.
7. **Write Receipt:**
   Write a concise receipt (<= 25 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/HF_PUBLISH_GEMMA4_DECONV_RECEIPT.md`
   with live URL, exact live commit SHA, file count, remote LFS `model.safetensors` SHA-256 & byte size, live `16/16 SHA256SUMS OK`, local-vs-live `README.md` / `SHA256SUMS` SHA-256s, live `apros 0/0`, blinded audit ref (`3e24db583e93`, `7/7 PASS`), and `hf_verify_tmp/` deletion confirmation.
