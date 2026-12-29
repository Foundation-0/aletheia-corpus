# Publish Audited `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv` to Public Hugging Face (`SOP-13`)

## Goal
Publish the blinded-audited (`7/7 PASS`, `BLINDED_AUDIT_DORY_DECONV_HF.md` SHA `1f8b0d398f7f`) model package staged at:
`[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/`
to public Hugging Face model repository:
**`ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`** (`repo_type="model"`, public).

Standing user approval is active for public Hugging Face uploads under `ahrazzle/...`.

## Mandatory Skill & Tooling Rules
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before uploading.
2. **Python environment:** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3`, and set `CUDA_VISIBLE_DEVICES=""` since no GPU is needed). Check `hf auth whoami` first.
3. **Do NOT mutate any audited file** in `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` unless a pre-upload gate catches a real blocker (and if anything had to change, STOP and report instead of bypassing the blinded audit!).
4. **Pre-upload sanity checks (fast, read-only):**
   - Confirm `(cd [REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv && sha256sum -c SHA256SUMS)` -> `34/34 OK`, RC=0, and exact 35 files (zero `__pycache__/`, `*.pyc`, `.DS_Store`, `*.log`).
   - Confirm `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/README.md` -> `0/0`, RC=0.
   - Confirm zero `[REDACTED_SECRET:unix_home_path]`, em dashes, secrets, or internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `GPU_STRIKE`, `K-1..K-4`) in `README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, and `SHA256SUMS`.
5. **Upload (`SOP-13`):**
   - Check whether `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv` already exists; create it cleanly if not (`repo_type="model"`, public).
   - Upload the full directory `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` using `publish_hf_artifact.sh` or `hf upload` / `HfApi.upload_folder` (via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`), ensuring ALL 35 files (including `SHA256SUMS`, `README.md`, `LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt`, `model.safetensors`, tokenizer files, kernels/tests/receipts) are uploaded cleanly with a descriptive public commit message (zero internal IDs).
6. **Live Post-Upload Verification:**
   - Capture the exact live HF commit SHA (`api.repo_info("ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv", repo_type="model", files_metadata=True)`).
   - Verify remote file count = `35` (all 34 checksummed files + `SHA256SUMS`).
   - Verify `model.safetensors` remote LFS `sha256` == `56d8fee78a570a02758e66d3978837b986f4b8322e0fc94b54b28ec5b1fb0ef1` and remote `size` == `2949579424` bytes!
   - Download live `README.md` and `SHA256SUMS` (plus verify every non-LFS file's blob SHA or downloaded SHA-256 matches `SHA256SUMS` — put temp downloads ONLY in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/hf_verify_tmp/`, NEVER `/tmp`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict .../hf_verify_tmp/README.md` -> `0/0` on the LIVE downloaded card!
   - Verify live `README.md` SHA-256 == local `README.md` SHA-256 and live `SHA256SUMS` SHA-256 == local `SHA256SUMS` SHA-256.
   - Delete `hf_verify_tmp/` cleanly (`rm -rf .../hf_verify_tmp`) after verification.
7. **Write Receipt:**
   Write a concise receipt (<= 25 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/HF_PUBLISH_DORY_DECONV_RECEIPT.md`
   including:
   - Live HF URL (`https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`)
   - Exact live commit SHA
   - File count (`35`), `model.safetensors` remote LFS SHA-256 & byte size (`2,949,579,424 B`)
   - Live `SHA256SUMS` verification (`34/34 OK`, exact local-vs-live match)
   - Live `README.md` `apros --dupes --strict` `0/0` result
   - Blinded audit reference (`BLINDED_AUDIT_DORY_DECONV_HF.md` SHA `1f8b0d398f7f`, `7/7 PASS`)
   - Confirmation `hf_verify_tmp/` deleted.
