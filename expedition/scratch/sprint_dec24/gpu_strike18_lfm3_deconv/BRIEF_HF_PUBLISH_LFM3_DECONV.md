# Brief: Publish Verified `LFM3-1.7B-SphereMap-LUT4-Deconv` to Public Hugging Face (`ahrazzle/...`)

## Role & Standing Approval
You are an independent Hugging Face release publisher executing SOP-13 (standing PI approval active for public `ahrazzle/...` uploads).
- First read BOTH `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`.
- Always use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES=""`, network enabled for HF upload/verify) or `hf` CLI. Never use `/usr/bin/python3` for `huggingface_hub`.

## Staged Directory & Verified Hashes (7/7 Blinded Audit PASS)
- Local staged directory: `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/`
- Target public HF repo: `ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv` (`repo_type="model"`, `private=False`)
- Verified `model.safetensors`: `1,304,068,752` bytes (`0 B` delta vs LUT4 baseline), SHA-256 `a2730da080b02fb0f8ac1743e003b2590612a2d5a5de9b6b42346d2f3d87f586`
- Verified `SHA256SUMS`: `15/15 OK`, SHA-256 `2e59ca8d3ac8bec08196c37585b427b93b44d5dd2eb418da77939e428bdcc250`
- Blinded audit: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/BLINDED_AUDIT_LFM3_DECONV_HF.md` (`VERDICT: PASS`, SHA `3f830d0352e1`)

## Required Execution Steps
1. **Pre-upload sanity check (read-only on staged dir):**
   - Run `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` -> confirm `15/15 OK` and zero extra files.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/README.md` -> confirm `0 failure(s), 0 warning(s)`.
2. **Create/verify repo & upload cleanly:**
   - Upload `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` to public `ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv` (`repo_type="model"`, `private=False`) via `hf` CLI (`hf repo create` + `hf upload`) or `huggingface_hub` (`upload_folder`) with commit message: `"Upload LFM3-1.7B-SphereMap-LUT4-Deconv (zero-FLOP multi-band scale deconvolution)"`.
3. **Post-upload live remote verification:**
   - Query the live HF Hub API (`model_info("ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv", files_metadata=True)`) and confirm:
     - `private == False`
     - Live commit SHA recorded
     - Exact file count (16 staged files + Hub `.gitattributes` if present)
     - Remote LFS `model.safetensors` `lfs.sha256 == "a2730da080b02fb0f8ac1743e003b2590612a2d5a5de9b6b42346d2f3d87f586"` and `size == 1304068752`
   - Download all non-weight files (15 files: `README.md`, `SHA256SUMS`, `config.json`, `LICENSE`, `NOTICE`, tokenizer files, verification scripts/JSON) into a temporary directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/hf_verify_tmp/`, verify their SHA-256 hashes match `SHA256SUMS` (`15/15` verified when combining 14 downloaded files + LFS `model.safetensors` metadata), confirm live `README.md` == local `README.md`, and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict hf_verify_tmp/README.md` (`0/0`)!
   - Delete `hf_verify_tmp/` completely after verification!
4. **Write Receipt:**
   - Write a compact receipt (<= 22 lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/HF_PUBLISH_LFM3_DECONV_RECEIPT.md`
     Include live URL, live commit SHA, `private=False`, remote sibling count, remote LFS `model.safetensors` SHA-256 & byte size, `15/15 SHA256SUMS OK`, `README.md` & `SHA256SUMS` local==live SHA-256, live `apros 0/0`, blinded audit SHA, and `hf_verify_tmp/` deleted = `True`.
