You are publishing our blinded-audit-PASSED public Hugging Face flagship #3:
- Staging directory: `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4`
- Target public HF repo: `ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`

MANDATORY FIRST STEP:
Read these three skill files before running any HF or writing check:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

Execute carefully:
1. **Tiny P2 typo check (ONLY if safe):**
   - Check `eval_r1_fused_receipt.json` to see if `README.md` is inside `file_sha256`.
   - If `"a executed sieve loop"` appears in `README.md`, fix it to `"an executed sieve loop"` (and if `README.md` is in `file_sha256`, update its digest there too), regenerate `SHA256SUMS` over all 13 files (excluding `SHA256SUMS`), verify `sha256sum -c SHA256SUMS` passes `13/13`, AND verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md --dupes --strict` returns `0 failure(s), 0 warning(s)`.
2. **Exact weight SHA-256 & Dry-Run Preflight:**
   - Read the exact safetensors/weight file SHA-256 from `SHA256SUMS` (starts with `e018cda0...`).
   - Run `publish_hf_artifact.sh --dry-run` first to confirm `DRY_RUN_COMPLETE=PASS` (always use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` or `hf` CLI, NEVER `/usr/bin/python3` for `huggingface_hub`).
3. **Live Public Upload (`publish_hf_artifact.sh`):**
   - Run `publish_hf_artifact.sh` LIVE (without `--dry-run`) to upload `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4` to public repo `ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4` (strictly `private=False`).
   - Note: `CUDA_VISIBLE_DEVICES=""` is set — no GPU needed.
4. **Add to BOTH Public HF Collections:**
   - Query `ahrazzle`'s existing HF collections via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`HfApi().list_collections(owner="ahrazzle")`) to get the exact slugs for:
     (a) the Stratified Lattice Quantized LLMs collection (`siliquant-stratified-lattice-quantized-llms*`)
     (b) the SiliQuant Flagships collection (`siliquant-flagships*`)
   - Add `ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4` (`item_type="model"`) to BOTH collections cleanly (`exists_ok=True`).
5. **Live Post-Upload Verification:**
   - Query the live repo via `HfApi().model_info("ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4", files_metadata=True)`:
     - Confirm `private == False`
     - Confirm root `config.json` exists on Hub
     - Confirm live LFS SHA-256 of the packed weights file matches `e018cda0...` byte-for-byte
     - Confirm exact commit SHA on Hub
   - Download the live `README.md` from Hub to `/tmp/live_gemma4_hf_readme.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/live_gemma4_hf_readme.md --dupes --strict` -> MUST be `0 failure(s), 0 warning(s)`! Clean up `/tmp/live_gemma4_hf_readme.md`.
   - Confirm membership in BOTH HF collections via `list_collections`.
6. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_v2_release/HF_UPLOAD_RECEIPT.md` (`<= 25 lines`) containing:
     - Live HF URL (`https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`)
     - Live commit SHA, `private=False`, root `config.json` confirmed, live LFS SHA-256
     - Both collection slugs verified
     - Live `verify_apros_gate.py --dupes --strict` `0/0` receipt
     - `sha256sum -c SHA256SUMS` `13/13` receipt.
