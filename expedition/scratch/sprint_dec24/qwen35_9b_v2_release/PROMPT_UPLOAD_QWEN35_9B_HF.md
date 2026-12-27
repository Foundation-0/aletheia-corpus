You are a Hugging Face release engineer executing an approved public model upload under `ahrazzle/...` (`CUDA_VISIBLE_DEVICES=""`, do NOT touch the GPU).

First, read `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` so every SOP-13 publish gate is followed verbatim.

Target directory:
`$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/`

Do NOT modify ANY file in this directory — it just passed an independent cross-family blinded audit with `CRITICAL: 0, MAJOR: 0, MINOR: 0, VERDICT: PASS` (`15/15 SHA256SUMS OK`, `APROS=0/0`, `DRY_RUN_COMPLETE=PASS`).

### Steps
1. Verify quickly `sha256sum -c SHA256SUMS` (`15/15 OK`) and `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md --dupes --strict` (`0/0`).
2. Execute the LIVE PUBLIC UPLOAD:
   ```bash
   bash "$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" \
     --type model \
     --repo ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4 \
     --dir "$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4" \
     --sha256 765fd241eac57cc950d6f2f145f63680252de85b74ec2256526f6990eca4af7d \
     --collection ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768 \
     --message "Publish verified Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4 fused Triton IH-4 checkpoint"
   ```
   Confirm exit code `0` and `LIVE_CHECK` PASS (`private=False`, `config.json` sibling present, `trackDownloads=True`).
3. Also add `ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4` to flagship collection `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi().add_collection_item(..., exists_ok=True)`), and verify via `HfApi().model_info("ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4", files_metadata=True)` that:
   - `private == False`
   - `config.json` is present in siblings
   - `model.safetensors` LFS SHA-256 matches `765fd241eac57cc950d6f2f145f63680252de85b74ec2256526f6990eca4af7d`
   - `trackDownloads` / Hub card metadata is valid
4. Fetch the LIVE published `README.md` from `https://huggingface.co/ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4/raw/main/README.md` into `/tmp/live_qwen35_9b_readme.md`, run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/live_qwen35_9b_readme.md --dupes --strict` (`0/0`), then delete `/tmp/live_qwen35_9b_readme.md`.

### Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/HF_UPLOAD_RECEIPT.md` (`<= 22` lines) with:
- Public URL (`https://huggingface.co/ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4`)
- Commit SHA on HF Hub
- `private=False`, `config.json` sibling present, `trackDownloads=true`, LFS `model.safetensors` SHA-256 match
- Both collection slugs confirmed
- Pre-upload AND live read-back `verify_apros_gate.py --dupes --strict` `0/0` confirmation
- `15/15 SHA256SUMS OK`
