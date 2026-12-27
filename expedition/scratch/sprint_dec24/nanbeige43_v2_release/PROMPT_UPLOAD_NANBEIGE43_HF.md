You are a Hugging Face release engineer executing an approved public model upload under `ahrazzle/...` (`CUDA_VISIBLE_DEVICES=""`, do NOT touch the GPU).

First, read `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` so every publish gate is followed verbatim.

Target directory:
`$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/`

### Step 1: Polish the 4 exact minor prose items from R2 blinded audit (README.md ONLY!)
Do NOT modify `model.safetensors`, `nanbeige_spheremap.py`, `config.json`, or any JSON receipt.
Edit ONLY `README.md` to fix these 4 precision nits:
1. Near line 115: change "100 and 101 strict Boolean sieve checks" to `100,101` strict Boolean sieve checks (matching `python_check.cases = 100101` across `-100..100000`).
2. Near line 18: change "Every linear projection stores its weights as four-bit codes" to "All 154 transformer linear projections store their weights as four-bit codes" (making clear `lm_head` is W8).
3. Near line 128: check `eval_r4_fused_receipt.json` for the cited `q_proj` case (`layers.7.self_attn.q_proj` vs actual global max-abs / max-ULP case) and describe it accurately (do not mislabel a rank-12 case as the global worst; either cite the true worst case from the receipt or label the cited case accurately as an example near-zero cancellation case).
4. Near line 180: check exact method names in `nanbeige_spheremap.py` and fix "project the untied embedding and head through `sp.project`" so it accurately states `lm_head` uses `sp.project` and `embed_tokens` uses its exact embedding lookup method.

### Step 2: Gate & Reseal
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md --dupes --strict` — MUST be `0/0` (zero failures, zero warnings, zero em-dashes, zero internal IDs, zero `/home/` paths).
2. Regenerate sorted `SHA256SUMS` covering all 16 non-`SHA256SUMS` files; confirm `sha256sum -c SHA256SUMS` reports `16/16 OK` and `model.safetensors` SHA-256 is still `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`.
3. Run `--dry-run`:
   ```bash
   bash "$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" \
     --type model \
     --repo ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4 \
     --dir "$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4" \
     --sha256 a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f \
     --collection ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768 \
     --message "Publish verified Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4 fused Triton IH-4 checkpoint" \
     --dry-run
   ```
   Confirm exit code `0` and `DRY_RUN_COMPLETE=PASS`.

### Step 3: Execute Public Upload + Flagship Collection + Live Read-Back Verification
1. Run the exact same `publish_hf_artifact.sh` command WITHOUT `--dry-run`! Confirm exit code `0` and `LIVE_CHECK=PASS`.
2. Also add `ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4` to flagship collection `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi().add_collection_item(..., exists_ok=True)`), and verify via `HfApi().model_info("ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4", files_metadata=True)` that:
   - `private == False`
   - `config.json` is present in siblings
   - `model.safetensors` LFS SHA-256 matches `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`
   - `trackDownloads` / card metadata is valid
3. Fetch the LIVE published `README.md` from `https://huggingface.co/ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4/raw/main/README.md` into `/tmp/live_nanbeige43_readme.md`, run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/live_nanbeige43_readme.md --dupes --strict` (`0/0`), then delete `/tmp/live_nanbeige43_readme.md`.

### Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/HF_UPLOAD_RECEIPT.md` (<= 25 lines) with:
- Public URL (`https://huggingface.co/ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4`)
- Commit SHA on HF Hub
- `private=False`, `config.json` sibling present, LFS `model.safetensors` SHA-256 match
- Both collection slugs confirmed
- Pre-upload AND live read-back `verify_apros_gate.py --dupes --strict` `0/0` confirmation
- `16/16 SHA256SUMS OK`
