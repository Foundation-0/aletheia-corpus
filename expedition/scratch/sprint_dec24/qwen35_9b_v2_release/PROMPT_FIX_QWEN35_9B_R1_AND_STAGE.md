You are a Hugging Face model release staging engineer (`CUDA_VISIBLE_DEVICES=""`, do NOT touch the GPU).

Target directory: `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/`

Fix ONLY these 5 exact wording/precision findings in `README.md` (do NOT modify `model.safetensors`, `qwen35_spheremap.py`, `config.json`, or any JSON receipt!):
1. **MAJOR — "Out-of-sample" wording in §Coordinate-Basis Outlier Analysis:** Describe the 32-layer Spearman correlations accurately as full-sample correlations across all 32 `down_proj` layers of this model (pre-specified from prior studies on other model families, computed across all 32 layers with 2,000 shared permutation shuffles, not a train/test split within these 32 layers).
2. **MINOR — File-level bpw delta rounding:** Change `-1.9557` to `-1.9556` (exact `5.1685134939 - 7.1241554087 = -1.9556419`).
3. **MINOR — Add the 6th predictor row:** Include `s1/median spectrum` (`s1_bulk`: `rho = -0.5165`, `p = 0.0050` — exact values from `cliff_predictor_receipt.json`!) in the predictor table so all 6 predictors in `cliff_predictor_receipt.json` appear.
4. **MINOR — P2 diagnostic phrasing:** Change "Both independent reference paths agree with the fused kernel" to state accurately that the independent sequential FP32 unpack agrees (`9`) and token-by-token fused prefill (`one_at_a_time`) also gives `9` (so P2 is quantization error, not a fused-kernel or batched-prefill bug).
5. **MINOR — Tensor count phrasing:** Clarify `829` safetensors tensors total (`604` quantized tensors covering the `202` packed modules plus `225` source-precision tensors) instead of labeling all 829 "Packed tensors".

### Reseal & Gate Verify
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md --dupes --strict` -> MUST be `0/0` (zero failures, zero warnings, zero internal IDs, zero `/home/` paths, zero em-dashes).
2. Regenerate sorted `SHA256SUMS` covering all 15 non-`SHA256SUMS` files; confirm `sha256sum -c SHA256SUMS` reports `15/15 OK`.
3. Run:
   ```bash
   bash "$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" \
     --type model \
     --repo ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4 \
     --dir "$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4" \
     --sha256 765fd241eac57cc950d6f2f145f63680252de85b74ec2256526f6990eca4af7d \
     --collection ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768 \
     --message "Dry-run after R1 README audit fixes" \
     --dry-run
   ```
   Confirm exit `0` and `DRY_RUN_COMPLETE=PASS`. Do NOT upload yet.
4. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/STAGING_RECEIPT.md` (`<= 25` lines) recording all 5 fixes, new `README.md` SHA-256, `15/15 SHA256SUMS OK`, `APROS=0/0`, `DRY_RUN_COMPLETE=PASS`.
