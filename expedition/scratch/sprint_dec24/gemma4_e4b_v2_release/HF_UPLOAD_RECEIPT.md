# HF Upload Receipt: Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4

- Live URL: https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4
- Live commit SHA: 00d9ab40b09bafaaf614ff31adfd0f8e23bd1651
- private=False confirmed via HfApi().model_info(files_metadata=True)
- Root config.json confirmed on Hub (sibling present, Hub config non-empty, trackDownloads=True, no untracked banner)
- Live LFS SHA-256 (model.safetensors): e018cda0e2a955a26eef800cf4dee4f100f85b68404ec10829fb6cdbf5bfbbff, byte-for-byte match with local SHA256SUMS (size 5,631,805,476 bytes)
- Collection A (quantized LLMs): ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768, membership verified via get_collection (14 items, public)
- Collection B (flagships): ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008, membership verified via get_collection (18 items, public)
- Slug note: both collections were retitled on the Hub; the slugs above carry the same unique collection IDs as the former siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768 and siliquant-flagships-6b09fd348ec8b911eb469008 slugs. No literal siliquant-* collection exists (list_collections limit=100, 7 total).
- Live README.md verify_apros_gate.py --dupes --strict: 0 failure(s), 0 warning(s), exit 0; P2 typo fix ("an executed sieve loop") confirmed live; /tmp/live_gemma4_hf_readme.md cleaned up
- Local sha256sum -c SHA256SUMS: 13/13 OK (regenerated after the README typo fix; eval_r1_fused_receipt.json file_sha256 does not cover README.md or SHA256SUMS, so no receipt digest update was needed)
- Dry-run preflight: DRY_RUN_COMPLETE=PASS (all gates PASS); live run: PUBLISH_HF_ARTIFACT_COMPLETE=PASS, LIVE_CHECK private=False config=True config_json=True trackDownloads=True
- Published via publish_hf_artifact.sh with [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin first on PATH (never /usr/bin/python3) and CUDA_VISIBLE_DEVICES=""
