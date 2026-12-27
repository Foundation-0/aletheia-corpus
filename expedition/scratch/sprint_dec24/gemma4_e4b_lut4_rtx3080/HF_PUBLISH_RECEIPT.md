# HF Publish Receipt: ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4

- Live URL: https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4
- Commit SHA: `836a746ce981e1435c1b9793098cadf1424fd690`
- Visibility: `private=False` (public, repo_type=model), verified via `HfApi.model_info`
- Files: 15 uploaded (14 in `SHA256SUMS` + `SHA256SUMS` itself); root `config.json` present in siblings
- Remote LFS `model.safetensors`: byte size `6476741268`, SHA-256 `cc8f76de231789fe530e5b5741d9040ecddea0ea6f7ec65d4cb622caff5ac66a` (exact match to staged)
- Pre-upload: `sha256sum -c SHA256SUMS` 14/14 OK; staged README apros gate 0/0 (`--dupes --strict`)
- Live Hub README downloaded to `/tmp/live_hf_gemma4_readme.md`: byte-identical to staged (SHA-256 `5133b4f5...a103`), apros gate 0/0 PASS
- Collections (both verified listing the model, item_type=model):
  - https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008 (20 items)
  - https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768 (16 items)
- kernels#52 comment: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8114999372
  - Draft gated 0/0 before posting; live fetched body re-gated 0/0 PASS
  - Once-per-thread footer omitted (thread already carries it); no duplicate references
- Tooling: `hf` CLI + `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1` throughout
