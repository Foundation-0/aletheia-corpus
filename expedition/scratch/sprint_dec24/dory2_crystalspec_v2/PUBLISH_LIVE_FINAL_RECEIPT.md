# Dory 2.0-4B CrystalSpec v2 live release

- [Public Hugging Face model](https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-v2)
- Hub commit `816e5e58d4e57f283e4443b002bd2da5d6e88896`
- `private=False`, `gated=False`, `trackDownloads=true`

- 19 live files (18 release files plus Hub `.gitattributes`)
- All 17 manifest digests matched. Both weight digests matched Hub LFS metadata.
- `model.safetensors` SHA-256 `7aebf7282e49a1d4a6a45824789180451a04009e474216f8baf4490edc226838`
- Live `README.md` passed `apros --dupes` with 0 failures and 0 warnings. Card YAML and tags verified.

- Root config, OpenMDW-1.1 license, tokenizer and checksum manifest verified.
- Zero Dory weights in the release scratch directory. Zero new or modified workspace weight files.
- CPU-only publication and audit with `CUDA_VISIBLE_DEVICES=""`. Zero GPU use and zero `lake build`.
