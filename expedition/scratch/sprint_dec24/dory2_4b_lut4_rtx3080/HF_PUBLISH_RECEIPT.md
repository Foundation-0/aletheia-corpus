# HF Publish Receipt — Dory-2.0-4B-SphereMap-v3-LUT4

- Live HF URL: https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4 (public, private=False)
- Commit SHA: `468308a5d6c62af9058bc16b4104a6a7f95dda16`
- Remote LFS `model.safetensors`: SHA-256 `fdebde35d5d4942e4af790c4214005f9f4501c494e5aea45311981dba134c098`, 2,947,072,704 bytes — exact match to staged digest
- Root `config.json`: present in siblings, valid JSON, `model_type: dory2`, `architectures: [Dory2ForCausalLM]`; LIVE_CHECK trackDownloads=True, no untracked banner
- Pre-upload gates: `publish_hf_artifact.sh` all PASS (root config, license, README fetch, no pycache, leak scan, internal IDs, SHA256SUMS 20/20, `--sha256` match); local `sha256sum -c SHA256SUMS` 20/20 OK
- `apros` gate (`verify_apros_gate.py --dupes --strict`): staged README.md 0/0 PASS, FINDINGS.md 0/0 PASS, live README (fetched from Hub) 0/0 PASS and byte-identical to staged
- Collections updated (matching where the SphereMap-v2 siblings live): `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008` and `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768` — both confirmed to contain the repo
- kernels#52 comment: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8113911522 — draft gate 0/0 PASS before posting; live fetched comment gate 0/0 PASS, content identical to draft
- Staged dir: `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` (21 files uploaded, zero `.work/` / `__pycache__`)
