# HF Upload Receipt 3 — Aletheia CPU Micro-Models (Apache-2.0)

Date: 2026-12-01 · Namespace: `ahrazzle` (orgs=M-Labs) · Publisher: `publish_hf_artifact.sh` (all gates PASS, both runs exit 0, `PUBLISH_HF_ARTIFACT_COMPLETE=PASS`)

Pre-upload: `sha256sum -c SHA256SUMS` all OK in both staging dirs; zero `__pycache__`/`.pyc`; `license: apache-2.0` in YAML frontmatter and `config.json`; non-empty `model_type` + `architectures`; zero internal IDs, `/home/`/`/Users/` paths, or secrets; embedded `int8_sha256` matches README artifact digests.

Note: HF upload machinery auto-added `.gitattributes`; it was removed (no LFS blobs in either repo) so live siblings exactly equal `SHA256SUMS` entries + `SHA256SUMS`. Final HEAD SHAs below are post-cleanup. Live verification: `huggingface_hub.HfApi().repo_info(..., repo_type="model")` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`; every live file re-downloaded at HEAD and SHA-256 re-checked against staging `SHA256SUMS` (all match; live `SHA256SUMS` byte-identical).

## 1. ahrazzle/aletheia-lean-triage — PASS

- Live URL: https://huggingface.co/ahrazzle/aletheia-lean-triage
- private: False
- Commit SHA (verified HEAD): `543e134056db8ed3eee30cb7ba6d88e5ff88f1bc` (initial upload commit: `83615bbefd4a2acba6e3a6373dbfedfe6d77e0c7`)
- Siblings (exact match to SHA256SUMS + SHA256SUMS): `LICENSE`, `README.md`, `SHA256SUMS`, `config.json`, `lean_triage_infer.py`, `model_int8.json`
- `config.json` present: yes · `model_type=aletheia-lean-triage`, `architectures=["LeanTriageDenseMLP"]` · trackDownloads: True
- Live content SHA-256 vs staging SHA256SUMS: all 5 files match
- Status: **PASS**

## 2. ahrazzle/aletheia-harness-oracle — PASS

- Live URL: https://huggingface.co/ahrazzle/aletheia-harness-oracle
- private: False
- Commit SHA (verified HEAD): `54e28cbf7d5c4d5916a7090d3e4f4ddf18f02f3b` (initial upload commit: `ea38b9056bdb624153bc8b6beb12ffe249d3b57f`)
- Siblings (exact match to SHA256SUMS + SHA256SUMS): `LICENSE`, `README.md`, `SHA256SUMS`, `config.json`, `model_int8.json`, `oracle_infer.py`
- `config.json` present: yes · `model_type=aletheia-harness-oracle`, `architectures=["HarnessOracleDenseMLP"]` · trackDownloads: True
- Live content SHA-256 vs staging SHA256SUMS: all 5 files match
- Status: **PASS**
