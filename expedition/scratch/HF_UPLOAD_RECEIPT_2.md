# HF Upload Receipt — 2 Apache-2.0 CPU Micro-Models

Verified and published as a single agent under namespace `ahrazzle/...`. All four gates executed in order, fail-closed.

**Offline integrity:** `sha256sum -c SHA256SUMS` → all `OK` in both staging dirs; zero `__pycache__` / `.pyc` files.
**Content audit:** `license: apache-2.0` in YAML frontmatter and root `config.json` for both; non-empty `model_type` and `architectures`; zero internal tracking IDs, zero `/home/` or `/Users/` paths, zero secrets across all staged files.
**Publish:** both `publish_hf_artifact.sh` invocations exited 0 with `PUBLISH_HF_ARTIFACT_COMPLETE=PASS` (all gates `GATE_*=PASS`, `trackDownloads=True`).
**Live verification:** `huggingface_hub.HfApi().repo_info(..., repo_type="model")` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.

## 1. ahrazzle/aletheia-operator-fingerprint

- **Live URL:** https://huggingface.co/ahrazzle/aletheia-operator-fingerprint
- **Private:** `False`
- **Commit SHA:** `7a5c0e6bb14e8d8a72bf541fdd94b42322df0dbc`
- **Sibling files (7):**
  - `.gitattributes`
  - `LICENSE`
  - `README.md`
  - `SHA256SUMS`
  - `config.json`
  - `m3_operator_fingerprint_int8.json`
  - `operator_infer.py`
- `SHA256SUMS` entries + `SHA256SUMS` itself: complete, zero missing; `config.json` present in siblings.
- **Status: PASS**

## 2. ahrazzle/aletheia-steelman-lens

- **Live URL:** https://huggingface.co/ahrazzle/aletheia-steelman-lens
- **Private:** `False`
- **Commit SHA:** `09e933fe739408a8d09aec5f4f67892a57590f19`
- **Sibling files (7):**
  - `.gitattributes`
  - `LICENSE`
  - `README.md`
  - `SHA256SUMS`
  - `config.json`
  - `m4_steelman_lens_int8.json`
  - `steelman_infer.py`
- `SHA256SUMS` entries + `SHA256SUMS` itself: complete, zero missing; `config.json` present in siblings.
- **Status: PASS**

## Overall: PASS (2/2 repositories)
