# Hugging Face Live-Hub Verification Receipt — 6 Aletheia Specialist Micro-Models

- **Verification Timestamp (UTC):** 2026-12-01T23:51Z
- **Namespace:** `ahrazzle` (public Hugging Face Hub)
- **Overall Verdict:** **PASS (6/6 repositories verified live)**
- **Verification Harness:** Independent read-only live audit via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` using `huggingface_hub.HfApi().model_info(..., files_metadata=True)` and `hf_hub_download(..., revision=<live_sha>, force_download=True)` against local staging tree `$HOME/hf-releases/hf-publish/<name>/` and uploader receipts `HF_UPLOAD_RECEIPT_{1,2,3}.md`.

## Consolidated Live Verification Table

| Repo URL | Uploader CLI/Model | Live Commit SHA | File Count | `private` | Remote-vs-Local `SHA256SUMS` Match | Safety Scan |
| --- | --- | --- | --- | --- | --- | --- |
| https://huggingface.co/ahrazzle/aletheia-homing-cx | `vibe` (`HF_UPLOAD_1_VIBE.json`, Receipt 1) | `f1cfce9b77491100259b73e60386012840827c4a` | 7/7 (+1 `.gitattributes`) | `False` | PASS (byte-identical) | PASS (0 hits; `apache-2.0`) |
| https://huggingface.co/ahrazzle/aletheia-vacuity-radar | `vibe` (`HF_UPLOAD_1_VIBE.json`, Receipt 1) | `81c29e1fc8abb49cd41a6261b46f2e11ade6a667` | 6/6 (+1 `.gitattributes`) | `False` | PASS (byte-identical) | PASS (0 hits; `apache-2.0`) |
| https://huggingface.co/ahrazzle/aletheia-operator-fingerprint | `vibe` / GLM (`HF_UPLOAD_2_VIBE_GLM.json`, Receipt 2) | `7a5c0e6bb14e8d8a72bf541fdd94b42322df0dbc` | 6/6 (+1 `.gitattributes`) | `False` | PASS (byte-identical) | PASS (0 hits; `apache-2.0`) |
| https://huggingface.co/ahrazzle/aletheia-steelman-lens | `vibe` / GLM (`HF_UPLOAD_2_VIBE_GLM.json`, Receipt 2) | `09e933fe739408a8d09aec5f4f67892a57590f19` | 6/6 (+1 `.gitattributes`) | `False` | PASS (byte-identical) | PASS (0 hits; `apache-2.0`) |
| https://huggingface.co/ahrazzle/aletheia-lean-triage | `opencode` (`HF_UPLOAD_3_OPENCODE.json`, Receipt 3) | `543e134056db8ed3eee30cb7ba6d88e5ff88f1bc` | 6/6 (exact; no `.gitattributes`) | `False` | PASS (byte-identical) | PASS (0 hits; `apache-2.0`) |
| https://huggingface.co/ahrazzle/aletheia-harness-oracle | `opencode` (`HF_UPLOAD_3_OPENCODE.json`, Receipt 3) | `54e28cbf7d5c4d5916a7090d3e4f4ddf18f02f3b` | 6/6 (exact; no `.gitattributes`) | `False` | PASS (byte-identical) | PASS (0 hits; `apache-2.0`) |

> Note: Exact CLI `--model` flags are not emitted inside the saved JSON transcripts (`HF_UPLOAD_1_VIBE.json`, `HF_UPLOAD_2_VIBE_GLM.json`, `HF_UPLOAD_3_OPENCODE.json`); the table reports the verified uploader CLI and transcript tag without extrapolation.

## Cryptographic `SHA256SUMS` & Receipt Parity

| Repository | Receipt SHA Match | `SHA256SUMS` SHA-256 (Remote == Local) | All Non-`.git*` Files Byte-Verified | License (`README.md` / Hub `card_data` / `config.json`) |
| --- | --- | --- | --- | --- |
| `ahrazzle/aletheia-homing-cx` | Exact (Receipt 1) | `dab8ab2bc42c58fab28f0f0fa11be08ff08c47fb2b7a62f6840e3292912e0cff` | 7/7 (0 mismatches) | `apache-2.0` / `apache-2.0` / `apache-2.0` |
| `ahrazzle/aletheia-vacuity-radar` | Exact (Receipt 1) | `f06f81356b423afeede4a7b8446644922099fe7a16bf6457ed28beddb5c332be` | 6/6 (0 mismatches) | `apache-2.0` / `apache-2.0` / `apache-2.0` |
| `ahrazzle/aletheia-operator-fingerprint` | Exact (Receipt 2) | `32e8db57663d3ec53f9723af06637201b6b4db5f10bb9b3f7484e2ad4a712786` | 6/6 (0 mismatches) | `apache-2.0` / `apache-2.0` / `apache-2.0` |
| `ahrazzle/aletheia-steelman-lens` | Exact (Receipt 2) | `456036e09b827f86860e657a7689ca5e31045924cda89403b8e2e83e32e36e79` | 6/6 (0 mismatches) | `apache-2.0` / `apache-2.0` / `apache-2.0` |
| `ahrazzle/aletheia-lean-triage` | Exact (Receipt 3) | `d6f731ac939b33bcdc1279dd8b4dd2fba28a9a58cb99205293870aa4a6696892` | 6/6 (0 mismatches) | `apache-2.0` / `apache-2.0` / `apache-2.0` |
| `ahrazzle/aletheia-harness-oracle` | Exact (Receipt 3) | `d29170cccd18afec4d45cd47323f5af2fe8fe9325b87e63a9f0a13db882b8070` | 6/6 (0 mismatches) | `apache-2.0` / `apache-2.0` / `apache-2.0` |

## Independent Check Summary

1. **Uploader Receipts Checked:** `HF_UPLOAD_RECEIPT_1.md`, `HF_UPLOAD_RECEIPT_2.md`, and `HF_UPLOAD_RECEIPT_3.md` all present and complete; every live Hub HEAD commit SHA matches its corresponding uploader receipt.
2. **Public Availability:** All 6 repositories exist on Hugging Face Hub with `private == False`.
3. **100% File & Byte Parity:** All 37/37 non-`.git*` files across the 6 repositories match `$HOME/hf-releases/hf-publish/<name>/` exactly (0 missing remote files, 0 unexpected non-`.git*` remote files, 0 Hub blob-size/LFS mismatches, and 37/37 live-downloaded files byte-identical to local staging and passing local `SHA256SUMS` verification).
4. **License & Content Safety:** Every live `README.md` YAML frontmatter, Hub `card_data.license`, and `config.json` reports `apache-2.0`. Regex scan across all live `README.md`, `config.json`, code, weight JSON, and `LICENSE` files found 0 internal tracking identifiers, 0 host home paths, and 0 forbidden artifacts.
