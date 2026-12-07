### Hugging Face Release Update — All 6 Apache-2.0 Specialist Micro-Models Live & Byte-Verified

All six CPU-resident INT8 advisory micro-models are now **publicly live on Hugging Face** under `ahrazzle/` with independent live-Hub verification (`2026-12-01T23:51Z`): **6/6 repositories public** (`private == false`), **37/37 artifact files byte-identical** to local release manifests, **`SHA256SUMS` parity verified** on live downloads, and **`apache-2.0` license parity** across `README.md`, Hub card metadata, and `config.json`.

| Repository | Live Commit SHA | Artifact Files | `SHA256SUMS` SHA-256 (Remote == Local) | License |
| --- | --- | --- | --- | --- |
| [ahrazzle/aletheia-homing-cx](https://huggingface.co/ahrazzle/aletheia-homing-cx) | `f1cfce9b77491100259b73e60386012840827c4a` | `7/7` (+ `.gitattributes`) | `dab8ab2bc42c58fab28f0f0fa11be08ff08c47fb2b7a62f6840e3292912e0cff` | `apache-2.0` |
| [ahrazzle/aletheia-vacuity-radar](https://huggingface.co/ahrazzle/aletheia-vacuity-radar) | `81c29e1fc8abb49cd41a6261b46f2e11ade6a667` | `6/6` (+ `.gitattributes`) | `f06f81356b423afeede4a7b8446644922099fe7a16bf6457ed28beddb5c332be` | `apache-2.0` |
| [ahrazzle/aletheia-operator-fingerprint](https://huggingface.co/ahrazzle/aletheia-operator-fingerprint) | `7a5c0e6bb14e8d8a72bf541fdd94b42322df0dbc` | `6/6` (+ `.gitattributes`) | `32e8db57663d3ec53f9723af06637201b6b4db5f10bb9b3f7484e2ad4a712786` | `apache-2.0` |
| [ahrazzle/aletheia-steelman-lens](https://huggingface.co/ahrazzle/aletheia-steelman-lens) | `09e933fe739408a8d09aec5f4f67892a57590f19` | `6/6` (+ `.gitattributes`) | `456036e09b827f86860e657a7689ca5e31045924cda89403b8e2e83e32e36e79` | `apache-2.0` |
| [ahrazzle/aletheia-lean-triage](https://huggingface.co/ahrazzle/aletheia-lean-triage) | `543e134056db8ed3eee30cb7ba6d88e5ff88f1bc` | `6/6` (exact) | `d6f731ac939b33bcdc1279dd8b4dd2fba28a9a58cb99205293870aa4a6696892` | `apache-2.0` |
| [ahrazzle/aletheia-harness-oracle](https://huggingface.co/ahrazzle/aletheia-harness-oracle) | `54e28cbf7d5c4d5916a7090d3e4f4ddf18f02f3b` | `6/6` (exact) | `d29170cccd18afec4d45cd47323f5af2fe8fe9325b87e63a9f0a13db882b8070` | `apache-2.0` |

#### Verification Summary
- **Integrity:** Every non-`.git*` file across all six repositories (`37/37`) was re-downloaded against its live `HEAD` revision SHA and verified byte-for-byte against each repository's `SHA256SUMS` manifest (`0` missing files, `0` size or hash mismatches).
- **License & Hygiene:** All six repositories expose `apache-2.0` consistently across model cards, Hub metadata, and `config.json`, with `0` safety or secret-hygiene findings.
- **Scope & Boundary:** All six checkpoints are compact CPU-resident INT8 advisory models (`0` GPU dependency) intended strictly for advisory triage and telemetry; deterministic verification and formal kernels remain authoritative.
