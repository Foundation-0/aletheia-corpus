# ML Re-Entry Inventory (2026-12-18, H4-clean)

## Assigned Ledger IDs (confirmed in PI_INBOX.jsonl + PI_IDEAS_LEDGER.md)
- **LPI-141 (P710)**: Google Research Model Specializer — ALIVE
- **LPI-142 (P711)**: Thinking Machines Lab `inkling-2-mini-base` — ALIVE

## GPU / RAM Snapshot
- GPU: NVIDIA GeForce RTX 3080 Laptop GPU — 8192 MiB total, 7892 MiB free
- RAM: 31 GiB total, 12 GiB used, 18 GiB available

## aletheia-gpu venv (`[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu`)
- Python 3.12.16, PyTorch 2.15.0+cu132, transformers 5.24.0

## Local ML Repos (HEAD SHA, status)
- `expedition/publish/siliquant` @ d4c54e4 — clean
- `Projects/transverse-interp` @ e8dc896 — clean
- `Projects/weft-c11-port/src/weft` @ f8d948c — clean
- `Projects/holosphere` @ 7d5ab7f — clean
- Moissanite-Labs: present only as upstream data mirrors (optifab-*/astra-w1-aska), no local git repo

## HF Cache (`~/.cache/huggingface/hub`, 79G total; ~70 model repos + datasets)
- ahrazzle siliquant/specialized line: SiliGemma-1..4 (E2B/E4B variants), SiliQwen-1..4 (incl. 35B-A3B 4bit/FP8), SiliGoedel-V3/V3.2, SiliSphere(-2.0), SilInkling-1/2/2-Mini-FormA, siligemma4-31b-v2, silimistral-24b-v2, silimuse-30b-v2, silinemotron35-30b-v2, siligptoss-20b-v2, caelis-v1/v2, Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit, SiliNanbeige-4.3-3B-v2, Silqing(-2.0), Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw, gemma-4-31b-it-orthtriad-lora, muse-glimmer-30b-orthtriad-lora, holosphere-v4-monarch2-sm86-15m
- thinkingmachines: Inkling-2-Mini, Inkling-2-Small (relevant to LPI-142)
- Base/open models: google gemma-4-{E2B,E4B,26B-A4B,31B}-it, Qwen2.5/3.x/4-35B-A3B (+FP8), mistralai Devstral-Small-2-24B, Mistral-Small-4-119B, meta-models Muse-Glimmer-30B, openai gpt-oss-20b, nvidia Nemotron-3.5-Lightning-30B-A3B, Goedel-Prover-V2-8B/V3, unsloth Muse-Spark-Open-816B-A42B, shinmegamiboson Inkling-2-Mini-LookAtMyQuant-3.9
- Small/utility: SmolLM2-360M, Qwen2.5-0.5B/1.5B/3B, theta-200M/1B/3B, faster-whisper-{base,small}, multilingual-e5-small
- Note: per-repo dirs are mostly metadata stubs; bulk weights live in `blobs/` (79G total)
