# Receipt W18-HF-ROADMAP (LPI-224) · read-only · nothing mutated on HF or GitHub
- Scope: 62 models / 434.792 GB / 23,060 downloads (23,504 across all 67 repos incl. datasets + space).
- DROP_IN_STANDARD: 14 models, 4.638 GB (1.07% of bytes) → 4,449 downloads (19.29%) = 959.3 DL/GB.
- CUSTOM_LOADER_WITH_GAIN: 46 models, 360.659 GB (82.95%) → 17,483 downloads (75.82%) = 48.5 DL/GB.
- POINTLESS_CUSTOM_OR_OVERSIZED: 2 models, 69.496 GB (15.98%) → 1,128 downloads (4.89%) = 16.2 DL/GB.
- Drop-in earns 19.8× the downloads/GB of custom-with-gain and 59.1× of pointless/oversized.
- 46-way split: KEEP_RESEARCH_BENCHMARK 28 (10,298 DL) · UPGRADE_TO_DROP_IN 12 (6,875 DL) · CANDIDATE_ARCHIVE_OR_CONSOLIDATE 6 (310 DL).
- Top-5 drop-in consumer flagship roadmap:
  1. Gemma-3-27B-it real GGUF: replace the 52.741 GB F16 with ~16.4 GB Q4 (24 GB) / ~13.2 GB Q3 (16 GB).
  2. Muse-Glimmer-1.5-30B GGUF/MLX: 17.83 GiB @ 24 GB / 12.97 GiB @ 16 GB / 6.48 GiB @ 8 GB.
  3. Qwen4-35B-A3B GGUF + vLLM compressed-tensors: ~17.5 GB Q4 @ 24 GB / ~10.9 GB @ 16 GB.
  4. Gemma-4-E2B-it GGUF/MLX: 8 GB tier, measured peak ≤ 7.2 GiB.
  5. Devstral-Small-2-24B GGUF/MLX: ~14.5 GB Q4 @ 24 GB / ~11.2–12.5 GB Q3/IQ4 @ 16 GB.
- Gate spec: 10 fail-closed rules (R1 effective-bpw truth … R10 manifest consistency) in report §4.
- Report: scratch/lpi206_ml_campaign/REPORT_W18_HF_CONSUMER_ROADMAP.md
