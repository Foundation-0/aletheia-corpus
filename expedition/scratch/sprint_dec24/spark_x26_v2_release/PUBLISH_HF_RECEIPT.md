# PUBLISH_HF_RECEIPT — Spark-X2.6-4B SphereMap-v2 Tier 2 (CUDA/Metal IH4)

- Live URL: https://huggingface.co/ahrazzle/Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4
- HF commit SHA: `1df7822565707ead570aa3baae7352e5581b071d`
- Live state: private=False, config=True, config.json in siblings (19), trackDownloads=True
- Files: 18 uploaded; local `sha256sum -c SHA256SUMS` = 17/17 OK, exit 0
- model.safetensors SHA-256: `c4f277d3641f18db399a2f04814163026f6a0563661842ac4941a91b010eb9c9` (GATE_SHA256=PASS)
- Collections added (same two as Dory-2.0-4B-SphereMap-v2-CUDA-Metal-IH4):
  - `ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768`
  - `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`
- Live read-back: Hub README.md byte-identical to staged card; `verify_apros_gate.py --dupes --strict` = 0 failures, 0 warnings (PASS, exit 0)
- All publish gates PASS (ROOT_CONFIG, LICENSE, README_FETCH, NO_PYCACHE, LEAK_SCAN, INTERNAL_IDS 17 files, SHA256SUMS, SHA256SUMS_COMPLETE 17 entries, SHA256); LIVE_CHECK=PASS
- WEIGHTS=0 confirmed in `spark_x26_v2_release/` (0 weight blobs); Tier 1 `tier1_ane_sm86/` NOT published (audit HOLD)
- Audit basis: `BLINDED_AUDIT_VERDICT_R2.md` = PASS_TIER2_HOLD_TIER1
- Artifacts: `PUBLISH_HF_SPARK_T2.log`, `run_publish_spark_t2_hf.sh`
