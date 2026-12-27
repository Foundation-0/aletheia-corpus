# STAGING RECEIPT: Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4
Target: `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/`
Repo: `ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4` | Date: 2026-12-26 | GPU: `CUDA_VISIBLE_DEVICES=""`
## File Count
16 files total (15 in SHA256SUMS + SHA256SUMS itself).
## SHA256SUMS
`sha256sum -c SHA256SUMS` = 15/15 OK. Sorted, covers all except SHA256SUMS.
## Gates
- APROS=0/0 (`verify_apros_gate.py README.md --dupes --strict`, exit 0)
- GATE_ROOT_CONFIG=PASS, GATE_LICENSE=PASS, GATE_README_FETCH=PASS
- GATE_NO_PYCACHE=PASS, GATE_LEAK_SCAN=PASS, GATE_INTERNAL_IDS=PASS (15 files)
- GATE_SHA256SUMS=PASS, GATE_SHA256SUMS_COMPLETE=PASS (15 entries), GATE_SHA256=PASS
- DRY_RUN_COMPLETE=PASS (exit code 0)
## Key SHA-256 Digests
- model.safetensors: `765fd241eac57cc950d6f2f145f63680252de85b74ec2256526f6990eca4af7d`
- qwen35_spheremap.py: `a8aae023286b58d44ed7e01a116df20e8bacf8b29050b93d27d3b62d00270216`
- README.md: `44784a9502862c4da042380d8728ca7c152de29cba4faa8db1771ba3f4962693`
- cliff_predictor_receipt.json: `5b236ad069ee0e28ebfdbeace76511eabe1ad4497e4e684a50e1812cd1e46df9`
## R1 README Audit Fixes (5)
1. "Out-of-sample" -> full-sample: all 32 down_proj layers, pre-specified predictors, no train/test split.
2. File-level bpw delta: -1.9557 -> -1.9556 (exact: 5.1685134939 - 7.1241554087).
3. Added 6th predictor: s1/median spectrum (s1_bulk, rho=-0.5165, p=0.0050).
4. P2 diagnostic: sequential FP32 unpack agrees (9), one_at_a_time also gives 9; quantization error, not kernel bug.
5. Tensor count: 829 total = 604 quantized (202 packed modules) + 225 source-precision.
Dry-run only. No upload.
