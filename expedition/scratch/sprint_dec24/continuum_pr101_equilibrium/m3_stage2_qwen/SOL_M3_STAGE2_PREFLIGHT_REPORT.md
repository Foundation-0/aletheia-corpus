# STATUS: READY_FOR_STAGE2_GPU

The runner, manifest and preregistration are frozen and passed R4 CPU verification. CUDA stayed hidden throughout. The checkpoint was checked by file metadata only, and only the tokenizer was loaded from the snapshot. The GPU runner, NVML telemetry and post-run GPU cleanup await their first hardware verification.

## Frozen snapshot and corpus

- Snapshot path is `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306`.
- Config matches Qwen2 with 28 layers, width 1536, 12 query heads, 2 KV heads, tied embeddings and BF16 checkpoint dtype. `model.safetensors` is **3,087,467,144 bytes** by stat. Config SHA-256 is `98d2ff8cc47488d08a2b0b3acf4eb99ef210779b42bd48605f6b8e36acdbf670`.
- The offline fast tokenizer has revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`, 151,665 vocabulary entries and vocabulary SHA-256 `e74cfd5f9489a9d3e2a5299a53f32977ea234b1f67a31d7a59aada070138fdae`.
- The manifest has 64 distinct WikiText-2 articles and 64 distinct CPython 3.12.16 standard-library files, split into 32 calibration and 96 test documents. It stores the exact 257 non-padding IDs per document and their hashes. It has zero cross-document windows and zero calibration/test overlap by document hash and input-window hash.
- `manifest_128_docs.json` SHA-256 is `01519e76da4a73a5429e74679e9c5585b75d183cd265745905f7fb6ac7408d8e`. An independent offline regeneration returned identical bytes.

## Track B parity and CPU verification

The standalone codec check compared the real Track B reference on 2,178 vectors. The LUT, normalized FWHT basis, all 45 midpoint probes, packed bytes, FP32 scales and binary64 decoded values matched exactly. The production path uses a fast forward FWHT and dense inverse. The CPU bit comparison applies to the tested fixtures. The paired bootstrap, sign test and Holm implementation also agreed with Track B when run using the original resample count and fixture inputs.

| Standalone parity output | SHA-256 |
|---|---|
| Concatenated LUT4 payload and FP32 scales | `4e480b672b3623b06e4e78619c38f8c19b4ddfc7f4f47aba73046351a09a1544` |
| Binary64 decoded values | `ca13872f711f928728a144f118c9840641ceb8ff1e8bd0e41339714b0ef90e9f` |
| Standalone parity stdout | `757d946d9b765e51870b1a93fc0479c72979d9100dd345dfcbe9feecc79842bc` |

Two retained LUT4 slots use **828 B/slot/token**, **1,656 B/token** and **423,936 B/window**. The single-slot 8-bit control uses **1,564 B/token** and **400,384 B/window**. The preregistration records transient tensor sizes and charges the three extra block evaluations for the lag.

The CPU run covered all nine arms, the projection and literal recurrence oracles, calibration and the directional diagnostic, chunked versus dense KL/NLL, both decision outcomes and atomic receipt writing. The random-weight Qwen2 adapter reproduced native Qwen logits bit-for-bit on CPU. The synthetic experiment produced zero nonfinites and correctly stopped when its directional ratios exceeded 0.2. Its timing checks used a deterministic clock.

| R4 flags | `--preflight-cpu` stdout SHA-256 | `--dry-run` stdout SHA-256 |
|---|---|---|
| `-I -B` | `4c5f5dab75e611f7bff8fa69d26dda61bdbae3d56848c349dc69a6eb640a8e13` | `413812cf6d6a0f4b1e6c6141815f41d0caa9756c16e7acb8613d9608dec5aec9` |
| `-I -O -B` | `4c5f5dab75e611f7bff8fa69d26dda61bdbae3d56848c349dc69a6eb640a8e13` | `413812cf6d6a0f4b1e6c6141815f41d0caa9756c16e7acb8613d9608dec5aec9` |
| `-I -B -W error` | `4c5f5dab75e611f7bff8fa69d26dda61bdbae3d56848c349dc69a6eb640a8e13` | `413812cf6d6a0f4b1e6c6141815f41d0caa9756c16e7acb8613d9608dec5aec9` |

R4 passed **3/3** for both commands. Outputs compared byte-identically with empty stderr. There are zero bare assertions, warnings or bytecode artifacts. `sha256sum -c SHA256SUMS` passed **5/5** files.

## Guarded launch for the next idle RTX 3080 slot

```bash
[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/expedition/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle -- env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/run_m3_stage2_qwen.py --run-gpu
```

The runner will write `STAGE2_M3_VERDICT.json` beside the preregistration.
