# STATUS: READY_FOR_STAGE1_GPU

Blueprint A is preregistered and its CPU checks passed. The GPU execution, measured Stage 1 gates, and empirical utility remain pending. Launch after the Blueprint B worker has released the GPU.

## Model and causal alignment

Qwen2.5-1.5B-Instruct, Apache-2.0, is pinned at snapshot `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. The config, tokenizer files, license, and BF16 checkpoint were SHA-256 verified against [stage1_a.json](stage1_a.json). Header inspection found 1,543,714,304 stored scalars. The backbone runs frozen in BF16 with KV cache disabled. Each layer receives one 128-position causal sequence per row, starting at position zero.

The 256 ByteLevel symbols are looked up directly in the frozen vocabulary. Their token IDs are a permutation of 0–255. Every input byte, including partial UTF-8 at either edge of a window, occupies exactly one position. At position `t`, the hidden state for bytes 0 through `t` scores the raw byte at `t+1`. This path uses the vocabulary mapping directly, bypassing BPE merges, normalization, and special tokens. The tied output rows are read from the checkpoint and permuted into raw-byte order. A tiny randomly initialized CPU Qwen fixture using the same causal forward API showed zero prefix change after suffix mutation.

The FP32 head adds `B diag(a) A h` to the fixed byte logits. Its two bias-free tensors have `8 × 1536 + 256 × 8 = 14,336` gradient parameters, or 57,344 bytes. Eight FP32 gains add 32 bytes while searching. The fixed policy emits the lowest-index maximum-logit byte when its softmax probability is at least 0.67. Correct, wrong, and abstaining positions earn +1, −2, and 0. The gains fold into `B` before the adapter is saved. NumPy FP32 is used for the shared head fit, calibration scoring, and deterministic CPU replay.

## Arms and decision

- All arms share a single 128-step fit, one ordered epoch of WikiText-2 train rows `[0,1024)` at batch 8 with FP32 AdamW. All gains start at one. Calibration uses WikiText-2 train rows `[1024,1152)`.
- `rsi_coord` proposes replacing one uniformly drawn coordinate with a different uniformly drawn grid value from `{0,.5,1,1.5,2}`. `uniform_search` proposes a fresh vector of eight independent uniform grid values. Both start from all ones and score one initial state plus 64 proposals on identical calibration positions. PCG64(420) pre-draws the coordinate, replacement, and full-vector arrays in that order. Both retain the incumbent unless `ΔU > 10⁻¹²`. `grad_only` reports the unsearched head as a descriptive reference.
- The local MIT RSI source at `a306a7b14051dbb2e2cb6b2c0077c185e070bad8` uses one-coordinate mutation in `rsi/core.py` and strict best-so-far acceptance and selective utility in `rsi/experiment.py`. This scaffold applies that operator to eight readout gains and follows Blueprint A's shared all-ones initialization for the uniform comparator. Credit goes to Matthew Chenoweth Wright. [RSI license](RSI_LICENSE.txt).
- Each frozen arm scores the exact 96 A rows for GSM8K, ARC-Challenge, and C4 en. The original checker reproduced `alternatives.json` byte for byte. The A runner separately reconstructed all locks and found zero shared 64-byte substrings across the WikiText-2 fit, calibration, and unused slices and the nine A/B/C study partitions. This check covers the frozen local dataset windows. [Input verification](checks/inputs.json).
- Promotion review requires macro paired ΔU ≥ 0.01, every study gain and its paired PCG64 bootstrap lower endpoint strictly positive (2,000 resamples, sorted index 49), every Δfalse ≤ 0.002, and every Δcoverage ≥ −0.01, against `uniform_search`. It also requires Post156 CAT on −U, TURTLE score ≥ 0.18 with at least three applicable positive lineages and zero vetoes, TURTLE `supported`, and lineage gate `accepted`. Finite state, matching hashes and budgets, zero partition overlap, cold logit equality (0.0, within 10⁻⁵), peak reserved VRAM ≤ 6.5 GiB, and elapsed time < 2,100 seconds are mandatory. Each study capture starts a fresh GPU process after freezing. CPU replay independently reloads the adapter, recomputes logits on the hash-bound captured features, and checks the complete logit hashes and per-row counts.

## RTX 3080 Laptop GPU budget

The hardware gate checks for exactly one visible CUDA device with at least 7 GiB total memory and logs the actual device name. The target has 8 GiB. The BF16 payload uses `1,543,714,304 × 2 = 3,087,428,608 bytes = 2.875392 GiB`. At batch 8 and context 128, one BF16 hidden tensor is 3 MiB, one BF16 MLP-width tensor is 17.5 MiB, and one FP32 12-head attention matrix is 6 MiB. GPU workers run only the backbone forward and reuse layer workspace. The tied vocabulary projection avoids a second resident embedding table, and the workers call the backbone directly to avoid materializing full-vocabulary logits.

Using the blueprint's 2.32 GiB runtime/workspace allowance (0.25 GiB for live tensors and temporaries plus 2.07 GiB for libraries, workspaces, and allocator headroom), the planning estimate is **5.195392 GiB**, 0.304608 GiB below the configured 5.5 GiB PyTorch allocator cap. The 6.5 GiB promotion gate checks the largest recorded `torch.cuda.max_memory_reserved()` across the serial GPU workers. Driver and CUDA context allocations can sit outside that PyTorch counter. The head's parameter, gradient, and two optimizer moment arrays total 224 KiB on host. The development feature cache is 864 MiB of host FP32, and each study feature receipt is 72 MiB plus its safetensors header. The preregistered time estimate is 1,440 rows at 1.25 rows/s plus 288 seconds for fitting, search, reload, and replay, or 24 minutes. VRAM and time estimates await measurement.

## CPU verification and preregistration hashes

| Verification | R4 result | SHA-256 |
|---|---|---|
| Dry-run `-I -B`, `-I -O -B`, `-I -B -W error` | 3/3 PASS, byte-identical, <0.11 s and <44 MiB RSS in all modes | `370a6c75be8f746a8aac9efac0d7bd4f7748b91cf74671f4135e1f52e2293da3` |
| Post156 fixtures in the same three modes | 3/3 PASS, byte-identical | `68296520c124ab08937a02e4bb95386e9c771523c985e0912abceea136aa32a3` |
| Frozen input and model metadata receipt | PASS | `13dd996cbfe1bd1fc0d62785c27bc204cdd04e33103ffa68e083f1e03055d143` |
| Config | `stage1_a.json` | `389dff38bb0ab9879b86bd3bd70851990b04ff7403fd3195f9de7bbaa367aca7` |
| Runner | `pilot_a_stage1.py` | `55d0a93f980711f91384ebd1c5eda30f9925205954cd235416e0c7b17a7005c5` |
| Raw config bytes followed by raw runner bytes | No separator | `4d00df84401bb900d8d9b7659443e4193ed3b33774cbe4929baa4a6fd165c548` |

All three dry-runs used the same NumPy head implementation, with one synthetic gradient step, both 65-call searches, the strict acceptance boundary, paired bootstrap, overlap rejection, and exact serialized reload. Post156 fixtures exercised CAT/TURTLE, transitive lineage aliases, duplicate votes, missing premises, ties, negative vetoes, and both safety bounds. Authored Python contains zero bare asserts. The before/after Expedition inventories of 1,344 weight files and symlinks were byte-identical. **WEIGHTS=0 new files**. [R4 measurements](checks/verification.json) · [Weight inventory receipt](checks/weights.json) · [SHA-256 manifest](SHA256SUMS_A).

## Future GPU launch

Run only after Blueprint B has released the GPU. The runner requires the external output directory to be fresh and writes all stage artifacts under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/`.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a &&
sha256sum -c SHA256SUMS_A &&
CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_a_stage1.py --stage1
```

After the stage writes its decision, the offline replay and individual study commands are available from the same directory. Study names are `gsm`, `arc`, and `web`.

```bash
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay_a.py --measured
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_a_stage1.py --study gsm
```

## Pending audit-log append

Paste this exact line into `verification/AUDIT_LOG.md` after the Blueprint B worker finishes.

> - **LPI-420 · Blueprint A Stage 1 preregistered · READY_FOR_STAGE1_GPU.** `scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/`. Config SHA-256 `389dff38bb0ab9879b86bd3bd70851990b04ff7403fd3195f9de7bbaa367aca7`, runner `55d0a93f980711f91384ebd1c5eda30f9925205954cd235416e0c7b17a7005c5`, raw config + runner `4d00df84401bb900d8d9b7659443e4193ed3b33774cbe4929baa4a6fd165c548`. CPU-only R4 3/3 dry-run `370a6c75be8f746a8aac9efac0d7bd4f7748b91cf74671f4135e1f52e2293da3` and Post156 fixtures 3/3 `68296520c124ab08937a02e4bb95386e9c771523c985e0912abceea136aa32a3`. Zero cross-partition 64-byte overlap, zero bare asserts, WEIGHTS=0 new Expedition weight files. GPU execution and empirical decision pending.
