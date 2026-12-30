# STATUS: READY_FOR_STAGE1_GPU

Blueprint A2 is preregistered and passed CPU verification. GPU execution and the promotion decision are pending. Launch only after Blueprint C releases the GPU.

## Model and calibration

The pinned base is Apache-2.0 Qwen2.5-1.5B-Instruct at snapshot `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. Its frozen BF16 backbone uses 256 direct ByteLevel vocabulary IDs in raw byte order. A 129-byte window yields 128 causal targets. Position `t` sees bytes through `t` and predicts byte `t+1`. Each window starts at position zero.

CPU preflight, every dry-run, and the future GPU entry path call the same `verify_base(full=True)` guard. It hashes the resolved checkpoint bytes before CUDA initialization. The recorded raw `weight_sha256` and the separately recorded `xet_blob_id` both equal `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` for this cache object. A CPU negative check changed the raw pin in memory and confirmed that preflight rejected it with Torch absent.

The bias-free head uses 57,344 FP32 parameters (224 KiB). Ordered FP32 AdamW trains it for 128 steps at batch 8 on WikiText-2 train windows `[0,1024)`. All temperatures and search decisions use WikiText-2 windows `[1024,1280)` (32,768 next-byte targets). The GPU run saves the calibration hidden states and aligned byte labels in `cal.features.safetensors`, then freezes all gains and temperatures before held-out feature capture. The utility is `(C − 2W)/N` at confidence ≥ 0.67.

- `base_T` and `grad_T` each fit a temperature on the 15-point grid with smallest-temperature tie-breaking. Each of the 20 paired PCG64 seeds runs 256 strict-improvement proposals for both single-coordinate RSI and fresh uniform vectors at the shared `T*_grad`. Each champion receives one grid refit. The freeze and study receipts retain utility at the shared temperature and after refit.
- `rsi_det` is the pinned deployable checkpoint. It greedily tries zeroing each coordinate in index order and then sweeps the four alternatives at each coordinate, committing the best strict improvement before moving to the next coordinate. Ascending grid order breaks ties. This uses 160 proposals plus one 15-point refit. The run also saves `rsi_seed0.safetensors`, `uniform_seed0.safetensors`, `grad_T.safetensors`, and `base_T.safetensors`. The adapters fold gains into `B` and store the fitted temperature.
- The single-coordinate operator follows Matthew Chenoweth Wright’s enuminous/RSI at `a306a7b14051dbb2e2cb6b2c0077c185e070bad8`. [MIT license](RSI_LICENSE.txt).

The coordinate scorer precomputes FP32 base logits and rank projections, then scores uncertain rows using a rank-one outer product. It certifies stable emissions and abstentions from the incumbent softmax log-odds margin and recomputes near-threshold rows using the full expression. The dense uniform scorer uses the same utility and temperature. At full calibration shape, 64 coordinate proposals took **0.081 s** on one worker and 64 dense uniform proposals took **1.352 s** on one worker. The complete 20-pair schedule, deterministic arm, and temperature fits took **34.50 s** on six workers with synthetic logits. Runtime with real WikiText projections depends on the number of positions close to the emission threshold. [Benchmark receipt](checks/benchmark.json).

## Held-out locks

Source order and window cuts follow the earlier blueprints. The lock skips every prior selected index and rejects candidates sharing any 64-byte substring with WikiText-2 windows `[0,8192)`, Blueprint B, Blueprint A1, Blueprint C, or earlier A2 selections. ARC-Challenge has 507 eligible distinct windows in its original test file. The eligible test remainder supplied 56 windows after exclusions. The remaining 72 came from the pinned validation file at the same dataset snapshot.

| Study | A2 rows | Scored bytes | SHA-256 of ordered 129-byte windows |
|---|---:|---:|---|
| GSM8K | 128 | 16,384 | `1ee56c8a682dd83111b32d958abeeac976e2144e4ab928c881af714bfcd87833` |
| ARC-Challenge | 128 | 16,384 | `e9dc7f44c754c444d8d055fef650640d917faef29fae3c6fe84da3be6ecc7cff` |
| C4 en | 128 | 16,384 | `ffdb14c079f67a5345bc803d01ae9ca7c3ce9eaf9449b26b1ff276c051a8597b` |
| **Total** | **384** | **49,152** | |

The real-input receipt covers **15 disjoint partitions with zero shared 64-byte substrings**. It includes 1,024 fit, 256 calibration and 6,912 unused WikiText-2 windows, plus 256 B, 96 A1, 96 C, and 128 A2 windows per study. A2 records each source artifact, window index, row SHA-256 and ordered partition SHA-256. [Preregistration](stage1_a2.json) · [Overlap receipt](checks/dry_normal.json).

## Promotion and resource gates

Both 20-seed mean `rsi_T` and deployable `rsi_det` must clear the decision. For each endpoint, the macro utility gain must be ≥ 0.005 versus both calibrated grad and 20-seed mean uniform, and positive versus calibrated base. Every study gain and sorted index 49 of its 2,000 paired PCG64 row-bootstrap gains must exceed zero against all three comparators. The row bootstrap averages over seeds first. At least 16 of the same 20 RSI seeds must beat both their paired uniform seed and calibrated grad on transfer macro utility. Per study, the false-emission rate may rise by at most 0.002 and coverage may fall by at most 0.01 versus uniform. The false-emission rate must stay level or fall versus grad.

Post156 CAT runs on negative utility for every endpoint and comparator. For each endpoint, the uniform contrast feeds the real Post156 TURTLE and lineage gate. Promotion review requires TURTLE ≥ 0.18, at least three applicable positive lineages, zero vetoes, label `supported`, and lineage status `accepted`. Finite state, zero overlap, cold-reload logit difference ≤ 10⁻⁵, peak reserved VRAM ≤ 6.5 GiB and elapsed time < 2,100 s also apply.

The target **NVIDIA GeForce RTX 3080 Laptop GPU** has 8 GiB. The future runner requires exactly one visible GPU with at least 7 GiB and logs the actual device name. The frozen checkpoint payload is 2.875392 GiB. Using Blueprint A1’s 2.32 GiB workspace and runtime allowance gives a planning estimate of **5.195392 GiB**, under the 5.5 GiB PyTorch allocator cap and the 6.5 GiB measured gate. The gate uses maximum PyTorch reserved memory across serial GPU workers. The time budget uses 1,664 rows at 1.25 rows/s and about 300 seconds for fitting, searches, validation and replay, for **about 1,631 s**. These are planning estimates.

## CPU verification and SHA-256

All checks used `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`. The dry-run performed model hashing and dataset verification against the real cache, with PyArrow for Parquet decoding and the safetensors NumPy API for serialization. Training, calibration and scoring used NumPy fixtures. Torch remained absent. The maximum rank-one logit difference was **1.9073486328125 × 10⁻⁶**, and serialized reload differed by **0.0**. The three dry-runs took **3.03–3.74 s**, with a worst RSS upper bound of **300,704 KiB**. The Zoo fixtures exercised actual pinned CAT/TURTLE and lineage code, including cloned votes, missing premises, aliases, negative vetoes, safety bounds, the deployable gate and the 16-seed boundary. The AST check found zero bare asserts. Both Expedition inventories contained 1,344 weight paths, with **WEIGHTS=0** new files. [R4 measurements](checks/verification.json) · [Weight inventory](checks/weights.json).

| Item | SHA-256 |
|---|---|
| `stage1_a2.json` | `6518943f0e700cd282d4dcaaa4e755fb6d35f047a1cf43a2a1051b46b8cf6ec5` |
| `pilot_a2_stage1.py` | `5dc7f472adc95f4949fb9d348e92a5596111aabbc22f031ed00f035e00fbb75b` |
| `zoo_replay_a2.py` | `3b34a1d7e4ae40eeb7800d350755ead9f5f8a952f81c57ce17b4a65ef1a98afd` |
| `RSI_LICENSE.txt` | `6277c0cd28e917f81bcddf8b6c5097ea0a52f3c91da01892c3701cd1ef001766` |
| Raw config bytes followed by raw runner bytes | `069220a0060aadd6f2d3d5f0a59f7208a415330187b8283444a926d3e36d4830` |
| Dry-run, byte-identical 3/3 in `-I -B`, `-I -O -B`, and `-I -B -W error` | `7fbea39030355ab5fed0781f42fcb7c71c35fd9d20972eedcc4b8b47cb88c4bb` |
| Zoo fixtures, byte-identical 3/3 in the same modes | `e54257d7cbb652269e2e0adea8eff5a830627c34a496e833cf5596ec1fd14cc7` |

## Future GPU launch

Run after Blueprint C releases the GPU. The runner creates the fresh external output root `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2/` and writes the freeze, adapters, feature receipts, measured replay and decision there.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2 &&
sha256sum -c SHA256SUMS_A2 &&
CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_a2_stage1.py --stage1
```

An independent replay can run from the same directory with CUDA hidden.

```bash
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay_a2.py --measured
```

## Pending audit-log append

> - **LPI-420 · Blueprint A2 Stage 1 preregistered · READY_FOR_STAGE1_GPU.** `scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/`. Config SHA-256 `6518943f0e700cd282d4dcaaa4e755fb6d35f047a1cf43a2a1051b46b8cf6ec5`, runner `5dc7f472adc95f4949fb9d348e92a5596111aabbc22f031ed00f035e00fbb75b`, raw config + runner `069220a0060aadd6f2d3d5f0a59f7208a415330187b8283444a926d3e36d4830`. CPU-only R4 dry-run 3/3 `7fbea39030355ab5fed0781f42fcb7c71c35fd9d20972eedcc4b8b47cb88c4bb` and Post156 fixtures 3/3 `e54257d7cbb652269e2e0adea8eff5a830627c34a496e833cf5596ec1fd14cc7`. 128 fresh rows per study, zero cross-partition 64-byte overlap, zero bare asserts, WEIGHTS=0 new Expedition weight files. GPU execution and empirical decision pending.
