# STATUS: READY_FOR_STAGE1_GPU

Blueprint D passed CPU scaffold verification. Stage 1 GPU execution, measured promotion gates and the empirical decision are pending. The frozen BF16 runtime-folding gate is a qualification risk, described below.

## Frozen SHA-256

`sha256sum -c SHA256SUMS_D` verifies 23 entries, including this report. The manifest carries the report digest. The table covers the 22 scaffold files.

| File | SHA-256 |
|---|---|
| `NOTICES.md` | `d8e08b69f314b39d1682a945ee57126a0d199285e44f26576f8e7f4a3fb9ec15` |
| `QWEN_LICENSE.txt` | `832dd9e00a68dd83b3c3fb9f5588dad7dcf337a0db50f7d9483f310cd292e92e` |
| `RSI_LICENSE.txt` | `6277c0cd28e917f81bcddf8b6c5097ea0a52f3c91da01892c3701cd1ef001766` |
| `checks/ast_audit.json` | `b90f28acd1f2291fa9dc9af8b5721afc9b237af2b3aca95769c6e4630d76e67b` |
| `checks/audit_d.py` | `b4a4d10507036c6c5e9d2fc997554d3b9480e1cfabdcf5cb6135848de0026fc9` |
| `checks/cpu_runtime_smoke.json` | `6dfc193867f6e00f24f57d3caa02eea9ff8be322cb113a0d2ea931e3077f0945` |
| `checks/cpu_runtime_smoke.py` | `830aa63556f0f796d1fcff13709100699ddf7efd5b9dbba42d33d6adc0c49431` |
| `checks/dry_normal.json` | `6b463f5050c251d867da67f42992520256ab9ac238d2dd3b424e7719b8e0fd6c` |
| `checks/dry_optimized.json` | `6b463f5050c251d867da67f42992520256ab9ac238d2dd3b424e7719b8e0fd6c` |
| `checks/dry_werror.json` | `6b463f5050c251d867da67f42992520256ab9ac238d2dd3b424e7719b8e0fd6c` |
| `checks/measured_replay_smoke.json` | `dd98969da7039b8afa76ce94d0b55c7bf91d9fc0aa3f86753bc3d1688bb9b762` |
| `checks/measured_replay_smoke.py` | `9f8e4c83ae63f787ea1e8289c0abf063ccb282b29b940149e9fa8fdb6dd1d5be` |
| `checks/r4_receipt.json` | `b0f29f3a8c6f86b27417fc8a523f458bbccdd0bc4f9b7b68c0e174e20af05206` |
| `checks/verify_r4_d.py` | `75bafba64cf7e7dc4767d6e60b89aaeebb40753452acbec14f074cb60324547a` |
| `checks/zoo_normal.json` | `120ac92a3bb14c7bc3b9d6a4597f46605cb26e36455bf98a40563e89370309ab` |
| `checks/zoo_optimized.json` | `120ac92a3bb14c7bc3b9d6a4597f46605cb26e36455bf98a40563e89370309ab` |
| `checks/zoo_werror.json` | `120ac92a3bb14c7bc3b9d6a4597f46605cb26e36455bf98a40563e89370309ab` |
| `lock_partitions_d.py` | `9a887e3607c6acdf7d52b188bba219560920c07aa3277fac28e7fc2787e212e8` |
| `partitions_d.json.gz` | `f91c75299e7d6ecba7b2c38d82df37fb82562f09f7dc524c3965dbe50edb7921` |
| `pilot_d_stage1.py` | `3302d5e778f59f78abc28ae2af09ce54ff99f5b1716cbf5c9c0031acb5b87031` |
| `stage1_d.json` | `1dd78a1f92ba1515a291c016e5908b347069af700f88ec9b113ecaa2f0593465` |
| `zoo_replay_d.py` | `159cae361821a95dbd461d310c7c8c499b32c7e7c54646138ad77ced7b79ff56` |

Raw concatenation, `stage1_d.json` followed by `pilot_d_stage1.py` with no inserted bytes, SHA-256 `dfe05810dfd6ade61f70967be4189ec9ce2ef031c3658601a97e275066259ac8`.

The Qwen2.5-1.5B-Instruct snapshot is pinned to revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. The complete cached safetensors file verified at SHA-256 `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` and Xet object ID `46ea4ba5786759efecf127c64dee654df39a3f02fdeaafc67734a06574619467`. The safetensors header SHA-256 is `eac4d0168b061b8290204e7b5fffebb8a9fc122137656d41bb60d24b95706948`.

## CPU checks

R4 ran in fresh isolated interpreters with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`. Each suite produced byte-identical output in all three modes.

| Python flags | Dry-run SHA-256 | Post156 Zoo fixtures SHA-256 | Dry-run seconds | Dry-run peak RSS (KiB) |
|---|---|---|---:|---:|
| `-I -B` | `6b463f5050c251d867da67f42992520256ab9ac238d2dd3b424e7719b8e0fd6c` | `120ac92a3bb14c7bc3b9d6a4597f46605cb26e36455bf98a40563e89370309ab` | 2.327585 | 183568 |
| `-I -O -B` | `6b463f5050c251d867da67f42992520256ab9ac238d2dd3b424e7719b8e0fd6c` | `120ac92a3bb14c7bc3b9d6a4597f46605cb26e36455bf98a40563e89370309ab` | 2.329990 | 183724 |
| `-I -B -W error` | `6b463f5050c251d867da67f42992520256ab9ac238d2dd3b424e7719b8e0fd6c` | `120ac92a3bb14c7bc3b9d6a4597f46605cb26e36455bf98a40563e89370309ab` | 2.286027 | 183592 |

- Dry-run and Zoo fixtures each passed **3/3**. The dry run stayed below 10 s and 500 MiB with Torch absent. Post156 CAT, TURTLE and lineage fixtures used pinned `enuminous/efmw` revision `12907c58c851b70be7a4d9c62547b9feacfb6bfe`.
- The AST audit covered 58 runner functions and 16 Zoo verifier functions, including the GPU-only code. It found 0 unresolved name loads, 0 internal signature mismatches, 0 bare asserts and 0 subprocess-stdout JSON parsing hazards. The cold worker exchanges hashed JSON files and a hashed FP32 reference file. The Zoo child writes its decision to a JSON file.
- Both runner modes perform the same full-byte base preflight before Torch import. The corrupted-checkpoint control rejected the raw SHA-256 in both modes with Torch absent.
- The synthetic measured-ledger smoke test reconstructed 1,260 search calls, reproduced the completed decision, and rejected a modified export for SHA-256 drift. Torch stayed absent.
- **WEIGHTS=0.** The Expedition inventory contained 1,342 existing regular `.safetensors`, `.pt` or `.bin` files before and after verification, with identical paths, inode numbers, sizes and filesystem timestamps. A case-insensitive scan of these suffixes found no regular file or symlink with a change time after the original scaffold worker log was created.

## Partition provenance and zero overlap

The witness contains 17 logical locks. A2’s ARC lock combines 56 test rows and 72 validation rows. Resolving each A2 ARC row back to its source using the prior manifest and verifying its row hash gives 18 source partitions. An independent CPU check over the 18 groups found **0 shared 64-byte substrings** across groups. The dry run independently validated the frozen witness and reported zero overlap across logical locks.

| Source partition | Cached provenance | Rows | Raw witness SHA-256 | Shared 64-byte substrings |
|---|---|---:|---|---:|
| `A1_arc` | ARC-Challenge test | 96 | `f8fcc0e52136a5ee78b90994b7e2d00b2080e525390a271340767ae5e385276a` | 0 |
| `A1_gsm` | GSM8K main test | 96 | `38f977f3d8186d7e72c89ae5e2e554166f5cb5cc86119d3ff430a6fced49b555` | 0 |
| `A1_web` | C4 en validation shard 0 | 96 | `66ab9b52643c3718049cfec72ad991af1d18b4a42829326ba975e7f6ee08e7fd` | 0 |
| `A2_arc_test` | ARC-Challenge test | 56 | `547848f176379fd5a3607ccd6e1e61f8ec649a606397c30491674757beaeaf6a` | 0 |
| `A2_arc_validation` | ARC-Challenge validation | 72 | `0ba67f14f27fef544ced9dbce7b8d7e497e03f0d195403b149459a2bd3a6e711` | 0 |
| `A2_gsm` | GSM8K main test | 128 | `1ee56c8a682dd83111b32d958abeeac976e2144e4ab928c881af714bfcd87833` | 0 |
| `A2_web` | C4 en validation shard 0 | 128 | `ffdb14c079f67a5345bc803d01ae9ca7c3ce9eaf9449b26b1ff276c051a8597b` | 0 |
| `B_arc` | ARC-Challenge test | 256 | `554b2dc795141bf8a222fb08bb87e076dcbb92c6e05b0bde71a518231796a2a7` | 0 |
| `B_gsm` | GSM8K main test | 256 | `514d245241ce6c73e57e56f8c27f658056c11723daefc75b9e75ae5542a15288` | 0 |
| `B_web` | C4 en validation shard 0 | 256 | `e15bafd21c42ef3ff3744515257adde2038439110fa9bb8d08496c0914b62912` | 0 |
| `C_arc` | ARC-Challenge test | 96 | `212151293772d1bb9811d86b7fc2b8d69850e6995ad9e3cc72394272aea8c465` | 0 |
| `C_gsm` | GSM8K main test | 96 | `8d70c3537e1ded9b67417a85a648f22caee30e1f2ae050ee7d115c3737207af8` | 0 |
| `C_web` | C4 en validation shard 0 | 96 | `f8feef63a302df7e50de37b716a7c8e37efd5a64d0dc463b0aeafb5ad396da53` | 0 |
| `D_cal` | WikiText-2 raw validation | 32 | `98f854176b95d890483cd8801bd6cfda3ebf227dc200dfa127ef9ed6f5411188` | 0 |
| `D_gsm` | GSM8K main test | 96 | `30fd9edd1e3b1917a252fa6e33433e44304f1dd6a0b641b0431fc41fe22a3c9d` | 0 |
| `D_web` | C4 en validation shard 0 | 96 | `e2f388c171aa8ac0b345197d8eec6dabf7345d0aa35152b40ab1e5deefad2eca` | 0 |
| `D_wiki` | WikiText-2 raw test | 96 | `eb9fe4bf1188ffd3f62e26fd55c9a83f1a004fb8c05d9bc7b824050d25c1a8b0` | 0 |
| `prior_WT_train_union` | WikiText-2 raw train, shared prior lock | 8,192 | `c85bce116608747dd8b3f65fe7fa9377ab176b1710ccd2c5707e1ccc4fbbbecd` | 0 |

Blueprint D locks 32 calibration windows and 96 windows for each of the three held-out studies. Each window contains 128 tokens and 127 scored next-token positions. The calibration set contains 4,096 tokens, and the held-out studies contain 36,864 tokens in total. Source revisions, source SHA-256 digests, raw row indices, per-row hashes and token-array digests are in the frozen config.

The ARC-Challenge scan was exhaustive for the two cached splits. It found 1 eligible test row out of 1,172 and 2 eligible validation rows out of 299. The pinned cache contained test and validation only, so WikiText-2 raw test supplies the third study. The exhaustive GSM8K test scan found 576 eligible rows. WikiText-2 test supplied 96 of 100 eligible rows among the first 365 scanned, and C4 en validation supplied 96 eligible rows among the first 708 scanned.

## Folding and cold reload

The pinned header confirmed 56 bias-free projections across 28 layers. The NumPy FP32 linear folding test measured a maximum absolute difference of `3.5762786865234375e-07` against the `1e-6` bound. The tiny CPU Qwen2 smoke independently matched full-vocabulary KL/NLL against an FP64 reference to `3.4223410604484333e-07` max absolute error and passed cached decoding.

BF16 rounds at different points when multiplying the projection output and when multiplying the projection weights before the matrix multiply. The tiny CPU model measured `0.001953125` max absolute logit difference between those paths. The preregistered runtime-folding gate is `<= 1e-5`, so this fixture demonstrates a possible Stage 1 promotion failure even when the export reloads exactly.

The runner activates the folded candidate before writing its cold-reference logits. The child reloads the exported vanilla Qwen2 model with `trust_remote_code=False` and compares logits from the same prompt with `use_cache=False`. Both sides use folded BF16 weights, and the difference is measured in FP32. The fresh CPU subprocess measured **0.0** on the synthetic folded checkpoint against the separate `<= 1e-4` cold-reload gate. The 22-layer GPU result remains pending.

## GPU memory and wall-time budget

| Component | Byte calculation | Footprint |
|---|---|---:|
| Intact BF16 model payload retained during search | 1,543,714,304 parameters × 2 bytes | 2.875 GiB |
| Exported 22-layer BF16 tensor payload | 1,262,927,360 parameters × 2 bytes | 2.352 GiB |
| Maximum extra folded projection tensors during search | 22 × (1,536² + 8,960 × 1,536) × 2 bytes | 0.661 GiB |
| Exact calibration teacher logits on GPU | 32 × 127 × 151,936 × 2 bytes | 1.150 GiB |
| One held-out teacher study in CPU RAM | 96 × 127 × 151,936 × 2 bytes | 3.450 GiB |
| One BF16 logit tile and up to three FP32 metric buffers | 128 × 151,936 × (2 + 3 × 4) bytes | 0.254 GiB |

The listed search tensors sum to about 4.94 GiB. The remaining margin to the 6.5 GiB PyTorch reserved cap must cover forward activations, temporary tensors and allocator overhead. The runner requires one visible RTX 3080 Laptop GPU with at least 7 GiB total VRAM. Calibration uses inference mode, two 16 × 128 forward batches per score, no KV cache, and full-vocabulary metrics in 128-position tiles. Held-out teacher logits stream from CPU one tile at a time.

The search schedules 1,253 proposals plus seven initial scores, for 1,260 scoring calls. At the estimated 0.20–0.30 s per call, search would take 252–378 s. At 0.80 s per call it would take 1,008 s, leaving 1,092 s of the 2,100 s limit for other work. The runner logs the median of its first eight calls. End-to-end GPU time and allocator peak await measurement.

Pruning reduces parameters by 18.19% and BF16 KV-cache bytes by 21.43% at equal batch and context. The final decode cache at batch 1 and 256 positions is 7,340,032 bytes for 28 layers and 5,767,168 bytes for 22 layers. Stage 1 separately gates measured prefill and cached decode speedups at 1.15× each. The runner records timing, parameter count, safetensors size, peak reserved VRAM and NVML energy when available.

## Future guarded GPU launch

Append the pending preregistration line below before launch. The guard requires at least 10 GiB of available host RAM and an idle GPU. The runner creates the fresh external output root `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/` and exports `model_rsi_det_22l/` there.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d &&
sha256sum -c SHA256SUMS_D &&
CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2100 -- \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_d_stage1.py --stage1
```

After Stage 1 writes its completion receipt, replay the measured decision offline on CPU.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d &&
sha256sum -c SHA256SUMS_D &&
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay_d.py --measured
```

## Pending preregistration for verification/AUDIT_LOG.md

- **LPI-420 · Blueprint D Stage 1 preregistered · READY_FOR_STAGE1_GPU.** `scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/`. Config SHA-256 `1dd78a1f92ba1515a291c016e5908b347069af700f88ec9b113ecaa2f0593465`, runner `3302d5e778f59f78abc28ae2af09ce54ff99f5b1716cbf5c9c0031acb5b87031`, raw config + runner `dfe05810dfd6ade61f70967be4189ec9ce2ef031c3658601a97e275066259ac8`, partition witness `f91c75299e7d6ecba7b2c38d82df37fb82562f09f7dc524c3965dbe50edb7921`. CPU-only R4 dry-run 3/3 `6b463f5050c251d867da67f42992520256ab9ac238d2dd3b424e7719b8e0fd6c` and pinned Post156 Zoo fixtures 3/3 `120ac92a3bb14c7bc3b9d6a4597f46605cb26e36455bf98a40563e89370309ab`. 18 source partitions, zero shared 64-byte substrings, zero bare asserts and WEIGHTS=0 new Expedition weight files. Synthetic folded cold reload max absolute logit difference 0.0. GPU execution and empirical decision pending.
