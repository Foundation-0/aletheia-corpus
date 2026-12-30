# STATUS: READY_FOR_STAGE1_GPU

Blueprint E passed offline CPU preflight. The approved protocol is locked for an RTX 3080 launch. Model quality, promotion, peak GPU memory, throughput, and energy remain measurements for the live run.

## Partition lock

The deterministic offline rebuild matched `partitions_e.json.gz` byte for byte. A second pass reopened all 3,007 selected rows and windows, checked their raw digests and source indices, and found **zero shared contiguous 64-byte substrings** between E partitions or against the **17 historical locks** covering 10,240 rows. It used the unnormalized locked bytes.

| Partition | Rows or windows | Official source |
|---|---:|---|
| `train_math` | 1,000 | GSM8K train |
| `cal_math` | 24 | GSM8K train |
| `test_math` | 150 | GSM8K test |
| `train_sci` | 1,000 | ARC-Challenge train 500, ARC-Easy train 500 |
| `cal_sci` | 24 | ARC-Challenge validation 12, ARC-Easy validation 12 |
| `test_sci` | 150 | ARC-Challenge test 52, ARC-Easy test 98 |
| `train_code` | 373 | MBPP full train, screened from 374 rows |
| `cal_code` | 24 | MBPP full validation, screened from 90 rows |
| `test_code` | 150 | MBPP full test, screened from 500 rows |
| `cal_gen` | 16 | C4 English validation 8, WikiText-2 raw validation 8 |
| `test_gen` | 96 | C4 English validation 48, WikiText-2 raw test 48 |

The single Hugging Face cache pass downloaded both missing MBPP shards at pinned revision `4bb6404fdc6cacfda99d4ac4205087b89d32030c`. Build priority gives the 373 clean MBPP training rows first choice, then screens test and calibration against them. The approved C4 English validation source supplies disjoint calibration and held-out windows.

## Search and held-out evaluation

- **Stage 0.** Three specialist schedules total 440 optimizer steps. The joint run interleaves their exact microbatch exposure for another 440 steps.
- **Stage 1.** The 88 calibration items use length-sorted batches of eight within each domain. The global control exhausts the 125 combinations of the five gains from 0 to 1. The raw and orthogonal deterministic branches each run two bidirectional passes over all 42 coordinates, for 168 proposals per branch. Each of five RSI seeds and five paired uniform-control seeds visits every coordinate once per pass for three passes, giving 126 proposals per seed. The uniform control samples an alternative grid value uniformly at the scheduled coordinate. Both seeded families start at the same gains for each pair and use the strict feasible-incumbent rule. The ledger records **1,721 proposals and 1,731 trial calls** including starts and fixed controls. Repeated states reuse their score during the GPU run.
- **Stage 2.** All **17 arms** receive assistant-token NLL over all 450 task rows, generalization NLL/KL on all 96 windows, and Post156 replay. The deterministic arm represents the selected Rotation endpoint and the remaining ablation represents the other endpoint. Both Rotation trajectories stay in the frozen ledger. Greedy generation and the six chat prompts run for the teacher, joint, uniform merge, global, shuffle, deterministic RSI, and the best feasible RSI seed chosen on calibration. This gives **3,150 task prompts and 42 chat prompts**. Generation uses length-sorted, left-padded batches of eight and restores original row order for scoring.

The CPU provenance smoke directly calls Matthew Chenoweth Wright’s pinned `enuminous/RSI` upstream `hillclimb(Policy, Case, ...)` on synthetic cases. The approved 42-coordinate implementation adapts its single-coordinate mutation and strict-incumbent rule to model weight gains. It calls pinned `enuminous/efmw` Post156 CAT and TURTLE and applies the zero-veto feasibility rules to domain NLL gains and generalization KL. `NOTICES.md` and the upstream licenses record the attribution.

## Offline CPU verification

All CPU verification used `CUDA_VISIBLE_DEVICES=""` and `HF_HUB_OFFLINE=1`.

| MBPP reference set | Passed | Rate |
|---|---:|---:|
| Official full train | 373 / 374 | 99.73% |
| Locked `train_code` | 372 / 373 | 99.73% |
| Locked `cal_code` | 24 / 24 | 100% |
| Locked `test_code` | 149 / 150 | 99.33% |

Every set cleared the 98% sandbox gate. The original train failure was task 927 and the held-out failure was task 123. The observed failures stayed in their locked partitions.

The two-layer CPU Qwen smoke exercised 14 LoRA projections, activation checkpointing, and five assistant labels with 34 masked prompt tokens. Maximum FP32 merge error was `2.8312206268310547e-07`. The largest absolute Frobenius inner product was `7.979727989493313e-17`, the largest norm error was `1.3322676295501878e-15`, and the maximum dense-to-factored projection error was `1.1008422402813967e-09`. The vanilla safetensors cold reload reproduced the probe logits exactly with `trust_remote_code=False`. A separate CPU probe checked per-row NLL parity with individual inference, teacher self-KL, positive perturbed-model KL, and batched greedy generation parity.

The AST and Ruff audit covered **12 Python files, 155 functions, and 464 resolved internal calls** with zero undefined names, call-signature mismatches, or bare assertions.

The R4 modes `-I -B`, `-I -O -B`, and `-I -B -W error` used the pinned Python venv. Each entry point reproduced its stdout byte for byte and exited 0 in all three modes.

| Entry point | Parity | Stdout SHA-256 |
|---|---:|---|
| `pilot_e_stage1.py --dry-run` | 3/3 | `423f0cf8b81fb8ecf57b02df146657bfb1aa55a40a17ba4b1d00f5957258dc1e` |
| `measured_replay_smoke_e.py` | 3/3 | `12e5c6b73bab94acaa29d5ddd970b238756bfb29ed10cc4d5a0b65beb2c43f56` |
| `zoo_replay_e.py` | 3/3 | `acac59ba10f9eb547a935c1b5fc05ca5fe9c1874d1fd2884a1193a39b4e33daa` |

The synthetic Post156 replay reproduced decision SHA-256 `1f4720cabb5d50965e6e74bccd94a48e14cde33cd7073252f27920418bd3ef56` and rejected the operational negative control. With CUDA hidden, the live launch exited before importing the GPU worker or appending to the audit log. Measured replay refused to run before the first frozen GPU receipt existed.

**`WEIGHTS=0`** in `expedition/`. The 2,160 pre-existing suffix-matching paths reproduced inventory digest `89bf5386a28bd0ba25a95d779f1ff30ad7b8ed428c2373010d593105ce248800`. The full `verification/AUDIT_LOG.md` SHA-256 was `d16f94f64d50d347b576f25497844724d923a9557aa1a2c95b5042f857a809a1` both before and after verification. Both dry-run and live launch require `verify_base(full=True)`, exact source and partition pins, zero overlap, the passing MBPP reference receipt, and the workspace inventory. Live launch also takes the release lock and validates the pinned audit-log prefix under an exclusive audit lock before appending and importing the worker.

## RTX 3080 8 GB runtime budget

The pinned tokenizer produced the workloads below. FLOPs count two operations per multiply-add and use the pinned transformer and output-head geometry. The time ranges are planning scenarios tied to throughput assumptions.

| Stage | CPU-derived workload | Runtime budget |
|---|---|---|
| 0 · Training | 880 optimizer steps, 7,040 microbatches, 1,033,668 sequence tokens. About 8.13 PFLOP for transformer forward, recompute, and input backward, plus the output head and LoRA work. | About 9–13 min at 12–18 effective TFLOP/s with training overhead. |
| 1 · Search | 16,368 padded positions per trial across math 7,432, science 2,992, code 3,896, and general text 2,048. The head scores 6,906 positions per trial. About 79.8 PFLOP over 1,731 trial calls before reuse and patch/KL overhead. | About 20–25 min at roughly 53–67 effective TFLOP/s for the dense work, with reuse offsetting some overhead. At 45 TFLOP/s the dense work alone is about 30 min. |
| 2 · Held-out | About 3.68 PFLOP for scoring 17 arms. Seven arms generate over 3,150 task prompts and 42 chats. Task caps allow 554,400 generated tokens, with roughly 237,300 at assumed mean lengths of 128 math, 2 ARC, and 96 code tokens. | About 8–12 min with 400–650 aggregate decoded tokens/s and time for held-out scoring, sandbox checks, and export. |

The end-to-end budget is **about 40–50 min** at the target throughputs with a **3,600 s cutoff**. The launch records actual stage times and patch timings. Base BF16 weights, the projection shadow, and four FP32 factor sets total approximately 5.59 GiB for patching, leaving about 1.41 GiB under the 7.0 GiB gate for activations, KV cache, and allocator overhead. Teacher KL logits are kept in CPU memory and occupy about 0.57 GiB on calibration and 3.45 GiB on held-out.

## Checkpoints and GPU launch

Under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/`, Stage 0 atomically commits `adapters/*.pt` with hashes in `adapters_e.json`. Stage 1 writes `freeze_e.json` with the calibration proposals, selected representations and seven generation arms. Stage 2 commits progress after each completed arm and writes `evidence_e.json` with all observations and transcripts. Each checkpoint is bound to the relevant pins and predecessor hashes. The decision is published only after byte-identical replay in an isolated CPU process.

Use the same launch command to resume. It validates and reuses completed stages. `--stage0-train`, `--stage1-search`, and `--stage2-eval` also work individually with their prerequisite checkpoints. The CPU checkpoint smoke interrupted Stage 0 after one adapter commit and confirmed that resume trained only the remaining adapters.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e
CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1 \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_e_stage1.py --run --timeout 3600
```

After a GPU run, use `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay_e.py --measured` from the same directory to reproduce the published decision.

## Pins and receipts

`SHA256SUMS_E` covers the 12 Python files, both lock files, this report, and the licenses and notices. The dataset and operator hashes are pinned in `stage1_e.json`. CPU receipts are under the release directory in `cpu_smoke/`, with `mbpp_reference_e.json` one directory above.

| Artifact | SHA-256 or revision |
|---|---|
| `stage1_e.json` | `787e99388c02011c2d480abc1ec418cb0b5babbc607ebb75ca3a13b503e6030d` |
| `partitions_e.json.gz` | `13c980f30bff3c71472ec028200f13460820210ff6002f40df9ac35043f4c59e` |
| `model.safetensors` | `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` |
| `base safetensors header` | `eac4d0168b061b8290204e7b5fffebb8a9fc122137656d41bb60d24b95706948` |
| `base snapshot revision` | `989aa7980e4cf806f80c7fef2b1adb7bc71aa306` |
| `MBPP reference receipt` | `b187823bda20ec4629990ab76647f3f309fd2d6b758dbc50c929a664417ffb0b` |
| `R4 receipt` | `8907da7cd0dd0b762983b7e2dc1dd54332b9836a5b4cefdc56c44080ebf66684` |
| `base/LICENSE` | `832dd9e00a68dd83b3c3fb9f5588dad7dcf337a0db50f7d9483f310cd292e92e` |
| `base/config.json` | `98d2ff8cc47488d08a2b0b3acf4eb99ef210779b42bd48605f6b8e36acdbf670` |
| `base/generation_config.json` | `e558847a8b4402616f1273797b015104dc266fe4b520056fca88823ba8f8ebe6` |
| `base/merges.txt` | `599bab54075088774b1733fde865d5bd747cbcc7a547c5bc12610e874e26f5e3` |
| `base/tokenizer.json` | `c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539` |
| `base/tokenizer_config.json` | `5b5d4f65d0acd3b2d56a35b56d374a36cbc1c8fa5cf3b3febbbfabf22f359583` |
| `base/vocab.json` | `ca10d7e9fb3ed18575dd1e277a2579c16d108e32f27439684afa0e10b1440910` |
| `rotation revision` | `5028a6751e389916daef0bcc6ad3fbae7f06121c` |
| `rsi revision` | `a306a7b14051dbb2e2cb6b2c0077c185e070bad8` |
| `zoo revision` | `12907c58c851b70be7a4d9c62547b9feacfb6bfe` |
| `ROTATION_LICENSE.txt` | `492ade3b3ac54e850889ef5b08e3d1710cb45560a1813fb46c5e7fca6d2fc8c8` |
| `RSI_LICENSE.txt` | `6277c0cd28e917f81bcddf8b6c5097ea0a52f3c91da01892c3701cd1ef001766` |
| `EFMW_LICENSE.txt` | `e52e910d00ebbdbe13ab378f0f2973612a66ca5dcff6d3934ec2391a89857a68` |
| `Post156 lineage gate` | `25dc2e74cad381168fed9a630c48f62e9756aa82022c70742ea08c0fc0863753` |

| Current dataset shard | Raw-byte SHA-256 |
|---|---|
| `arc_challenge_test` | `62f03257e737aed263f55c6abf87c7bb0028a44a6bdd2a26eb1279eb42c1d1e9` |
| `arc_challenge_train` | `e488c1587ffdcfc8443f916c53488a95cd471c5790e0746c6bfe4cecf20962cb` |
| `arc_challenge_validation` | `395a5c88d1580d69855fbaee9450270578df1ad5af6259771cd0a42c20e99f05` |
| `arc_easy_test` | `4160597d618ae851c7eb04e281574f3f654776216ac6b6641588d64527b47177` |
| `arc_easy_train` | `b315db8a4be597dc7daa50a4e70d48dd7c990c32085629e6ccd8c926beaa80b5` |
| `arc_easy_validation` | `ed890ff1e4cef7a7140d3a30dcea3ed2c9d467c6458f447ad9ef0176d8dcbb74` |
| `c4_validation` | `1f25b6af12da84115301d4ee93ea5246c8fea5bb4a2008472794d95b917cc97f` |
| `gsm_test` | `ee7b8da9e381df27b9e3f7758a159ab2bdaa4dbaa910546cbbc47e0cb44e4f59` |
| `gsm_train` | `ea82612ea9582142387730c793eb67d3b12849002bc0b7fa6f8efafa7351419d` |
| `mbpp_test` | `566fd53060ffba5766dace1d1e2f4c38906781526de222b0dfbdbc325b696c77` |
| `mbpp_train` | `09d125ca31edacb7800be8c67c45abff618faf0214ff551291817d06bdb914ae` |
| `mbpp_validation` | `3f0ec060987432d99fe8fb409d31e6c67445b208a01741c5583517c80a10fe80` |
| `wiki_test` | `5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91` |
| `wiki_validation` | `204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c` |
| WikiText-2 raw train (historical only) | `e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7` |
