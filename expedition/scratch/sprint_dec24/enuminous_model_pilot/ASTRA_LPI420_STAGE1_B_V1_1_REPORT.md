# VERDICT: KILLED_STAGE1

**Treatment increased next-byte loss against both controls in all three studies.** Macro ΔNLL was **−0.006318366155028343 nats/byte**, below the required +0.005. All six gains and all six lower bounds were negative. Training completed, the resource and integrity checks passed, and the offline replay reproduced the decision. This result applies to the frozen Blueprint B pilot at seed 420.

## Held-out performance

Each study scored 256 distinct rows × 128 next bytes per arm. Lower NLL is better. Each Δ is the control NLL minus treatment NLL, averaged over paired rows. Each [49] is the zero-based 50th smallest of 2,000 paired row-bootstrap means. The study gain gⱼ is the smaller of its two gains. Macro ΔNLL is the unweighted mean of the three gⱼ values.

| Study | Treatment (1,0) | Plain (0,0) | Stale (0,1) | Δ plain | [49] plain | Δ stale | [49] stale | gⱼ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| GSM8K | 2.470190970 | 2.463193616 | 2.462678057 | −0.006997353 | −0.009035408 | −0.007512913 | −0.010004567 | −0.007512913 |
| ARC-C | 2.279546909 | 2.275017234 | 2.275045287 | −0.004529675 | −0.006422611 | −0.004501621 | −0.006839631 | −0.004529675 |
| C4 en | 2.579626728 | 2.576149880 | 2.572714217 | −0.003476848 | −0.005876157 | −0.006912511 | −0.009523495 | −0.006912511 |

The preregistered screen requires all six gains and all six [49] bounds strictly above zero. None passed. The lower bounds are screening statistics and do not establish significant harm.

## Measured Post156 Zoo and lineage

[Offline replay](zoo_replay_v1_1.py) with `--measured`, CUDA hidden, HF offline and one CPU thread verified the pinned Post156 revision `12907c58c851b70be7a4d9c62547b9feacfb6bfe`, inputs, checkpoint hashes, exact study records, summary and resource gates. Both the stage and [measured Zoo replay](checks_v1_1/measured.json) returned `KILL`. CAT used the following full and ablated NLLs. Stale is stored as `sham`.

| Study | Ablation | Full | Ablated | CAT penalty | Label |
|---|---|---:|---:|---:|---|
| GSM8K | Plain | 2.470190969761461 | 2.4631936163641512 | -0.00699735339730978 | removalHelped |
| GSM8K | Stale | 2.470190969761461 | 2.462678057141602 | -0.00751291261985898 | removalHelped |
| ARC-C | Plain | 2.279546908568591 | 2.2750172335654497 | -0.004529675003141165 | removalHelped |
| ARC-C | Stale | 2.279546908568591 | 2.2750452873297036 | -0.00450162123888731 | removalHelped |
| C4 en | Plain | 2.579626727849245 | 2.5761498799547553 | -0.003476847894489765 | removalHelped |
| C4 en | Stale | 2.579626727849245 | 2.57271421700716 | -0.006912510842084885 | removalHelped |

**TURTLE** scored **−0.2867269187620445** against ≥0.18. All 3 groups were applicable, with 0 positives (≥3 required), 3 negatives and 0 neutral. All three negative groups triggered the veto rule. The aggregate flag was `veto=true` and the label was `notSupported`. Promotion requires zero vetoes and `supported`. The [frozen decision](checks_v1_1/guard.stdout) records every group ID and polarity.

**Study lineage** returned `proposed` where `accepted` was required. The [source gate](../portal_enuminous/inbound_upgrades/lineage_applicability_gate.py) SHA-256 was `25dc2e74cad381168fed9a630c48f62e9756aa82022c70742ea08c0fc0863753`. All premises were verified and there were no unresolved splits. The three effective lineages remained separate (web, gsm, arc), with 0 qualifying lineages. [Full group IDs, gate output and telemetry](checks_v1_1/metrics.json) accompany the [independent arithmetic check](checks_v1_1/audit_metrics.py).

## Execution and verification

- The guarded offline command ran from 2026-12-29T04:03:55.463372935Z to 04:04:59.678469717Z. Bash measured **64.214 s wall** including guard and startup. Exit 0. The runner measured **62.32301735598594 s** against <1,140 s. The guard required 10 GiB available RAM and an idle GPU with a 1,400 s timeout.
- Both `start.json` and `freeze.json` recorded **NVIDIA GeForce RTX 3080 Laptop GPU** (8,192 MiB device capacity). PyTorch peak reserved was **0.181640625 GiB (186 MiB)** against ≤6.5 GiB. The fresh output directory was absent before launch. [The frozen file hashes](checks_v1_1/frozen.sha256) identify the three checkpoints and six JSON files in `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1`.
- External [NVML samples via nvidia-smi](checks_v1_1/nvml.csv) covered 64.045 s of the guarded run, including CPU scoring. The 129 readings averaged 52.08 W by time and peaked at 77.54 W. Trapezoidal integration yielded an estimated **3,335.37 J (0.92649 Wh)** of GPU energy over the sampled interval. No polling code entered the training loop.
- Each arm completed 1,024 AdamW steps, 3,072 total. The finite gradient norm guard passed. All frozen weights and NLLs were finite. The 8,192 training rows and three 256-row studies had **zero shared 64-byte fragments across partitions**.
- A [fresh CPU process](checks_v1_1/cold_reload.py) independently selected the rows from source, checked the freeze and safetensors metadata, strictly loaded all weights and recomputed cross-entropy using the pinned network definition without calling the runner's scoring functions. [All 2,304 row NLLs](checks_v1_1/cold.json) across nine arm/study pairs matched exactly, **max_abs_diff = 0.0**.
- **WEIGHTS=0** new `.pt`, `.pth`, `.safetensors` or `.bin` paths in expedition. Both inventories contained the same 1,344 files or symlinks with identical paths, sizes, mtimes and inodes. SHA-256 `b3d51de16c3e33f6ce8503397785abc8b32de54246efe592514bce2a575ecc49`.
- [GPU teardown](checks_v1_1/device.after) showed **2 MiB used, 0% utilization**, zero compute processes and fresh-process `torch.cuda.memory_allocated() == 0` bytes.

## Initial SOP-25 and SOP-27 diagnosis

The [v1.0 hardware fault](SOP27_WHY_PEEL_STAGE1_B_HW_GATE.md) was resolved. In v1.1 the current-lag signal lost even to the one-step stale signal. Stale slightly beat plain on GSM8K and C4 en and trailed it by only 0.0000281 on ARC-C. The result points to a problem with the timing or selectivity of this routing rule. A generic penalty for adding any successor bias would be harder to reconcile with stale's performance.

An exploratory [training-only probe](checks_v1_1/training_probe.py) repeated the step-0 diagnostic on the first shuffled batch, then held the trained treatment's block 1 head 1 queries and keys fixed and varied only the bias. Across 1,664 queries, current bias raised mean successor attention from 0.09205 to 0.13973 and next-byte-matching mass from 0.00774 to 0.01335. **88.23% of the extra mass went to nonmatching slots**, close to 88.65% at initialization. The [probe](checks_v1_1/probe.json) suggests the bias may displace useful context. Nonmatching bytes can still carry information, and this within-model probe cannot explain the entire loss gap between separately trained arms. It did not enter the verdict.

## Preregistration and exact changes

[Preregistered at 2026-12-29T04:03:42Z](checks_v1_1/preregistration.md) in the [audit log](../../../verification/AUDIT_LOG.md) before CUDA. The [v1.1 manifest](SHA256SUMS_v1_1) uses raw concatenation in the order shown.

| Artifact | SHA-256 |
|---|---|
| stage1_v1_1.json | `8f691ae2993af75d4900bd2aad9c3866931e5e02b113b8ff28b63e54157919bf` |
| pilot_stage1_v1_1.py | `fbd09cc0b1d56783ac34445eedc790d4b6e2dbcfaa3d95b94a78db2d69dd75d4` |
| zoo_replay_v1_1.py | `2372c719c17a3ce5ac55348fac88623365d0854ee79c53d0f4b98594bd1b6ed6` |
| Config + runner | `37e83965722bee312a9e2ff86986c5766b9833f1d201a6f045ec8eababbe4d72` |
| Config + runner + replay | `98c252e58a71b601e6912e622768e98e32478a7d6c1b3c0e93fd483fa03658c1` |
| SHA256SUMS_v1_1 | `7580e60f4966f99dde1be9578e67a9a2845deb59d81fab959556c144897f7354` |

[`diff -u pilot_stage1.py pilot_stage1_v1_1.py`](checks_v1_1/pilot_stage1.py.diff) produced **41 lines including headers and context, 4 hunks, 6 additions and 5 deletions**. Only the config hash and filename, single visible NVIDIA CUDA device gate (≥7 GiB), and device logging in start and freeze changed. The [config diff](checks_v1_1/stage1.json.diff) changes only the pinned output root. The [replay diff](checks_v1_1/zoo_replay.py.diff) switches only the runner import. Architecture, optimizer, hyperparameters, seed, steps, data, study locks, evaluation and decision rules stayed fixed. All 30 v1.0 manifest checks and the separate original report and manifest hashes passed before and after.

**R4 receipt qualification.** With CUDA hidden and HF offline, the specified venv's `-I -B`, `-I -O -B` and `-I -B -W error` dry runs produced identical bytes (SHA-256 `24e8352f778b1ef7e9d66a4c37d3350cb703a74882d4b930f4ba5b9b378514cf`), empty stderr and zero bare asserts. Raw equality with v1.0 `checks/normal.json` was impossible because the receipt records the changed file hashes and paths. The [byte check](checks_v1_1/verify_r4.py) reproduced v1.1 exactly from v1.0 after substituting only `config_sha256`, `script_sha256`, `model_source` and the three `future_models` paths. All scientific fields matched byte for byte.

Stage 2 was not started. No Hugging Face publication occurred. The independent CPU Why-Peel and cross-family blinded audit remain pending.
