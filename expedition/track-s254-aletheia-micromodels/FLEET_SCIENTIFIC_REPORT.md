# Unified Scientific Dossier — Aletheia Clean-Room CPU Micro-Model Fleet (`M1`–`M6`)

- **Track / Experiment:** Track S254 / `EXP-Q122` (Neuro-Symbolic Specialist Automation of Coordinator Functions)
- **Preregistration Anchor:** `track-s254-aletheia-micromodels/PREREG_M1_M6.md` (`sha256: 2197ffde8e2e2ac6a7ed0ed03f12a6da727868845d68eb9a9c0d188b3d68cc76`, frozen 2026-12-01 prior to any M1 training)
- **Date:** 2026-12-01 · **License:** Apache-2.0 (clean-room implementations on anonymized internal telemetry, audit ledgers, and proof corpora; zero third-party weights)
- **Hardware & Isolation Envelope:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU / `0` VRAM, `WEIGHTS=0` / `ELF=0` in `expedition/`; all sealed binaries and frozen corpora live exclusively under `$HOME/hf-releases/aletheia-micromodels/`)
- **Law-4 Novelty Classification:** **`N0`** (default — every underlying neural, quantization, and routing primitive is established prior art; contribution is verified, fail-closed clean-room neuro-symbolic composition under strict Tier-0 symbolic veto)
- **Tier-0 Authority Boundary (Fleet-Wide Invariant):** Every micro-model `M1`–`M6` is **strictly advisory only**. Deterministic Tier-0 gates (`hooks/hygiene_core.py` H1–H4, `host_resource_guard.py`, `aletheia audit-check` / `mutate` / `gate-v2`, `lake env lean` + `#print axioms`, pre-parse `SHA256SUMS` verification, `O_NOFOLLOW` bounded I/O) remain the sole accept/block authority with **0 bypasses**.

---

## 1. Executive Summary

We designed, preregistered, trained, ablated, quantized to INT8, and independently audited a **6-model CPU-resident specialist micro-model fleet** spanning the operational loop of an autonomous scientific verification swarm:

1. **`M1` (`aletheia-homing-cx`):** Causal early-warning failure/drift predictor over live worker telemetry trajectories (wired live into `ext_worker_run.py` and `aletheion-worker-radar`).
2. **`M2` (`aletheia-vacuity-radar`):** Multi-class code/proof vacuity detector (12 adversarial vacuity classes + line-span localization + abstention).
3. **`M3` (`aletheia-operator-fingerprint`):** Domain-stripped contrastive operator similarity scorer engineered against Law-5 lexical smuggling (`SOP-19` / `SOP-22`).
4. **`M4` (`aletheia-steelman-lens`):** Dual-stream `(claim, evidence)` classifier separating Law-2 prototype friction from real structural obstruction and Law-5 scope inflation.
5. **`M5` (`aletheia-lean-triage`):** Pre-prover Lean 4 theorem difficulty, tactic-family, proof-length, and prover-routing triage model.
6. **`M6` (`aletheia-harness-oracle`):** Multi-head task-lane router, semantic/disguised H4 ML-policy risk scorer, and compute-budget predictor.

### Fleet-Wide Headline Aggregates (100% Verbatim from Sealed Artifacts)

| Aggregate Metric | Sealed Fleet Value | Notes / Verification Basis |
| :--- | ---: | :--- |
| **Sealed Specialist Models** | **6 / 6** (`M1`–`M6`) | Strict sequential build order `M1 -> M6`; zero test-set retuning |
| **Combined Promoted Parameters** | **2,116,343** | `20,481 + 667,215 + 502,764 + 599,560 + 239,242 + 87,081` (~38× below prereg ~75–100M ceiling) |
| **Combined INT8 Weight Size** | **2,589,997 B (`2.4700 MiB`)** | **`2,609,813 B` (`2.4889 MiB`)** including M1's optional `19,816 B` C11 `libhoming_cx.so` kernel |
| **CPU Inference `p50` Range** | **`0.2021` – `3.0611 ms`** | M1 full-20-step (`0.0174 ms` single-step) to M2; sequential sum across all 6 = **`4.9300 ms`** |
| **CPU Inference `p99` Range** | **`0.2096` – `7.2306 ms`** | M1 full-20-step (`0.0193 ms` single-step) to M2; sequential sum across all 6 = **`11.4566 ms`** |
| **Combined CPU Training Wall** | **`131.94 s`** (`~2.2 min`) | `22.05 + 35.95 + 15.49 + 9.20 + 41.64 + 7.61 s` (M4 adds `0.285 s` tensorization); **0 GPU seconds** |
| **FP32↔INT8 Max Prob/Score Drift** | **`0.000861` – `0.014547`** | All 6 models well inside predeclared parity gates (`<= 0.015` / `<= 0.03` / `<= 0.05`); agreement `0.9990–1.0000` |
| **Isolated Verification Tests** | **194 tests (`×3 -I` = 582 runs)** | `-I -B`, `-I -O -B`, `-I -B -W error` across all 12 test suites + M1 C11 ASan/UBSan; **0 bare `assert`s** |
| **Sealed `SHA256SUMS` Artifacts** | **36 / 36 OK** | Every release directory verified via `sha256sum -c SHA256SUMS` |
| **Blinded External Audits (0 Claude)** | **6 / 6 R1 → R2 Completed** | M1 R2-closed (`S254-M1-R2-CLOSED`); M2/M3/M4/M5 R2 `PASS`; M6-v2 dual-family R2 P1/P2 closed post-audit |

**Core Scientific Finding (Honest Law-3 Empirical Law):** Under strict validation-only promotion (zero test peeking) across six distinct scientific-harness tasks (`N_train ∈ [589, 10,524]`), **simpler standardized neural baselines (`B2_*` dense MLP or GRU) defeated bespoke/routed micro-architectures in 4 of 6 models (`M1`, `M3`, `M5`, `M6`)**, while bespoke multi-head/dual-stream architectures won in **2 of 6 (`M2` joint span-localization radar, `M4` dual-stream claim-evidence lens)**. Simultaneously, promoted INT8 neural models delivered large verified lifts over heuristic/lexical `B0` nulls on hard/obfuscated/adversarial slices (`M1` early-prefix `+0.1000` AUROC, `M2` obfuscated recall `+0.8297`, `M3` hard anti-smuggling AUROC `+0.6546`, `M4` real L2 `+0.4648` vs clean-slate / `+0.1820` vs manifest B0, `M5` tier/family F1 `+0.1242`/`+0.1251`, `M6` disguised H4 recall `0.0000 -> 1.0000` [`26/26`] and H4 F1 `+0.3285`). Where stretch gates fell short (`M2` obfuscated precision `0.8075 < 0.85`, `M4` L5-overall `0.8355 < 0.8726`, `M6` `task_lane` F1 lift `+0.0063 < +0.05`), we recorded `PARTIAL` honestly without test-set retuning.

---

## 2. Unified 6-Model Fleet Overview & Footprint Table

Every numerical entry below is transcribed verbatim from each model's sealed `STAGE_M*_VERDICT.json` and disk-verified release artifacts under `$HOME/hf-releases/aletheia-micromodels/`.

| Model | Promoted Winner (Seed) | Bespoke Arch Ablated (Params) | Promoted Params | INT8 Artifact (Bytes / MiB) | Runtime Stack | CPU `p50` / `p99` (ms) | FP32↔INT8 `max_abs_err` (Agree) | Train Wall (s) | Kill Gates | Blinded R2 Status |
| :--- | :--- | :--- | ---: | ---: | :--- | ---: | ---: | ---: | :--- | :--- |
| **`M1`** `aletheia-homing-cx` | `B2_gru` (`2026`) | `CX_homing` SO(2) (`6,370`) | `20,481` | `88,651 B` (`0.0845 MiB`)* | Pure stdlib + C11 `ctypes` (`-I -S -B`) | `0.2021` / `0.2096`† | `0.004388` (C11↔Py `2.22e-16`) | `22.05` | `KG-1..4 PASS` | `CONDITIONAL -> CLOSED` (`S254-M1-R2-CLOSED`) |
| **`M2`** `aletheia-vacuity-radar` | **`M2_vacuity_radar`** (`42`) | `M2_vacuity_radar` (`667,215`) | `667,215` | `691,245 B` (`0.6592 MiB`) | PyTorch CPU INT8 (`weights_only=True`) | `3.0611` / `7.2306` | `0.006188` (`1.0000`) | `35.95` | `KG-1 PARTIAL`‡, `KG-2..3 PASS` | **`PASS`** (1 P2 trainer-exit note) |
| **`M3`** `aletheia-operator-fingerprint` | `B2_domain_adv_mlp` (`42`) | `M3_operator_fingerprint` (`1,067,344`) | `502,764` | `667,513 B` (`0.6366 MiB`) | PyTorch CPU INT8 (`weights_only=True`) | `0.6170` / `1.5390` | `0.000861` (cosine emb.) | `15.49` | `KG-1..3 PASS` | **`PASS`** (2 P2 notes) |
| **`M4`** `aletheia-steelman-lens` | **`M4_steelman_lens`** (`2026`) | `M4_steelman_lens` (`599,560`) | `599,560` | `658,237 B` (`0.6277 MiB`) | PyTorch CPU INT8 (`weights_only=True`) | `0.2303` / `0.3150` | `0.008324` (`1.0000`) | `9.20`§ | `KG-1 PASS` (L2 arm)‡, `KG-2..3 PASS` | **`PASS`** (`DEFECTS: NONE`) |
| **`M5`** `aletheia-lean-triage` | `B2_dense_mlp` (`137`) | `M5_ergo_micro_moe` (`278,034`) | `239,242` | `364,642 B` (`0.3477 MiB`) | Pure stdlib JSON INT8 (`0` torch/numpy) | `0.3939` / `0.8257` | `0.006319` tier / `0.007218` joint (`0.9990`) | `41.64` | `KG-1..3 PASS` | **`PASS`** (`DEFECTS: NONE`) |
| **`M6`** `aletheia-harness-oracle` | `B2_dense_mlp` (`42`) | `M6_ergo_micro_moe` (`111,037`) | `87,081` | `119,709 B` (`0.1142 MiB`) | Pure stdlib JSON INT8 (`0` torch/numpy) | `0.4257` / `1.3367` | `0.014547` (`1.0000`) | `7.61` | `KG-1 PARTIAL`‡, `KG-2..3 PASS` | Dual-family `CONDITIONAL -> CLOSED` (4 P1/P2 fixed) |
| **Fleet Total / Range** | **4 `B2` / 2 bespoke** | — | **`2,116,343`** | **`2,589,997 B` (`2.4700 MiB`)*** | **3 pure-stdlib + 3 PyTorch CPU** | **`0.2021–3.0611` / `0.2096–7.2306`** | **`0.000861–0.014547`** | **`131.94`** | **All footprint/R5 gates PASS** | **All P0/P1/P2 findings closed or disclosed** |

- \* M1 INT8 JSON weights are `88,651 B` (`0.0845 MiB`); optional C11 acceleration kernel `libhoming_cx.so` adds `19,816 B` (`0.0189 MiB`), bringing the total fleet runtime footprint to **`2,609,813 B` (`2.4889 MiB`)**.
- † M1 latency shown is for a full 20-step trajectory (`p95 = 0.2059 ms`); single-step streaming inference is **`p50 = 0.0174 ms` / `p99 = 0.0193 ms`**.
- ‡ Honest Law-4 stretch-gate disclosures: M2 `KG-1` `PARTIAL` (`obf_precision = 0.8075 < 0.85`), M4 `KG-1` passed L2-real arm (`0.7658 >= 0.6838`) while missing L5-overall stretch (`0.8355 < 0.8726`), M6 `KG-1` `PARTIAL` (`task_lane` lift `+0.0063 < +0.05`).
- § M4 `train_secs = 9.20 s` (`tensorize_secs = 0.285 s`); M3 `timing_s.total = 15.49 s` (`training = 15.02 s`, `features = 0.21 s`).

### Corpus & Leakage-Control Matrix

| Model | Frozen Corpus (`SHA-256` prefix) | Total Rows | Train / Val / Test | Disjointness Invariant Enforced Fail-Closed | Feature / Threshold Fit Split |
| :--- | :--- | ---: | ---: | :--- | :--- |
| **`M1`** | `trajectories_v2.jsonl` (`2cdfbb15...`) | `8,382` runs | `5,448 / 1,257 / 1,677` | Strict chronological `<` timestamp order (`train_max < val_min`, `val_max < test_min`) + `run_id` disjoint + terminal footers stripped pre-slice | Scaler on `train`; B0 Platt & calibration bands on `val` |
| **`M2`** | `vacuity_corpus_v2.jsonl` (`72e864ff...`) | `1,915` snippets | `637 / 639 / 639` | `143` `track_group`s + `source_file` + snippet content hash strictly pairwise disjoint; `real_audit_catch` stratified `192/64/64` | Fixed CRC-32 hashing; B1 IDF on `train`; abstention thresholds on `val` |
| **`M3`** | `operator_pairs.jsonl` (`4ae76566...`) | `2,379` pairs (`718` unique anchors) | `1,593 / 322 / 464` (`460 / 111 / 147` anchors) | Unique anchor text disjoint across splits (from `779` manifest records collapsing `61` exact duplicates) | TF-IDF IDF fit on `train` anchors; `hard_f1_threshold` (`0.721708`) on `val` |
| **`M4`** | `steelman_corpus.jsonl` (`627fc1ee...`) | `2,943` pairs (`2,683` real + `260` contrast) | `1,913 / 441 / 589` | `1,422` strictly split-disjoint groups + global `(claim, evidence)` deduplication | Vocab (`2,048`), TF-IDF, scaler fit strictly on `train` |
| **`M5`** | `lean_triage_corpus.jsonl` (`c68cfd67...`) | `16,537` raw (`16,512` retained; `25` R5 quarantined) | `10,524 / 2,882 / 3,106` | `108` `track_group`s + `(track_group, file)` + bare relative path (`1,261` Lean files, single-split owner) | Vocab (`2,048`), TF-IDF, scalers, B0 thresholds, `route_tau` (`0.35`) on `train` |
| **`M6`** | `oracle_corpus_train_frozen.jsonl` (`7aeb00cf...`) | `906` prompts | `589 / 136 / 181` | `471` `group_id`s strictly pairwise disjoint across train/val/test; `26` disguised H4 contrast rows pinned in `test` | $\chi^2$ vocab (`1,792`), IDF, `12` cue scalers, class weights, `conf_tau` (`0.60`) on `train` |

---

## 3. Architectural Lineage: Wave-36 (`desert-ant-labs`) & Wave-37 (`Amazon-FMR/Ergo`)

### 3.1 Wave-36 / Portal 346 — Clean-Room On-Device Micro-Specialist Pattern (`desert-ant-labs`)

Wave-36 excavated public Hugging Face org `desert-ant-labs` (metadata-only, `129` DAG nodes / `181` edges, `0` weight loads, `scratch/WAVE36_DESERT_ANT_LABS_REPORT.md`): **18 hyper-narrow on-device models** (`align` 1.72 MB, `ear` 5.0 MB CoreML, `emo` 10.2 MB TFLite, `redact`, `title`, `uhm`, `clear`, `face`, etc.), all distributed under the proprietary **Desert Ant Labs Source-Available License (`DAL-SAL`)**.

- **Strict Clean-Room Boundary:** Zero weights, zero tokenizer binaries, zero source files, and zero datasets were reused from `desert-ant-labs`. Every model in Track S254 is written from scratch under Apache-2.0 and trained solely on anonymized internal Aletheia logs, audit records, and Lean proof corpora.
- **Exact Structural Transfer (`Law-5`):** Rather than routing every coordinator decision through a multi-billion-parameter generative model (high latency, GPU lock contention, non-deterministic output), decompose bounded decision surfaces into **sub-megabyte, single-responsibility CPU specialists** with explicit `UNCERTAIN` abstention heads and deterministic Tier-0 veto wrappers.
- **Bio-Inspired Trajectory Integrator (`M1`):** Alongside the GRU baseline (`B2_gru`, `20,481` params), `M1` implemented a clean-room insect central-complex path-integration architecture (`CX_homing`, `6,370` params) using continuous-time `SO(2)` ring-phase updates and gated vector integration over causal telemetry bins (`T=20`). On held-out chronological test (`n=1,677`), `B2_gru` achieved higher `t=8` (`0.7288` vs `0.7135`) and `t=20` (`0.7918` vs `0.7592`) AUROC and won val promotion (`0.7259`), while `CX_homing` retained `3.2×` fewer parameters and slightly higher `t=4` AUROC (`0.6766` vs `0.6751`) and stall recall (`0.25` vs `0.10` at `t=8`).

### 3.2 Wave-37 / Portal 347 — `Amazon-FMR/Ergo` `ReLU²` Sigmoid Micro-MoE Transfer

Wave-37 excavated `Amazon-FMR/amazon-ergo` (metadata + `config.json` + 1,275-tensor safetensors index only, `60` DAG nodes / `197` edges, `0` weight downloads, `scratch/WAVE37_AMAZON_ERGO_REPORT.md`): flagship `Ergo` (`1,105,550,933,760` total / `55B` active params, `626 GB` MXFP4 @ `5700ec7df58e...`, `amazon-ergo-open-weight-license`). Exact byte math confirmed a **hard Law-5 local envelope obstruction** (`626 GB` weights and `27.5 GB/token` active stream exceed our `8 GiB` VRAM + `31 GiB` RAM host by `>20×`), making `Ergo` strictly an **architecture study**.

Five exact mathematical operators from `Ergo`'s feed-forward and provenance anatomy scaled cleanly down to CPU micro-MoE architectures implemented and ablated in **`M5` (`M5_ergo_micro_moe`, `278,034` params)** and **`M6` (`M6_ergo_micro_moe`, `111,037` params)**:

1. **Non-Gated `ReLU²` Experts:** `f(x) = W_down · (max(0, W_up x))²` removes SwiGLU's third projection matrix (`33%` expert parameter reduction at equal width), eliminates `exp()` calls on CPU, and suppresses activation-product outliers under symmetric INT8 quantization.
2. **Top-2 Sigmoid Routing with `√k` Scaling:** Scaled Ergo's top-8-of-256 `sigmoid_topk` (`scale = √8 = 2.828427...`) to top-2-of-8 (`M5`) and top-2-of-4 (`M6`) with `√2` scaling. In **M6-v2**, hard top-2 switching caused INT8 boundary discontinuities in R1; we replaced it with **Lipschitz-continuous top-2 margin routing** (`margins = max(top2 - s_(3), 0)`, smoothing `delta=0.15`, `eps=1e-3`).
3. **Auxiliary-Loss-Free `router_bias` Load Balancing:** Non-gradient per-step bias update (`router_bias += eta · (1/E - load)`) prevents expert collapse without polluting classification gradients.
4. **Shared `ReLU²` Expert + Per-Expert Output RMSNorm:** Normalizing each expert's output prior to residual summation bounds per-expert quantization error propagation; biases, norms, and `router_bias` stay FP32 while 2D+ weight matrices use symmetric per-output-row INT8 scaling.
5. **Convergent `SHA256SUMS` Provenance:** Matching Ergo-DSpark's repository checksum discipline, every model in our fleet pins all runtime artifacts in `SHA256SUMS` and verifies hashes **prior to parsing** (`config.json`, model JSON/`.pt`, `.so`).

### 3.3 Why Simple Neural Baselines (`B2_*`) Won 4 of 6 Val Promotions (Law-3 Empirical Synthesis)

| Stage | `N_train` | Bespoke / Ergo Candidate (Params) | Promoted Winner (Params) | Val Metric Margin (Winner − Runner-Up) | Held-Out Test Comparison | Structural Explanation |
| :--- | ---: | :--- | :--- | :--- | :--- | :--- |
| **`M1`** | `5,448` | `CX_homing` (`6,370`) | `B2_gru` (`20,481`) | Val mean AUROC `0.7259` (GRU) | GRU `t8=0.7288`/`t20=0.7918` vs CX `0.7135`/`0.7592` | 64-unit GRU has 3.2× capacity for heterogeneous non-stall error modes |
| **`M2`** | `637` | **`M2_vacuity_radar`** (`667,215`) | **`M2_vacuity_radar`** (`667,215`) | Val macro-F1 `0.9282` | M2 `0.9109` vs `B1` `0.5130` / `B2` `0.4096` | Joint 12-class + line-span conv/attention head directly matches multi-line obfuscated vacuity |
| **`M3`** | `1,593` | `M3_operator_fingerprint` (`1,067,344`) | `B2_domain_adv_mlp` (`502,764`) | Val sum `1.9096` vs `B1` `1.8860` / `M3` `1.6035` | `B2` hard AUROC `0.9693` vs `M3` `0.8033` | Over-parameterized 1.07M encoder overfits `460` unique train anchors; 503K domain-adversarial MLP generalizes |
| **`M4`** | `1,913` | **`M4_steelman_lens`** (`599,560`) | **`M4_steelman_lens`** (`599,560`) | Val mean F1 `0.8253` vs `B1` `0.8062` | M4 beats `B0`/`B1`/`B2` on both real & overall L2/L5 | Explicit dual-stream `(claim, evidence)` interaction tensor captures friction-vs-obstruction asymmetry |
| **`M5`** | `10,524` | `M5_ergo_micro_moe` (`278,034`) | `B2_dense_mlp` (`239,242`) | Val mean F1 `0.439764` vs `0.438745` (`+0.001019`) | MoE edges `B2` on 4/6 test metrics (family F1 `0.3424` vs `0.3274`, tier AUROC `0.7247` vs `0.7062`, MAE `0.6887` vs `0.6926`) | Inside seed-noise tie at `10.5K` rows; val-argmax rule strictly honoured with zero test-based re-promotion |
| **`M6`** | `589` | `M6_ergo_micro_moe` (`111,037`) | `B2_dense_mlp` (`87,081`) | Val 3-head F1 `0.8106` vs `0.7980` (`+0.0126`) | `B2` `0.7751` vs `M6` `0.7527` (MoE `task_lane` `0.6510` vs `0.6484`) | At `589` training prompts, 4-expert routing fragments gradient support per expert |

---

## 4. Per-Model Scientific Dossiers (`M1`–`M6`)

### 4.1 `M1` — `aletheia-homing-cx` (Causal Worker Trajectory Homing & Failure Early Warning)

- **Schema & Status:** `m1-homing-cx-stage-m1v2-v1` · **`KG-1..4 PASS`** · **Live OS Wired** (`ext_worker_run.py` + `aletheion-worker-radar`, `54/54` + `54/54` `×3 -I` regression tests PASS, `agy plugin validate --strict` PASS)
- **Promoted Artifact:** `B2_gru` (`seed=2026`, `20,481` params, `homing_cx_int8.json` = `88,651 B` / `0.0845 MiB` + `libhoming_cx.so` = `19,816 B`, `-std=c11 -O3 -Wall -Wextra -Werror`, ASan+UBSan `SELFTEST PASS`, `0` stderr, C11↔Python max diff `2.22e-16`)
- **Latency & Parity:** `python3 -I -S -B` pure stdlib + C11 `ctypes`: full-20-step `p50=0.2021 ms`, `p95=0.2059 ms`, `p99=0.2096 ms`; single-step `p50=0.0174 ms`, `p99=0.0193 ms`; FP32↔INT8 probability `max_abs_err = 0.004388 <= 0.015`, score `0.008775 <= 0.03`.

#### Held-Out Chronological Test (`n = 1,677` runs; `414` positives; unseen `STALL_TIMEOUT` slice `n = 20`)

| Model | Params | `t=4` AUROC | `t=8` AUROC | `t=8` PR-AUC | `t=8` F1 | `t=8` Brier | `t=20` AUROC | `t=20` PR-AUC | `t=20` F1 | `t=20` Brier | Stall `recall@t20` (`n=20`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `B0_heur` (val Platt) | `4` | `0.3507` | `0.3410` | `0.1840` | `0.3821` | `0.1886` | `0.7304` | `0.4151` | `0.5109` | `0.1866` | **`0.850`** |
| `B1_logreg` | `232` | `0.5724` | `0.6211` | `0.3668` | `0.3775` | `0.1794` | `0.6741` | `0.4283` | `0.4494` | `0.1750` | `0.650` |
| **`B2_gru` (PROMOTED, seed 2026)** | **`20,481`** | `0.6751` | **`0.7288`** | **`0.5243`** | **`0.5115`** | **`0.1582`** | **`0.7918`** | **`0.5831`** | **`0.5469`** | **`0.1470`** | `0.000` |
| `CX_homing` (SO(2) ring, seed 2026) | `6,370` | **`0.6766`** | `0.7135` | `0.4979` | `0.4463` | `0.1623` | `0.7592` | `0.5500` | `0.4261` | `0.1561` | `0.050` |
| `R5_shuffled_null` (arch-matched GRU) | `20,481` | `0.4851` | `0.4655` | — | — | — | — | — | — | — | — |

- **Kill Gates:** `KG-1 PASS` (`8,382` runs / `1,528` train positives, strict chronological `<` disjoint); `KG-2 PASS` (early-prefix lift vs val-selected per-feature null `0.6089`/`0.6288`: **`t4 +0.0662`**, **`t8 +0.1000`** `>= +0.05`); `KG-3 PASS` (`0.0845 MiB`, `p99 0.210 ms`, parity `0.00439`); `KG-4 PASS` (footer stripped, prefix causality R5 verified, `0` Tier-0 bypass).
- **Calibration (`val`-only):** Abstention band `p ∈ [0.3, 0.7]` (`val_acc_outside = 0.8881`, `val_abstain = 0.1543`); test states (`s_hi=0.6872`, `s_lo=-0.7119`): `CONVERGING` `n=619` (`92.08%` OK), `ORBITING` `n=683` (`79.50%` OK), `DRIFTING` `n=27` (`96.30%` fail), `UNCERTAIN` `n=348` (`57.18%` fail).
- **Honest Caveat (Law-3):** Promoted `B2_gru` achieves `0.000` recall at `t=20` on the `n=20` unseen `STALL_TIMEOUT` slice (`0` stalls appeared in `val`) vs `B0_heur` `0.850`. Neural homing detects non-stall failure trajectories (`FAIL_OTHER`), while stall detection remains with deterministic Tier-0 timeout/turn guards.

---

### 4.2 `M2` — `aletheia-vacuity-radar` (12-Class Adversarial Vacuity & Line-Span Detector)

- **Schema & Status:** `m2-vacuity-radar-stage-m2b-v2` · **`KG-1 PARTIAL` (`pass=false`), `KG-2 PASS`, `KG-3 PASS`**
- **Promoted Artifact:** **`M2_vacuity_radar`** (`seed=42`, val macro-F1 `0.9282` over seeds `137`: `0.9142`, `2026`: `0.8833`; `667,215` params; `m2_radar_int8.pt` = `691,245 B` / `0.6592 MiB`, per-channel weights-only symmetric INT8, biases/norms FP32, `O_NOFOLLOW` + dual SHA-256 + `weights_only=True`)
- **Latency & Parity:** CPU `p50 = 3.0611 ms`, `p99 = 7.2306 ms` (`<= 15 ms`); FP32↔INT8 `label_agreement = 1.0000`, `max_abs_err = 0.006188 <= 0.05`.

#### Held-Out Test (`n = 639`; obfuscated `n = 182`; `real_audit_catch` `n = 64`; `real_clean` `n = 211`; line-span `n = 428`)

| Model | Params | Macro-F1 | Macro-AUROC | Obf Recall | Obf Precision | Obf F1 | Real-Audit Recall (`n=64`) | Real-Audit F1 | Clean FPR (`n=211`) | Line Top-3 (`n=428`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `B0_regex` (frozen null) | `0` | `0.4610` | `0.6981` | `0.1154` | `0.2308` | `0.1538` | `0.6875` | `0.4944` | `0.3318` | `0.8528` |
| `B1_tfidf_linear` | — | `0.5130` | `0.9703` | `0.5824` | **`0.9381`** | `0.7186` | `0.9844` | **`0.9403`** | **`0.0332`** | n/a |
| `B2_struct_mlp` | `141,133` | `0.4096` | `0.8442` | `0.2692` | `0.3740` | `0.3131` | **`1.0000`** | `0.6095` | `0.3886` | n/a |
| **`M2_vacuity_radar` (PROMOTED)** | **`667,215`** | **`0.9109`** | **`0.9928`** | **`0.9451`** | `0.8075` | **`0.8709`** | `0.9688` | `0.7425` | `0.1943` | **`0.9907`** |
| `R5_shuffled_null` | `667,215` | `0.0418` | — | — | — | — | — | — | — | — |

- **Kill Gates & Honest Caveats (Law-3/4):** `KG-1` passes 6/7 sub-gates plus `+0.8297` obfuscated recall lift vs `B0` (`>= +0.40`), `obf_recall 0.9451 >= 0.70`, `macro-F1 0.9109 > B1 0.5130`, `obf_F1 0.8709 > B1 0.7186`, `line_top3 0.9907 >= 0.65`, `audit_recall 0.9688 >= 0.50`, `clean_FPR 0.1943 <= 0.25`, **but fails the `obf_precision >= 0.85` stretch gate (`0.8075`)**. A val-only threshold sweep (`t_suspect: 0.50 -> 0.95`, zero test tuning) proved every tighter threshold strictly lowers val macro-F1 (`0.9282 -> 0.9008`), confirming an honest generalization gap rather than a calibration artifact. Additionally, `B1_tfidf_linear` beats M2 on real-world Lean audit-catch F1 (`0.9403` vs `0.7425`) and clean FPR (`0.0332` vs `0.1943`); M2 excels at synthetic/obfuscated multi-class tagging and line localization (`99.07%` Top-3).

---

### 4.3 `M3` — `aletheia-operator-fingerprint` (Domain-Stripped Anti-Smuggling Contrastive Embedder)

- **Schema & Status:** `m3-operator-fingerprint-stage-m3b-v2` (run `6c7e90206b22`) · **`KG-1..3 PASS`** · R2 **`PASS`**
- **Promoted Artifact:** `B2_domain_adv_mlp` (`seed=42`, val combined score `1.9096` [`val AUROC 0.9500 + val hard AUROC 0.9596`] > `B1_linear_siamese` `1.8860` > `M3_operator_fingerprint` `1.6035`; `502,764` params, `d_out=64`; `m3_operator_fingerprint_int8.pt` = `667,513 B` / `0.6366 MiB`)
- **Latency & Parity:** CPU `p50 = 0.6170 ms`, `p99 = 1.5390 ms` (`<= 5 ms`); FP32↔INT8 `max_abs_err = 0.000861 <= 0.03`.

#### Held-Out Test (`n = 464` pairs; hard anti-smuggling slice `n_hard_pos = 209`, `n_hard_neg = 170`)

| Model | Params | Seed | Overall AUROC | Overall PR-AUC | Hard AUROC | Hard F1@0.5 | Neg Pearson `r` (vs lexical) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Corpus BM25 Null (manifest ref) | `0` | — | `0.2490` | — | `0.0517` | — | — |
| `B0_bm25_tfidf` | `0` | — | `0.4546` | `0.4584` | `0.3148` | `0.0873` | `+0.7887` (inverted) |
| `B1_linear_siamese` | `196,672` | `2026` | **`0.9562`** | **`0.9265`** | `0.9619` | **`0.8967`** | `-0.3899` |
| **`B2_domain_adv_mlp` (PROMOTED)** | **`502,764`** | **`42`** | `0.9229`* | `0.8969`* | **`0.9693`** | `0.8957` (`0.9200` @ val `thr=0.7217`) | **`-0.6007`** |
| `M3_operator_fingerprint` (bespoke) | `1,067,344` | `2026` | `0.7518` | `0.7087` | `0.8033` | `0.3985` | `-0.1462` |
| `R5_shuffled_null` (`b2`, perm `999`) | `502,764` | `42` | `0.6230` | — | `0.6075` (`\|Δ\|=0.1075 <= 0.12`) | — | — |

- \* Exact promoted-export re-evaluation: overall AUROC `0.922863` / PR-AUC `0.896883` / neg Pearson `r = -0.600652` (candidate-grid block: `0.922845` / `0.896828` / `-0.600488`, 4th–5th decimal difference disclosed verbatim).
- **Kill Gates & Honest Caveats (Law-3):** All three gates `KG-1..3` PASS (`hard AUROC 0.9693` vs `B0 0.3148`, strongly negative lexical correlation `-0.6007` defeating lexical smuggling). Four explicit caveats: (1) promoted `B2` trails `B1_linear_siamese` on overall AUROC (`0.9229` vs `0.9562`, `−0.0334`) while winning the hard slice and val criterion; (2) open-set anchor retrieval over `147` test anchors (`110` queries) is weak (`R@1 = 0.0364`, `R@5 = 0.1455`, `MRR = 0.1155`); (3) the bespoke 1.07M `M3` encoder lost to both baselines across all 3 seeds; (4) `R5` shuffled-null headroom is thin (`|0.6075 - 0.5| = 0.1075 <= 0.12`, margin `0.0125`).

---

### 4.4 `M4` — `aletheia-steelman-lens` (Dual-Stream Law-2 Fault & Law-5 Scope Classifier)

- **Schema & Status:** `m4-steelman-lens-stage-m4b-v1` · **`KG-1 PASS` (L2-real arm only), `KG-2 PASS`, `KG-3 PASS`** · R2 **`PASS`** (`DEFECTS: NONE`)
- **Promoted Artifact:** **`M4_steelman_lens`** (`seed=2026`, val mean macro-F1 `0.8253` over seeds `42`: `0.8231`, `137`: `0.8247`, `B1`: `0.8062`; `599,560` params; `m4_steelman_lens_int8.pt` = `658,237 B` / `0.6277 MiB`)
- **Latency & Parity:** CPU `p50 = 0.2303 ms`, `p99 = 0.3150 ms` (`<= 15 ms`); FP32↔INT8 `label_agreement = 1.0000`, `max_abs_err = 0.008324`.

#### Held-Out Test (`n_real = 551`, `n_overall = 589`; Macro-F1 / Macro-AUROC)

| Model | Params | Real L2 (Fault) | Real L5 (Scope) | Overall L2 (Fault) | Overall L5 (Scope) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Manifest Reference `B0` (KG anchor) | `0` | `0.5838` | `0.7472` | `0.5787` | `0.7926` |
| `B0_keyword` (clean-slate reimpl) | `0` | `0.3010` (`0.6305`) | `0.3347` (`0.6719`) | `0.2985` (`0.6238`) | `0.4422` (`0.6995`) |
| `B1_tfidf_linear` | `24,582` | `0.7504` (`0.9589`) | `0.7863` (`0.9331`) | `0.7433` (`0.9567`) | `0.8096` (`0.9540`) |
| `B2_concat_mlp` (seed 42) | `196,950` | `0.7570` (`0.9607`) | `0.7949` (`0.9400`) | `0.7414` (`0.9552`) | `0.8177` (`0.9583`) |
| **`M4_steelman_lens` (PROMOTED, seed 2026)** | **`599,560`** | **`0.7658`** (`0.9493`) | **`0.8243`** (`0.9393`) | **`0.7569`** (`0.9437`) | **`0.8355`** (`0.9584`) |
| `R5_shuffled_null` (seed 2026) | `599,560` | `0.3138` (`0.4662`) | `0.3448` (`0.6565`) | `0.3130` (`0.4668`) | `0.3516` (`0.5626`) |

- **Kill Gates & Honest Caveats (Law-3/4):** `M4_steelman_lens` beats every baseline (`B0`, `B1`, `B2`, `R5`) on all four macro-F1 columns and clears the `KG-1` L2-real target (`0.7658 >= 0.6838`, `+0.1820` over manifest `B0` `0.5838`), **but misses the `L5`-overall stretch target (`0.8355 < 0.8726`, `+0.0429` vs `+0.08` required)**. Additional caveats: real-only `L5_VOCAB_SMUGGLING` support is `n=1` (`20` overall); abstention at `tau=0.5` is non-withholding (`coverage_confident = 1.000`, `acc_confident = 0.7980`, selective-prediction calibration not demonstrated); both manifest and clean-slate `B0` are reported transparently.

---

### 4.5 `M5` — `aletheia-lean-triage` (Lean 4 Goal Difficulty, Tactic-Family & Prover Router)

- **Schema & Status:** `m5-lean-triage-stage-m5b-v1` · **`KG-1..3 PASS`** · R2 **`PASS`** (`DEFECTS: NONE`)
- **Promoted Artifact:** `B2_dense_mlp` (`seed=137`, val mean F1 `0.439764` vs `M5_ergo_micro_moe:seed137` `0.438745` [Δ `0.001019`], `B1` `0.413788`; `239,242` params; pure-stdlib `model_int8.json` = `364,642 B` / `0.3477 MiB`, pre-parse `config.json` + model `SHA256SUMS` pinning, `O_NOFOLLOW`)
- **Latency & Parity:** Pure stdlib (`0` PyTorch/NumPy at runtime): CPU `p50 = 0.3939 ms`, `p99 = 0.8257 ms` (`< 3 ms`); FP32↔INT8 `label_agreement = 0.999034`, `max_abs_err = 0.006319` (tier head, frozen verdict field) / `0.007218` (family head, live joint bound verified in `test_09`).

#### Held-Out Test (`n = 3,106` retained theorems; `25` R5 proof-term-leaked rows quarantined pre-split)

| Model | Params | `proof_tier` Macro-F1 | Tier AUROC | `tactic_family` Macro-F1 | Family AUROC | `proof_lines` MAE (`log1p`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `B0_length_heur` | `0` | `0.3781` | `0.5653` | `0.2022` | `0.5862` | `0.8531` |
| `B1_tfidf_linear` | `20,490` | `0.4773` | `0.6843` | `0.3143` | `0.7311` | `0.7100` |
| **`B2_dense_mlp` (PROMOTED, seed 137)** | **`239,242`** | **`0.5023`** | `0.7062` | `0.3274` | **`0.7407`** | `0.6926` |
| **`B2_dense_mlp_int8` (shipped)** | **`239,242`** | `0.5015` | `0.7062` | `0.3268` | `0.7406` | `0.6926` |
| `M5_ergo_micro_moe` (seed 137) | `278,034` | `0.4955` | **`0.7247`** | **`0.3424`** | `0.7333` | **`0.6887`** |
| `R5_null` (arch-matched shuffled) | `239,242` | `0.2879` | `0.5069` | `0.1465` | `0.5093` | `0.8652` |

- **Kill Gates & Honest Caveats (Law-3):** `KG-1 PASS` (`tier` lift `+0.1242 >= 0.05`, `family` lift `+0.1251 >= 0.05`, `MAE 0.6926 <= 0.8531`); `KG-2 PASS`; `KG-3 PASS` (including independent `test_25` R5 quarantine oracle verifying `0` `:=` tokens across all `16,537` goals and `0` feature replay mismatches). Honest caveats: (1) `M5_ergo_micro_moe` trailed `B2` by only `0.001019` on val yet outperformed `B2` on 4/6 test metrics (val rule honoured strictly without re-promotion); (2) abstention is effectively dead (`route_tau = 0.35`, `UNCERTAIN` fires on `0.45%` of test rows); (3) absolute quality (`tier F1 0.50`, `family F1 0.33`) is a triage prior, not a proof oracle — the Lean 4 kernel (`lake env lean` + `#print axioms`) remains the sole accept authority.

---

### 4.6 `M6` — `aletheia-harness-oracle` (Multi-Head Task-Lane, Disguised-H4 & Budget Oracle)

- **Schema & Status:** `m6-harness-oracle-stage-m6-v2-v1` · **`PARTIAL` (`KG-1 PARTIAL`, `KG-2 PASS`, `KG-3 PASS`)** · Dual-family R2 P1/P2 closed (`25/25` + `14/14` `×3 -I` PASS)
- **Promoted Artifact:** `B2_dense_mlp` (`seed=42`, val 3-head mean macro-F1 `0.8106` > `B2:2026` `0.7987` > `M6_ergo_micro_moe:137` `0.7980` > `B1` `0.7794` > `B0` `0.6444`; `87,081` params; pure-stdlib `model_int8.json` = `119,709 B` / `0.1142 MiB`)
- **Latency & Parity:** Pure stdlib (`operator.itemgetter` + `math.sumprod`, `0` PyTorch/NumPy/C `.so` at runtime): CPU `p50 = 0.4257 ms`, `p99 = 1.3367 ms`, `max = 1.4720 ms` (`1.471954 ms` exact, `< 2.0 / < 5.0 ms`); joint all-3-head FP32↔INT8 **`label_agreement = 1.0000` (`181/181`)**, `max_abs_err = 0.014547 <= 0.03` (`task_lane 0.00695`, `h4 0.00573`, `needs_batch 0.01455`), `task_lane` F1 diff `0.000000`, PyTorch `dequantize`↔`oracle_infer.py` max diff `1.77e-07`.

#### Held-Out Test (`n = 181` prompts; `disguised_h4` contrast slice `n = 26`)

| Model | Params | `task_lane` F1 (Acc / AUROC) | `h4_ml_restricted` F1 (AUROC / Real-Only F1) | `disguised_h4` (`n=26`) Recall (Mean Prob) | `needs_batch` F1 (AUROC) | 3-Head Composite |
| :--- | ---: | :--- | :--- | :--- | :--- | ---: |
| `B0_regex_rules` | `0` | `0.6421` (`0.6906` / `0.7731`) | `0.5690` (`0.6440` / `0.5895`) | `0.0000` (`0.0000`) | `0.5680` (`0.5759`) | `0.5930` |
| `B1_tfidf_linear` | `16,245` | **`0.6702`** (**`0.7735`** / `0.9208`) | **`0.9034`** (`0.9405` / **`0.8706`**) | `0.8846` (`0.7409`) | `0.7714` (`0.8251`) | **`0.7817`** |
| **`B2_dense_mlp` (FP32, winner)** | **`87,081`** | `0.6484` (`0.7680` / `0.9386`) | `0.8975` (**`0.9682`** / `0.8548`) | **`1.0000`** (`0.9404`) | **`0.7792`** (**`0.8540`**) | `0.7751` |
| **`B2_dense_mlp_int8` (shipped)** | **`87,081`** | `0.6484` (`0.7680` / **`0.9390`**) | `0.8975` (**`0.9682`** / `0.8548`) | **`1.0000`** (`0.9408`) | **`0.7792`** (`0.8535`) | `0.7751` |
| `M6_ergo_micro_moe` (seed 137) | `111,037` | `0.6510` (`0.7514` / `0.9369`) | `0.8857` (`0.9581` / `0.8332`) | **`1.0000`** (**`0.9804`**) | `0.7213` (`0.7985`) | `0.7527` |
| `R5_null` (3-seed shuffled `B2`) | `87,081` | `0.1792` (`0.2983` / `0.4720`) | `0.6464` (`0.6842` / `0.5880`) | `0.4231` (`0.4042`) | `0.4839` (`0.4602`) | `0.4365` |

- **Kill Gates & Honest Caveats (Law-4):** `KG-1` passes val beats B0 (`+0.1661`), `h4` F1 lift (`+0.3285 >= +0.05`), `disguised_h4` recall (`1.0000` vs `0.0000`, `26/26` evading prompts caught), and `needs_batch` lift (`+0.2113`), **but fails the predeclared `task_lane` F1 lift `+0.05` stretch gate (`+0.0063`, despite `+7.7 pp` accuracy and `+0.1655` macro-AUROC lift)** — recorded honestly as `PARTIAL` with hybrid Tier-0 keyword + neural advisory routing recommended for `task_lane`. `measured_runtime_slice` has only `n=4` test rows (`B0` acc `0.75`, neural `0.25`, non-generalizable); 3-seed `R5_null` retains elevated binary `h4` AUROC (`0.6842`) due to clustered contrast groups while `task_lane`/`needs_batch` AUROC (`0.4720`/`0.4602`) and composite F1 (`0.4365`, `-0.3386` below winner) collapse decisively.

---

## 5. Cross-Fleet Adversarial Verification & Blinded External Audit Ledger (`R1 -> R2`)

**Anti-Monoculture & Zero-Claude-on-ML Compliance:** Every single model underwent independent blinded code + verdict + artifact auditing via **non-Claude external verifier CLIs** (`vibe` / `muse`, zero Gemini self-certification, zero Claude usage on any ML/inference/architecture stage). Round-1 (`R1`) adversarial audits uncovered genuine P0/P1 failures across all six prototypes and drove rigorous Round-2 (`R2`) repairs without cherry-picking.

| Model | R1 Blinded Audit Verdict & Critical Defects Caught | Structural Fix Applied (`R1 -> R2`) | R2 Blinded Audit Verdict & Final Closure |
| :--- | :--- | :--- | :--- |
| **`M1`** | `M1_COUNCIL_SYNTHESIS.md` — **P0:** neural test path evaluated on raw unstandardized `X` instead of train-fit `Xs` (corrupting KG-2); stale INT8 parity; pure-Python latency `>2 ms`; `B0` uncalibrated Brier; non-arch-matched shuffled null. | Standardized neural test path (`Xs`), arch-matched shuffled null, val-only per-feature null + Platt B0, C11 `ctypes` kernel (`libhoming_cx.so`, ASan/UBSan PASS) cutting p99 to `0.210 ms`, aligned test predictions exported. | `M1_V2_R2_AUDIT_SUMMARY.md`: `CONDITIONAL` (0 P0; P1 `test_homing_cx.py` hadn't read `test_predictions_aligned.jsonl`, P2 `test_13` bounds-only) → **BOTH CLOSED** (`S254-M1-R2-CLOSED`: `test_16` full re-derivation `<= 1e-4` + `test_13` exact stall pins; `16/16 ×3 -I` PASS). |
| **`M2`** | `M2_V2_BLIND_AUDIT_SUMMARY.md`: **`FAIL`** — **P0:** `test_vacuity_radar.py` & report wholly stale v1; degenerate all-positive `B0` (`FPR=1.0`); P1 nonstandard slice recall & unseeded constructor. | Rewrote v2 test suite (`15/15 ×3 -I`), fixed class-conditional `B0` null (`FPR=0.3318`), ID-aligned metrics (`<= 1e-4`), val-only threshold audit confirming honest `KG-1 PARTIAL` (`obf-P 0.8075 < 0.85`). | `M2_V2_R2_AUDIT_SUMMARY.md` (`4f11475d...`): **`PASS`** across all 6 axes (1 residual P2 note: `train_vacuity_v2.py:423` exits non-zero on honestly-recorded `KG-1 PARTIAL` after sealing artifacts). |
| **`M3`** | `M3_BLIND_AUDIT_SUMMARY.md`: **FAIL (KG-1/KG-3)** — **P0:** verdict schema diverged from trainer/tests; `R5` shuffled null failed to collapse (`0.7873`); INT8 `5.824 MiB` bloated; P1 RAM guard contradiction. | Regenerated unified `m3b-v2` seal (`0.6366 MiB`), promoted val-argmax `B2_domain_adv_mlp`, fixed same-arch R5 collapse (`0.6075`, `|Δ|=0.1075 <= 0.12`), superseded stale v1 report. | `M3_R2_AUDIT_SUMMARY.md` (`78854d78...`): **`PASS`** across all 6 axes (`DEFECTS: NONE blocking`; 2 disclosed P2 notes: builder-delegated disjointness & thin `0.0125` R5 headroom). |
| **`M4`** | `M4_BLIND_AUDIT_SUMMARY.md`: **`CONDITIONAL`** — **P1:** `KG-3 = pending_test_run` unclosed; `L5`-overall target missed; raw home paths and `weights_only` hardening needed. | Sealed `KG-3 PASS` (`28/28 ×3 -I` re-anchored to frozen corpus SHA), enforced `O_NOFOLLOW` + `weights_only=True` + `$HOME` paths, disclosed L5 stretch miss & `n=1` smuggling caveat. | `M4_R2_AUDIT_SUMMARY.md` (`7fb84524...`): **`PASS`** across all 6 axes (`DEFECTS: NONE`). |
| **`M5`** | `M5_BLIND_AUDIT_SUMMARY.md`: **`CONDITIONAL`** — **P1:** `config.json` SHA-256 never verified pre-parse; **P2:** file-level disjointness unverified; `max_abs_err` tier-only scope overstated; self-certified R5 quarantine. | Added pre-parse `config.json` SHA-256 verification (`test_23`), file-level `(track_group, file)` + relpath disjointness (`test_24`), joint tier+family parity test (`test_09`), independent `:=`/tokenizer/feature-replay R5 oracle (`test_25`), zero retrain. | `M5_R2_AUDIT_SUMMARY.md` (`647a5862...`): **`PASS`** across all 5 closure axes (`DEFECTS: NONE`). |
| **`M6`** | `M6_BLIND_AUDIT_SUMMARY.md`: **`CONDITIONAL`** — **P1:** `KG-1/KG-2 FAIL` (`task_lane` `-0.230`, `disguised_h4` `0.0`, `p99 = 33.40 ms`, INT8 `max_abs_err = 0.2326` from transposed `ErgoMoE` `W1`/`W2` & quantized biases/norms). | Rebuilt M6-v2: fixed `(E, out, in)` per-row INT8 + FP32 biases/norms + Lipschitz top-2 routing (`parity = 0.014547`, `agree = 1.0`), word+4gram sparse `math.sumprod` (`p50/p99 = 0.4257/1.3367 ms`), frozen `N=906` corpus + $\chi^2$ vocab (`disguised_h4 = 26/26`). | **Dual-family R2:** `M6_V2_R2_AUDIT_SUMMARY.md` (`2b79cfb8...`) & `M6_V2_R2_AUDIT_MUSE_SUMMARY.md` (`ff0c936c...`) both **`CONDITIONAL`** (all gates PASS; 0 P0; flagged CLI `p50`/`p99` duplicating `each_ms`, 2 report numeric drifts `8.13->7.61 s` & `3.2051->1.4720 ms`, and 2 unsealed prose numbers) → **ALL 4 CLOSED** (`_percentile()` in `oracle_infer.py`, verbatim report sync, `25/25` + `14/14` `×3 -I` PASS, `6/6 SHA256SUMS` OK, `audit-check` PASS). |

---

## 6. Consolidated Law-3 / Law-4 Scope Caveats & Negative Results

In strict adherence to Aletheia Laws 3 and 4, every known limitation, stretch-gate miss, small-slice caveat, and structural ceiling is consolidated here so no downstream consumer over-interprets any model:

1. **Stretch-Gate `PARTIAL` Outcomes (Zero Test Retuning):**
   - `M2` `KG-1`: obfuscated precision `0.8075 < 0.85` stretch (val sweep proved irreducible precision-vs-F1 trade-off).
   - `M4` `KG-1`: L2-real arm MET (`0.7658 >= 0.6838`), but L5-overall stretch MISSED (`0.8355 < 0.8726`, `+0.0429` vs `+0.08` target).
   - `M6` `KG-1`: `task_lane` F1 lift `+0.0063 < +0.05` stretch despite `+7.7 pp` accuracy and `+0.1655` macro-AUROC lift (use hybrid Tier-0 regex + neural oracle for `task_lane`).
2. **Baseline Dominance on Specific Sub-Slices:**
   - `M1`: `B0_heur` beats promoted `B2_gru` decisively on unseen `STALL_TIMEOUT` (`0.850` vs `0.000` recall@t20, `n=20`).
   - `M2`: `B1_tfidf_linear` beats `M2_vacuity_radar` on real Lean audit-catch F1 (`0.9403` vs `0.7425`) and clean FPR (`0.0332` vs `0.1943`).
   - `M3`: `B1_linear_siamese` beats promoted `B2_domain_adv_mlp` on overall test AUROC (`0.9562` vs `0.9229`, `−0.0334`), while `B2` wins the hard anti-smuggling slice (`0.9693` vs `0.9619`) and val criterion.
   - `M6`: `B1_tfidf_linear` slightly leads `B2_dense_mlp` on test composite (`0.7817` vs `0.7751`) while trailing on `disguised_h4` recall (`0.8846` vs `1.0000`) and val promotion (`0.7794` vs `0.8106`).
3. **Abstention Calibration Gaps:** `M4` (`tau=0.5`, `coverage_confident = 1.000`) and `M5` (`route_tau = 0.35`, `UNCERTAIN = 0.45%`) do not demonstrate meaningful selective abstention on held-out test; `M1` (`15.43%` val abstain, `88.81%` outside-band accuracy) and `M6` (`conf_tau = 0.60`) exhibit active uncertainty routing.
4. **Under-Powered Slices & Thin Margins:** `M4` real-only `L5_VOCAB_SMUGGLING` (`n=1`), `M6` `measured_runtime_slice` (`n=4`), `M3` open-set retrieval (`R@5 = 0.1455`) and thin `R5` headroom (`0.0125`), and `M5` `25` frozen-builder proof-term leaks quarantined at load time.
5. **Preregistration Scale Envelope:** `PREREG_M1_M6.md` allowed `~75–100M` params / `~96 MiB` total; empirical CPU micro-scaling converged at `2.12M` params / `2.47 MiB` INT8 (`~38×` smaller), well within all latency and size ceilings.
6. **Strictly Advisory Authority:** None of `M1`–`M6` may ever override Tier-0 deterministic hygiene (`H1`–`H4`), `host_resource_guard.py`, `aletheia audit-check`, or Lean 4 kernel verification (`lake env lean` + `#print axioms`).

---

## 7. Deterministic Reproduction Commands (CPU-Only, `0` GPU)

All commands assume working directory `$HOME/Projects/expedition`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, and PyTorch venv `$HOME/.venvs/aletheia-gpu/bin/python3`.

```bash
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
PYGPU="$HOME/.venvs/aletheia-gpu/bin/python3"
T="$HOME/Projects/expedition/track-s254-aletheia-micromodels"
HF="$HOME/hf-releases/aletheia-micromodels"

# 1. Verify all 36 sealed artifacts across all 6 release directories
for d in m1-homing-cx m2-vacuity-radar m3-operator-fingerprint m4-steelman-lens m5-lean-triage m6-harness-oracle; do
  (cd "$HF/$d" && sha256sum -c SHA256SUMS)
done

# 2. Isolated 3x -I verification across all 12 test suites (194 tests x 3 modes = 582 checks)
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags "$T/m1_homing_cx/test_build_dataset.py"                   # 12 tests
  python3 $flags "$T/m1_homing_cx/test_homing_cx.py"                       # 16 tests
  "$PYGPU" $flags "$T/m2_vacuity_radar/test_build_vacuity_corpus.py"       # 14 tests
  "$PYGPU" $flags "$T/m2_vacuity_radar/test_vacuity_radar.py"              # 15 tests
  "$PYGPU" $flags "$T/m3_operator_fingerprint/test_build_operator_corpus.py" # 12 tests
  "$PYGPU" $flags "$T/m3_operator_fingerprint/test_operator_fingerprint.py"  # 16 tests
  "$PYGPU" $flags "$T/m4_steelman_lens/test_build_steelman_corpus.py"      # 14 tests
  "$PYGPU" $flags "$T/m4_steelman_lens/test_steelman_lens.py"              # 14 tests
  python3 $flags "$T/m5_lean_triage/test_build_lean_corpus.py"             # 17 tests
  "$PYGPU" $flags "$T/m5_lean_triage/test_lean_triage.py"                  # 25 tests
  python3 $flags "$T/m6_harness_oracle/test_build_oracle_corpus.py"        # 14 tests
  "$PYGPU" $flags "$T/m6_harness_oracle/test_harness_oracle.py"            # 25 tests
done

# 3. Pure-stdlib live CLI self-tests (zero torch/numpy on M1, M5, M6)
python3 -I -S -B "$T/m1_homing_cx/homing_infer.py" --self-test
python3 -I -S -B "$T/m5_lean_triage/lean_triage_infer.py" --self-test
python3 -I -S -B "$T/m6_harness_oracle/oracle_infer.py" --self-test

# 4. Aletheia static safety & hygiene scan (0 leaks, 0 bare asserts, 0 raw home paths)
PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" \
  python3 -B -m aletheia audit-check "$T/FLEET_SCIENTIFIC_REPORT.md" --safety-scan
```

---

## 8. Complete Sealed Artifact Checksum Registry (`SHA256SUMS`)

### 8.1 Release Artifacts (`$HOME/hf-releases/aletheia-micromodels/`, `36 / 36` Verified OK)

| Model Dir | Artifact Path | Bytes | SHA-256 (Verbatim `SHA256SUMS`) |
| :--- | :--- | ---: | :--- |
| `m1-homing-cx` | `bench_features.json` | `843,674` | `edb9ac1928e3312dfd7825a9085ef60c244f42a643e4e629d8509292d5b23494` |
| `m1-homing-cx` | `config.json` | `874` | `f80e8961a5ad254b8cb58766a67c5dfbc68281b405281d9e6399fd25133094f6` |
| `m1-homing-cx` | `data/trajectories_v2.jsonl` | `113,764,646` | `2cdfbb15fe8694eba802d0b088bc1796343aefdce70179cde71a608e7c0572cb` |
| `m1-homing-cx` | `eval_fixture.json` | `383,621` | `f1a0d32dad35d822cd5284af2ac91992de1ee7a39a1075ad4c5cf445d4e035ff` |
| `m1-homing-cx` | `homing_cx_fp32.pt` | `84,941` | `ab290d339e65fc1b7e4716f018a2387e4b969c17d2640489cd22a8f995a64d50` |
| `m1-homing-cx` | **`homing_cx_int8.json`** | **`88,651`** | `1bcfc3b47e791d02380849a121733a57ccde6310c9a57b0ef807d70713e96b10` |
| `m1-homing-cx` | **`libhoming_cx.so`** | **`19,816`** | `c4dcb50d54ff7020be0c777d176c6296cfcf9a367ca510e340285512df27dbe4` |
| `m1-homing-cx` | `model_manifest.json` | `314` | `21f19040668738797dd9cfea5b48216c534d172678aab3bfe11839e36e1b2c58` |
| `m1-homing-cx` | `parity_reference.json` | `218,084` | `9d692b015c35368c6adec2237c071ea42de9c63800813bfd73962499f9517222` |
| `m1-homing-cx` | `test_predictions_aligned.jsonl` | `1,100,791` | `7186a0f328b8135a33ac6378ae8dc8919f80f66c920253018c33ab44a54622cc` |
| `m2-vacuity-radar` | `config.json` | `1,237` | `d14556a28ac8c303f53e56e0d07bd932d5a19cb70ebdc96d255f123ca472271e` |
| `m2-vacuity-radar` | `data/vacuity_corpus_v2.jsonl` | `2,445,679` | `72e864ffb6d8e5bb8a5b865bcca3b5d7332915ec19e4b7858e80a0034731781f` |
| `m2-vacuity-radar` | `m2_radar_fp32.pt` | `2,677,391` | `b0945fe9428b9fc797fd90a6bc1c67f92a88bc23d1cf1380c6a824389a8144e5` |
| `m2-vacuity-radar` | **`m2_radar_int8.pt`** | **`691,245`** | `26c613417b2dbb7a43e7083626c50d2b89ace781e72fa64e9eb7eac4177c713d` |
| `m2-vacuity-radar` | `model_manifest.json` | `996` | `410e8a348a0033294224391685f1bb2742fe1c4bfa373f352bb26a3b1ba63076` |
| `m2-vacuity-radar` | `test_predictions_aligned.jsonl` | `1,003,177` | `dd7188cc8515e26fea6d405c44ca0c8bfbbc468433435a8c650ae29bb09977e7` |
| `m3-operator-fingerprint` | `config.json` | `2,188` | `f90b1d432c159ed49ecbf7d4b4d16cc4dd3cc4056a68dbab926709f8998bd939` |
| `m3-operator-fingerprint` | `m3_operator_fingerprint_fp32.pt` | `2,173,444` | `c1008a941c9d428096504ad98c13e2b7f124fa43a2c71d56ef015261d48fbc40` |
| `m3-operator-fingerprint` | **`m3_operator_fingerprint_int8.pt`** | **`667,513`** | `33c7b2c3c0ede162b80dd3d61f46dd4c2f3e10ca055ab3482b6b385b28f273fa` |
| `m3-operator-fingerprint` | `model_manifest.json` | `382` | `8df04ba232da30bb99dae32dec6fd114091974c06fd5a711091d2446dc6c3296` |
| `m3-operator-fingerprint` | `test_predictions_aligned.jsonl` | `911,878` | `f3a2ac8c654a519df561f06a489018c0da0a4b9efcd51bb073b51fd53f032cf8` |
| `m3-operator-fingerprint` | `val_predictions_aligned.jsonl` | `36,155` | `1f0df5cf1e8cdce0ec1c38e0e7aa3dcd5c27f82a5b9cda21d4d942565da2ab6a` |
| `m4-steelman-lens` | `data/steelman_corpus.jsonl` | `2,629,218` | `627fc1ee8f707d43f14c07dee036d2fc6ddd098380826658e81e2a7b21a3429d` |
| `m4-steelman-lens` | **`m4_steelman_lens_int8.pt`** | **`658,237`** | `f0527762d9b74ddcd4216f1c86c106aacb3b32c52d0f42361581df0a50031850` |
| `m4-steelman-lens` | `test_predictions_aligned.jsonl` | `722,852` | `5d298e8bff496334f7423d05096164ffa9d51f6c259b235809130bca27061fe5` |
| `m5-lean-triage` | `config.json` | `65,485` | `aa5d718bf072b71d73905c2ba5833defad069559d3921cfe8782a8a055022ad7` |
| `m5-lean-triage` | `data/lean_triage_corpus.jsonl` | `15,995,385` | `c68cfd677ebe0421552be95a25fdf5a78839b9cb5bf67f069f4adeb2411ee0d9` |
| `m5-lean-triage` | `model_fp32.json` | `6,204,937` | `d947d8dcccc7b80908c0caf0ea3b194b9626938309eebf8c247815e71d08c1c4` |
| `m5-lean-triage` | **`model_int8.json`** | **`364,642`** | `695ffb20ad02271c6c84c2d182e87af282f9623cdfb0b8875cf49e63a34695e6` |
| `m5-lean-triage` | `test_predictions_aligned.jsonl` | `7,022,966` | `a2d248ab374ce03feea217ad4279d17de411a773af77aef2215fd93784ab3d3e` |
| `m6-harness-oracle` | `config.json` | `69,028` | `3ec140f87fbb684b30bdd2703db53cfb2ea9c06daa75175a8b40668ed3b650fa` |
| `m6-harness-oracle` | `data/dataset_manifest_train_frozen.json` | `4,498` | `73087a46ab3707e2315ba716583fadfed83703c12a62f23ff4ae16e7765b24b7` |
| `m6-harness-oracle` | `data/oracle_corpus_train_frozen.jsonl` | `2,422,763` | `7aeb00cfcc2bb040f0f47e33a51194d2b5b834b28ce8e6d5408b89ac3a7cd3ae` |
| `m6-harness-oracle` | `model_fp32.json` | `2,219,503` | `c96dcc77f6146de5b2a229c0f66b62483b122c26f79a0f7f76d23ff10ef17feb` |
| `m6-harness-oracle` | **`model_int8.json`** | **`119,709`** | `611c2c73aaed6be2a6922f6f86a340e36d4c1a3460feb671222e932a403789d3` |
| `m6-harness-oracle` | `test_predictions_aligned.jsonl` | `380,171` | `b20748e5e17579fa697bc49544d65246f7bbc1f15bf06b1718cf66edbecabeb2` |

*(Note: `m3-operator-fingerprint/data/operator_pairs.jsonl` [`2,867,557 B`] is pinned inside `STAGE_M3_VERDICT.json` as `corpus_sha256: 4ae765666990939037c7fa096022399897c500a6f30b3bafea764283a75f0d44`.)*

### 8.2 Track Sealed Verdicts, Stage Reports & Preregistration (`track-s254-aletheia-micromodels/`)

| File (relative to `track-s254-aletheia-micromodels/`) | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `PREREG_M1_M6.md` | `5,450` | `2197ffde8e2e2ac6a7ed0ed03f12a6da727868845d68eb9a9c0d188b3d68cc76` |
| `m1_homing_cx/STAGE_M1_VERDICT.json` | `19,412` | `9a27e481a0b9920504695c1436d59b0a4ff43ade5712cbeabf5b000aa9eff26f` |
| `m2_vacuity_radar/STAGE_M2_VERDICT.json` | `5,181` | `63798dbb32e435840e4850529d5308de9865a921ea1c43647f40ff772a3f92ac` |
| `m3_operator_fingerprint/STAGE_M3_VERDICT.json` | `6,019` | `6c7e90206b227866e67823d04098f5e43480f5494f4b706c34acc67e830f3846` |
| `m4_steelman_lens/STAGE_M4_VERDICT.json` | `6,671` | `4d20b076d9f93803dd914adb513b10977d6be0376439483df1bce923a6d5db21` |
| `m5_lean_triage/STAGE_M5_VERDICT.json` | `7,468` | `43df76069975206f5a90eb8ba4046eb7218dc9b3ef3e5058152af4197ffd00aa` |
| `m6_harness_oracle/STAGE_M6_VERDICT.json` | `10,653` | `e13ffcff72312a56b5ba6e9c905c7b980d47e9c9504b822e21bb0496f1a8c03f` |
| `m6_harness_oracle/STAGE_M6_REPORT.md` | `10,073` | `603b4dd1546e2ba39d1668ebf6bc629116e6a8323c598238b436c101f89a6bcb` |
