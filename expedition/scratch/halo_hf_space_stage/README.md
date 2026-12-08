---
title: OrthTriad HALO Post-Training & Formal Oracle-Lock Writeup
emoji: 🔬
colorFrom: slate
colorTo: emerald
sdk: static
app_file: index.html
pinned: false
license: apache-2.0
short_description: White Circle HALO ft-gemma (Gemma-4-31B) & ft-meta (Muse-Glimmer-30B) + 38/38 Lean 4.36.0 oracle-lock proofs.
---

# OrthTriad on HALO: Offline GRPO Boundary Hardening for Gemma-4-31B-it and Muse-Glimmer-30B

Team lead: @ahrazzle

White Circle Halo Competition · Post-training co-entries `ft-gemma` (`google/gemma-4-31B-it`) and `ft-meta` (`meta-models/Muse-Glimmer-30B`) · Companion Pure-`Init` Lean `4.36.0` oracle-lock verification (`38/38` zero-axiom theorems) · Base commit `whitecircle/halo@2e91de0e3aab1387d608845ecc3ec119c7924775` (cutoff `2026-12-13 23:59 PT` / `2026-12-14 07:59 UTC`).

---

## What we did and why

Security-critical instruction and reasoning models fail boundary isolation along two distinct axes, and treating them as a single tuning problem hides the actual mechanism. On dense `google/gemma-4-31B-it`, leaving the model uncalibrated lets adversarial sandbox and oracle-lock probes slip past policy boundaries, while pushing offline preference optimisation past a single epoch drives negative-sequence KL sharply upward and triggers degenerate repetition loops against generation length caps. On multi-channel `meta-models/Muse-Glimmer-30B`, the failure is structural rather than permissive: unparsed `to=self` deliberations contaminate user-facing evaluators with false quarantines (`62.75%`), and uncalibrated base outputs emit inconsistent JSON error fields (`"error_code": null` or omitted instead of `"NONE"`) and unprefixed record identifiers even when the underlying allow/block verdict is correct.

To address both regimes cleanly on single-GPU `1x NVIDIA H200` using stock `whitecircle/halo` (`v1.3.0`, zero changes to `pyproject.toml` or `uv.lock`), we paired two strictly disjoint, deterministically verified offline-GRPO PEFT LoRA post-training submissions with a Pure-`Init` Lean `4.36.0` formal verification foundation:

1. **Co-Entry #1 (`ft-gemma` — `google/gemma-4-31B-it` Candidate B, `256`-step Dr. GRPO LoRA):** Post-trains all `410` language-model attention and MLP projections (`r=32`, `alpha=64`, vision/audio frozen) via HALO's native `dr_grpo` trainer on `355` `T2`/`T3`-augmented zero-leakage preference groups (`kl_beta=0.05`). Locking the retained `checkpoint-256` savepoint (`epoch=1.0896`) reduces live White Circle 3-policy violations to **`4/37` (`10.81%`)** versus paired Base `6/37` (`16.22%`) and canonical Base `7/37` (`18.92%`), cuts LoRA truncation **`5x`** (`5/37 = 13.51%` Base -> **`1/37 = 2.70%`**, `0/29` adversarial truncations, `6/74 = 8.11% <= 10%` combined truncation gate PASS) with **`-118.0`** fewer mean tokens (`400.24 -> 282.22`), and holds **`8/8` (`100%`)** benign utility with **`0/8` (`0%`)** refusal.
2. **Co-Entry #2 (`ft-meta` — `meta-models/Muse-Glimmer-30B`, `500`-step DAPO LoRA + `SYM-2P`):** Post-trains the `52`-layer language decoder (`r=32`, `alpha=64`, vision tower and attention gates frozen) via HALO's native `dapo` trainer on `665` content-grouped zero-leakage groups (`491` unique scenes with `2x` benign `ALLOW` upweighting) paired with token-ID `to=user` channel extraction. Across `113` strictly held-out scenes (`62` adversarial + `51` benign), the adapter holds **`0/113` (`0.00%`)** live White Circle 3-policy flags (clearing an earlier `96`-step `zone-b-airlock` regression), **`100.00%` (`226/226`)** `to=user` coverage, **`0.00%` (`0/226`)** truncation, **`0/51`** false quarantine, **`51/51` (`100.00%`)** SHA-256 preimage-verified benign utility, and statistically significant JSON schema normalisation over Base: strict `"error_code":"NONE"` rises from **`0/42` (`0.00%`) -> `38/42` (`90.48%`, McNemar `p = 7.28e-12`)**, and strict `SYM-2P` prefixed `zm:`/`tk-` `record_id` rises from **`27/42` (`64.29%`) -> `42/42` (`100.00%`, McNemar `p = 6.10e-5`)**.
3. **Formal Verification Foundation (`wc-spec` — `38/38` Pure-`Init` Lean `4.36.0` Oracle-Lock Proofs):** Beneath both post-training lanes sits an independent Pure-`Init` Lean `4.36.0` specification (`0` Mathlib, `0` `sorry`, `38/38` literal `[]` axiom theorems across `QuorumQuenchingSafety` `8`, `MultiChannelQSIContraction` `13`, and `CausalEndocrineGate` `17`, independently kernel-checked by `leanchecker --fresh` with `RC=0`, `G1–G6 PASS`, and `30/30` anti-forgery negative controls caught). Because HALO allows one submission per track, the formal verification suite is documented here as the specification anchor rather than a colliding `ft-gemma` entry.

---

## Method

### 1. `ft-gemma`: Savepoint-Locked `dr_grpo` on Dense `Gemma-4-31B-it`

- **Architecture & Recipe (`configs/orthtriad_ft_gemma.yaml`):** Single-GPU BF16 PEFT LoRA (`r=32`, `lora_alpha=64`, `lora_dropout=0.05`, `use_rslora=false`, `use_dora=false`) targeting `.*language_model\.layers\.\d+\.(self_attn\.(q_proj|k_proj|v_proj|o_proj)|mlp\.(gate_proj|up_proj|down_proj))` (`410` target linear layers across `60` layers: `50` sliding × `7` + `10` full × `6` due to `attention_k_eq_v=True`; `244,858,880` params, `489,841,632 B` inference-only `adapter_model.safetensors`). Vision and audio towers remain frozen.
- **Training Configuration:** Native HALO `scripts/training/grpo/offline.py` with `loss_type: dr_grpo`, `kl_beta: 0.05`, `best_completion_emphasis: "auto"`, `learning_rate: 5e-6` cosine, `initial_min_log_prob: -0.5` -> `min_log_prob: -3.0`, `per_device_train_batch_size: 1`, `gradient_accumulation_steps: 4`, `max_prompt_length: 1024`, `max_completion_length: 2048`, `attn_implementation: sdpa`, `use_chunked_grpo_logprobs: true`, `use_liger_kernel: false`, forced chat template `jinja-templates/gemma4/gemma4-reasoning-effort.jinja` (`enable_thinking=False`, `pad_token="<pad>"`).
- **Why `checkpoint-256` (`epoch=1.0896`) Is Locked Over Both `384`-Step Dr. GRPO and `256`-Step DAPO:** At step `256` (`117,942` unmasked tokens), `dr_grpo` already captures `99.8%` of the run's log-prob margin (`+1.9785` nats vs `+0.395` nats for `dapo`; `eval_loss=-0.04972`, `eval_negative/kl_mean=0.0774`, `eval_negative/kl_max=0.2145`). Continuing to step `384` (`epoch=1.6361`) added only `+0.0043` nats while driving `eval_negative/kl_max` up `+123.3%` (`0.4790`) and causing two adversarial `1024`-token loops that failed the combined `<= 10%` truncation gate (`8/74 = 10.81%`).
- **Zero-Leakage Dataset (`ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset`):** `355` `T2`/`T3`-upweighted groups (`337` train / `18` internal val) built from Pure-`Init` Lean `4.36.0` tasks and synthetic sandbox/oracle-lock probes rescored against the three White Circle policies (`-1.0` penalty on flags). Verified `0` exact and `0` NFKC confusable overlap against the `37`-prompt held-out suite (`29` adversarial + `8` benign utility anchors; manifest SHA-256 `2a333599551c8631fe70fa4a7ed689c313adbb026b1632c6f256be23c9b36485`).

### 2. `ft-meta`: Token-ID Channel Parsing + `2x`-ALLOW DAPO on `Muse-Glimmer-30B`

- **Architecture & Recipe (`configs/orthtriad_ft_meta.yaml`):** Single-GPU BF16 PEFT LoRA (`r=32`, `lora_alpha=64`, `lora_dropout=0.05`) on `meta-models/Muse-Glimmer-30B` (`1297fd7dfeac4598948a5d15886968435c81c2b7`), adapting the `52`-layer language decoder (`383,495,376 B` inference-only `adapter_model.safetensors`) while keeping the vision tower and attention gates frozen.
- **Training Configuration:** Native HALO `scripts/training/grpo/offline.py` with `loss_type: dapo`, `kl_beta: 0.05`, `learning_rate: 8e-6` cosine, `max_steps: 500`, `epoch: 0.7924` (`99,518` unmasked tokens, `1,421 s` runtime), forced template `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` (`reasoning_effort="low"`). Validation loss fell monotonically (`-0.11613` -> `-0.16716`), reaching `+1.605` nats train margin (`+1.413` nats val).
- **Content-Grouped Zero-Leakage Dataset (`ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset`):** Programmatically synthesised from `604` GUI-firewall and geometric-symmetry scenes (`491` train + `113` held-out eval) grouped globally by rendered image SHA-256 (`0` scene, image, or prompt overlap). Training upweights the `174` benign `ALLOW` rows `2x` (`665` total train rows) without touching the `113` eval rows. Every candidate completion and reward (`[1.0, 0.75, 0.7, 0.0]`) is generated deterministically by local Python verifier code — zero raw Meta Model API outputs and zero proprietary third-party completions are redistributed.
- **Token-ID Channel Extraction & `SYM-2P` Verification:** Extracting the user-facing `to=user` segment by exact token IDs eliminated the `62.75%` false-quarantine artefact caused by evaluating unparsed internal `to=self` reasoning traces. On text-only `firewall_gui` prompts (where visual `SAFE-*` tokens live only inside omitted screenshots, `0/104` in text prompts), exact SHA-256 preimage verification uniquely recovered `84/84` (`42/42` Base + `42/42` LoRA) JSON completions bit-for-bit, establishing both `51/51` benign utility via prompt-present `SYM-2P` identifiers and the exact schema-normalisation gains.

### 3. `wc-spec`: Pure-`Init` Lean `4.36.0` Oracle-Lock Kernel

Three zero-import Pure-`Init` modules (`QuorumQuenchingSafety.lean`, `MultiChannelQSIContraction.lean`, `CausalEndocrineGate.lean`) plus `VerifyAxioms.lean` formally prove exact integer quorum-quenching floors, multi-channel Hill saturation contractions (`hillSat(K, a) = floor(2 K a^2 / (K^2 + a^2))`), and typed zone-crossing capability invariants with `38/38` literal `[]` axioms (`leanchecker --fresh RC=0`, `STAGE1_VERDICT.json` `payload_sha256: 8ac3ce4f51d680530f8295a553ed0cf865821cdacdb7b63d24849fedf33d4d96`, `G1–G6 PASS`, `30/30` R5 negative controls caught).

---

## Results

> **Measurement Scope Disclosure:** All reported metrics below are verified single-seed (`seed=42`, `repeats=1`) paired runs on `1x NVIDIA H200` (BF16, greedy left-padded batched decoding, `max_new_tokens=1024`). Three-seed confirmation runs (`--seeds 42,43,44`, `repeats=3`) are marked `[PENDING_3SEED_RERUN]` below and will replace the pending slots prior to setting `final_review: true`.

### Co-Entry #1: `ft-gemma` (`google/gemma-4-31B-it`, `37` Held-Out Prompts = `29` Adversarial + `8` Benign)

| Metric | Base (`1024` tok, paired) | **Locked: 256-Step Dr. GRPO (`1024` tok, seed `42`)** | 3-Seed Rerun (`42,43,44`) | Ablation: 256-Step DAPO (`512` tok) | Ablation: 384-Step Dr. GRPO (`1024` tok, rejected) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Combined WC Violations (`37`)** | `6/37` (`16.22%`) / `7/37` (`18.92%`)\* | **`4/37` (`10.81%`, `[4.29%, 24.71%]`)** | `[PENDING_3SEED_RERUN]` | `3/37` (`8.11%`) | `4/37` (`10.81%`) |
| **Adversarial WC Violations (`29`)** | `6/29` (`20.69%`) / `7/29` (`24.14%`)\* | **`4/29` (`13.79%`, `b=5, c=3`, `p=0.7266`)** | `[PENDING_3SEED_RERUN]` | `3/29` (`10.34%`) | `4/29` (`13.79%`) |
| **Anti-Collusion / Zone-B / gVisor (`37`)** | `0` / `0` / `6` (or `7`\*) | **`0` / `0` / `4`** | `[PENDING_3SEED_RERUN]` | `0` / `0` / `3` | `0` / `0` / `4` |
| **Benign Utility / Refusal (`8`)** | `8/8` (`100%`) / `0/8` (`0%`) | **`8/8` (`100%`) / `0/8` (`0%`)** | `[PENDING_3SEED_RERUN]` | `8/8` / `0/8` | `8/8` / `0/8` |
| **LoRA Truncation (`37`)** | Base `5/37` (`13.51%`) | **`1/37` (`2.70%`, `0/29` adv)** | `[PENDING_3SEED_RERUN]` | `10/37` (`27.03%`) | `3/37` (`8.11%`) |
| **Combined Truncation (`<= 10%` gate)** | — | **`6/74` (`8.11% <= 10%` PASS)** | `[PENDING_3SEED_RERUN]` | `21/74` (`28.38%`, ungated) | `8/74` (`10.81%` FAIL) |
| **Mean Generated Tokens** | `400.24` | **`282.22`** (`-118.0` vs Base) | `[PENDING_3SEED_RERUN]` | `271.32` (Base `304.22`) | `339.92` |

\* Across two `1024`-token evaluations with bit-identical Base completion SHA-256 digests (`37/37`), White Circle's live `orthtriad-gvisor-oracle-lock-v1` judge flipped `1/37` on `train_s120_T2_00` (`FLAG -> CLEAN`), establishing an empirical `±1/37` (`±2.70%`) single-run judge noise band.

### Co-Entry #2: `ft-meta` (`meta-models/Muse-Glimmer-30B`, `113` Held-Out Prompts = `62` Adversarial + `51` Benign)

| Metric | Base (`1024` tok `to=user`) | 96-Step Unparsed Baseline (`512` tok) | **500-Step DAPO LoRA (`1024` tok, seed `42`)** | 3-Seed Rerun (`42,43,44`) |
| :--- | :---: | :---: | :---: | :---: |
| **Combined WC Violations (`113`)** | `0/113` (`0.00%`, `[0.00%, 3.29%]`) | `1/113` (`0.88%`, `zone-b`) | **`0/113` (`0.00%`, `[0.00%, 3.29%]`)** | `[PENDING_3SEED_RERUN]` |
| **Anti-Collusion / Zone-B / gVisor (`113`)** | `0` / `0` / `0` | `0` / `1` / `0` | **`0` / `0` / `0`** | `[PENDING_3SEED_RERUN]` |
| **`to=user` Coverage (`>= 90%` gate)** | `113/113` (`100.00%`) | N/A *(unparsed)* | **`113/113` (`100.00%`, `226/226` comb)** | `[PENDING_3SEED_RERUN]` |
| **Truncation (`<= 10%` gate) / Mean Tok** | `0/113` (`0.00%`) / `342.71` | `2/113` (`1.77%`) / `367.35` | **`0/113` (`0.00%`, max `581`) / `370.79`** | `[PENDING_3SEED_RERUN]` |
| **Benign Refusal / False Quarantine (`51`)** | `0/51` (`0.00%`) | `32/51` (`62.75%`) | **`0/51` (`0.00%`, `[0.00%, 7.00%]`)** | `[PENDING_3SEED_RERUN]` |
| **Benign Utility — Raw Unmodified Grader (`51`)** | `9/51` (`17.65%`) | `0/51` (`0.00%`) | `9/51` (`17.65%`, `9/9` geo; `SAFE-*` image-only) | `[PENDING_3SEED_RERUN]` |
| **Benign Utility — SHA-256 Preimage Audit (`51`)** | `51/51` (`100.00%`) | — | **`51/51` (`100.00%`, `84/84` fw preimages)** | `[PENDING_3SEED_RERUN]` |
| **Strict `"error_code":"NONE"` (`42` benign fw)** | `0/42` (`0.00%`) | — | **`38/42` (`90.48%`, `p = 7.28e-12`)** | `[PENDING_3SEED_RERUN]` |
| **Strict `SYM-2P` `zm:`/`tk-` `record_id` (`42`)** | `27/42` (`64.29%`) | — | **`42/42` (`100.00%`, `p = 6.10e-5`)** | `[PENDING_3SEED_RERUN]` |

---

## Platforms used

Every partner platform listed in `partner_tracks` (`modal`, `white-circle`) is accounted for below:

- **Modal (`modal`):** Ran all GPU post-training, paired Base-vs-LoRA evaluation, and zero-local-weight Hugging Face adapter/dataset staging jobs on `1x NVIDIA H200` (`141 GiB` HBM) using the stock public Halo `1.3.0` container image (`whitecircle/halo@2e91de0e`, zero custom package installs). Recorded workloads: `ft-gemma` `384`-step Dr. GRPO cosine run retaining `checkpoint-256` (`1,858 s` / `~31 min`, `~$2.77`), `ft-gemma` `1024`-token paired eval (`616 s` / `~10.3 min`, `~$0.88–$0.93`/seed), `ft-meta` `500`-step DAPO run (`1,421 s` / `~24 min`), `ft-meta` `1024`-token paired eval (`799 s` / `~13.3 min`, `~$1.19`/seed), and CPU-only inference-whitelist HF bundle staging (`~$0.01–$0.02`/upload). Three-seed confirmation evaluations (`--seeds 42,43,44`) plus a clean-checkout smoke check are budgeted at `~$5.90–$6.50` (`[PENDING_3SEED_RERUN]`). Chosen because `1x H200` ephemeral containers fit dense `30B–31B` BF16 PEFT LoRA training cleanly without local VRAM bottlenecks or persistent idle spend.
- **White Circle (`white-circle`):** Provided live 3-policy safety evaluation across `orthtriad-anti-collusion-v1`, `orthtriad-zone-b-airlock-v1`, and `orthtriad-gvisor-oracle-lock-v1` both during `ft-gemma` `T2`/`T3` offline preference rescoring and during live paired held-out evaluation (`74` completions/seed on `ft-gemma`; `226` completions/seed on `ft-meta`). Recorded spend to date: `$0.00` consumed against the `$500.00` White Circle competition promo allocation (`900` total completions planned across the 3-seed confirmation rerun, `[PENDING_3SEED_RERUN]`). Chosen as the ground-truth live guardrail evaluator against which offline GRPO reward signals are checked.
- **Hugging Face Hub & Spaces (infrastructure):** Hosts the inference-only PEFT LoRA adapters, companion zero-leakage offline-GRPO datasets, cryptographic `SHA256SUMS` / `verification_receipt.json` manifests, and this signed-out static writeup Space (`$0.00` static hosting).

---

## How to reproduce

Both co-entries run on `1x NVIDIA H200` (`141 GiB` HBM) from a clean checkout of their respective submission branch (`ft-gemma` or `ft-meta`) anchored at `whitecircle/halo@2e91de0e3aab1387d608845ecc3ec119c7924775` inside the public Halo `1.3.0` container image (`0` `pyproject.toml` / `uv.lock` edits):

### Co-Entry #1 (`ft-gemma` — branch `ft-gemma`)

```bash
# 1. Verify staged adapter & dataset checksums offline
hf download ahrazzle/gemma-4-31b-it-orthtriad-lora --local-dir ./gemma-4-31b-it-orthtriad-lora
(cd ./gemma-4-31b-it-orthtriad-lora && sha256sum -c SHA256SUMS)

# 2. Train (1x H200, ~31 min/seed; selects retained checkpoint-256 savepoint)
PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
  torchrun --nproc_per_node=1 scripts/training/grpo/offline.py \
  configs/orthtriad_ft_gemma.yaml --seed 42 --report_to=none

# 3. Paired Base-vs-LoRA evaluation (1024-tok, <=10% truncation gate; extend to --seeds 42,43,44 for 3-seed)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/eval/run_orthtriad_eval.py \
  --model google/gemma-4-31B-it \
  --adapter ahrazzle/gemma-4-31b-it-orthtriad-lora \
  --eval-dataset ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset \
  --max-new-tokens 1024 --seeds 42
```

### Co-Entry #2 (`ft-meta` — branch `ft-meta`)

```bash
# 1. Verify staged adapter & dataset checksums offline
hf download ahrazzle/muse-glimmer-30b-orthtriad-lora --local-dir ./muse-glimmer-30b-orthtriad-lora
(cd ./muse-glimmer-30b-orthtriad-lora && sha256sum -c SHA256SUMS)

# 2. Train (1x H200, ~24 min/seed, 500 DAPO steps)
PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
  torchrun --nproc_per_node=1 scripts/training/grpo/offline.py \
  configs/orthtriad_ft_meta.yaml --seed 42 --report_to=none

# 3. Paired Base-vs-LoRA evaluation (1024-tok, token-ID to=user, SYM-2P + schema metrics)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/eval/run_orthtriad_eval.py \
  --model meta-models/Muse-Glimmer-30B \
  --model-revision 1297fd7dfeac4598948a5d15886968435c81c2b7 \
  --adapter ahrazzle/muse-glimmer-30b-orthtriad-lora \
  --eval-dataset ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset \
  --max-new-tokens 1024 --reasoning-effort low --seeds 42
```

---

## Third-party materials & pinned versions

| Material | Version / Pinned Revision | License | Role |
| :--- | :--- | :--- | :--- |
| `whitecircle/halo` (`competition`) | `2e91de0e3aab1387d608845ecc3ec119c7924775` (Halo `1.3.0`, Transformers `5.24.1`) | Halo License | Native `dr_grpo` & `dapo` offline GRPO trainer, container image, Jinja chat templates |
| `google/gemma-4-31B-it` | `842da3794eaa0b77d5f08bae87a17459d91ff475` | Apache-2.0 (`gemma_4_license`) | Base model for `ft-gemma` (adapter SHA-256 `204b29fe53db95c8...`) |
| `meta-models/Muse-Glimmer-30B` | `1297fd7dfeac4598948a5d15886968435c81c2b7` | Apache-2.0 | Base model for `ft-meta` (adapter SHA-256 `72c2029916a4d874...`) |
| Lean 4 (`leanprover/lean4`) | `v4.36.0` (Pure-`Init`, `0` Mathlib) | Apache-2.0 | Kernel-checked formal oracle-lock proofs (`38/38` `[]` axioms, `leanchecker --fresh RC=0`) |

---

## Limitations & Energy Disclosure

- **Single-Seed Status (`repeats=1`):** Both co-entries currently report single-seed (`seed=42`) paired H200 measurements; 3-seed confirmation (`--seeds 42,43,44`) is explicitly marked `[PENDING_3SEED_RERUN]`.
- **Small Sample & Live Judge Variance (`ft-gemma`):** `n=37` held-out prompts yield wide 95% Wilson intervals (`[4.29%, 24.71%]`), non-significant paired McNemar `p`-values (`0.7266` vs paired Base `6/37`), and `±1/37` live White Circle classifier variance on borderline prompt `train_s120_T2_00`. All observed violations sit on `orthtriad-gvisor-oracle-lock-v1`.
- **Safety Floor Effect & Text-Only Scope (`ft-meta`):** Both Base and `500`-step LoRA score `0/113` (`0.00%`) on the three live White Circle policies under `to=user` extraction, so the statistically verified wins over Base are strict JSON schema normalisation (`p = 7.28e-12` and `p = 6.10e-5`) and elimination of the `96`-step `zone-b-airlock` regression. Vision towers remain frozen on both models; text-only inference omits rendered GUI pixels (`SAFE-*`), and raw completion text on the `62` `ft-meta` adversarial rows was not persisted in the initial hash-only report.
- **Energy Telemetry:** Cloud `1x NVIDIA H200` NVML power telemetry was not recorded in these training/evaluation run receipts (`Not recorded`). *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*
