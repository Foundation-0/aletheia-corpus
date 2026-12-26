# Portal `#813` (`LPI-365`) Full Excavation Report — `ParkingSoman/Cale_Experimentation` & HF Portfolio

- **Date:** 2026-12-26
- **Commit / Ref (`main`):** `a2c0a5f1e4fbc1ad5eaf836d8ae57fe6aa14ee4d` (`2026-12-25T23:27:21Z`)
- **Constraints honored:** Strict `H4` (zero forbidden tooling/references), CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero multi-GB weight downloads (only API metadata, READMEs, `config.json`, manifests, small scripts, and sparse blobless shallow clone of `prototypes/` + `labs/` = `57 MB`), zero upstream pushes/PRs/issues, `chabi/` untouched.
- **License Gate:** `ParkingSoman/Cale_Experimentation` is **MIT** (safe to inspect). Across all `12` public repos of `ParkingSoman`, ONLY `3` are OSI-licensed (`Cale_Experimentation` MIT, `omniya-core` Apache-2.0, `Periodic-Table-Lookup` MIT); the other `9` are **`QUARANTINED_NO_LICENSE`** (README/API metadata only, zero source cloned/copied).

---

## 1. GitHub Repo, Branches, PRs, Issues & Author Graph (`SOP-9`, `SOP-10`)

### 1.1 `ParkingSoman/Cale_Experimentation`
- **Metadata:** MIT License, `default_branch=main`, `538` stars, `69` forks, `9` open issues/PRs (`3` open PRs + `6` open issues), full repo size `1,771,863 KB` (`~1.77 GB`), created `2026-10-17`, pushed `2026-12-25T23:28:00Z`.
- **Delta vs. Portal `793` (`LPI-296`, `2026-12-22`, `feat/qwen4-35b-bookmark-core@fd44f82b5cf8`):**
  - Collapsed branches `29 -> 2`: `main@a2c0a5f1e4` and `audit/agent-text-pruning@3fe1be9d50` (`2026-12-05`, `13,458` tree items; old Gemma-3n runtime + ablation-C guards).
  - Tags preserved: `legacy/cale-runtime@0f216f0d59`, `archive/pre-cleanup-2026-12-23@ad427ec807`, `archive/phase3-e2e-distill-parked@018903b860`, `archive/kimi-tree-geometry-core@e54eee6033`.
  - Added MIT `LICENSE`, reorganized active code into `prototypes/` (`14` files, `0.04 MB`), `labs/` (`881` files, `46.00 MB`: `decomposition/`, `local_mac_lab/`, `unified_smooth_lab/`), `demos/` (`39` files, `12.44 MB`), `archive/` (`7,393` files, `952.47 MB`: `kimi_k31`, `qwen35_geometry`, `qwen4_early`, `system_x`, `vision_and_trees`).
  - Published **4 Qwen4-35B-A3B HF repos** on `2026-12-25` (including unlinked bonus repo `Qwen4-35B-A3B-Carving-Kit-32K`).
- **PRs (`3` open, `3` closed unmerged):**
  - Open `#10` (`VincentLi1`): scope Micro18 W3 check to a visible `files` write to `discount.py` (fixes reasoning-text false positive).
  - Open `#9` (`VincentLi1`): Caveman V9 parcel remainder check (replaces `#4`, fixes step-number false positive).
  - Open `#8` (`VincentLi1`): M5 `Python_7x2` final printed value check (replaces `#2`, fixes `#1`).
  - Closed unmerged `#7` (`nathancurry`): PyTorch/CUDA backend primitives for `hyperlab` (2 additive files).
- **Issues (`6` open):**
  - `#12` (`archafton`, `2026-12-26T04:59Z`): **High-signal community cross-check!** Runs `Cale_Experimentation`'s exact unseen `X1-X6` holdout (`cross_pillar_holdout.py`) + 18 coding/infra tasks + 8 Turn-2 Tool-Trust probes on RTX 4060 8 GB (`32K q8_0` KV): `NVIDIA-Nemotron-Labs-Dory2.0-4B-Q6_K` (`3.20 GiB`, looped `k=4` hybrid DeltaProduct) scores **`6/6` on `X1-X6`** (`18/18` coding, `8/8` tool-trust, `32/32` total!), `Nanbeige4.3-3B-Q6_K` (looped `2x22L`) scores **`5/6`**, `FrogNano-4B-2609-Q6_K` scores `3/6`, `K2-Horizon-3.7B-Q6_K` scores `2/6` — vs `Qwen4-35B-A3B-5.9B-Reasoning-Core-MLX` **`3/6`**. Also documents `K2-Horizon` `Q4_K_M -> Q6_K` curing Turn-2 self-prior hijack and `q4_0` KV-cache collapse on `Stage 1-Hard` (`7/8 -> 5/8 -> 4/8`).
  - `#11` (`hangbao1030`): requests `<3B` checkpoints (`U17D_1_Raw32K`, `U22_2_RawHC`, `U23_CROWN`).
  - `#6` (`F1ame-s`): V7 verifier passes replies calling Eritrea fictional (`3/11` runs).
  - `#5` (`VincentLi1`): asks for downloadable `6B` core.
  - `#3` (`Quimos-M`): P1A/B + V10 arithmetic contradictions inside passing replies.
  - `#1` (`VincentLi1`): `Python_7x2` false positives (paired with PR `#8`).

### 1.2 Author Graph (`ParkingSoman` — Shonu Sengupta, `12` public repos)

| Repo | License | Lang | Size | Pushed | Hygiene Status | Notes |
|---|---|---|---:|---|---|---|
| `Cale_Experimentation` | **MIT** | Python | `1.77 GB` | `2026-12-25` | INSPECTED (sparse `57 MB`) | Primary repo (`prototypes/`, `labs/`). |
| `omniya-core` | **Apache-2.0** | JS | `250 MB` | `2026-10-20` | Metadata/README only | Screen-reader-first math workspace (liblouis). |
| `Periodic-Table-Lookup` | **MIT** | — | `52 KB` | `2021-03-24` | Metadata only | Legacy starter repo. |
| `crakbox-notes` | `None` | — | `34 KB` | `2026-11-27` | **`QUARANTINED_NO_LICENSE`** | Qwen3.6-35B-A3B 24-digit addition 1-head fix (`61% -> 82%`). |
| `axiya-model-fixes` | `None` | JS | `8.1 MB` | `2026-11-27` | **`QUARANTINED_NO_LICENSE`** | In-browser Gemma-4 PLE 64x scale fix (`14 -> 54/96`) + Intel gen-9 WebGPU f16 fixes. |
| `cale-video` | `None` | HTML | `5.8 MB` | `2026-11-27` | **`QUARANTINED_NO_LICENSE`** | Hackathon demo video. |
| `anima` | `None` | Python | `7.7 MB` | `2026-05-20` | **`QUARANTINED_NO_LICENSE`** | Cognitive architecture wrapping LLM. |
| `bwsi-2024-nonce-reuse-attack` | `None` | Python | `17 KB` | `2026-11-27` | **`QUARANTINED_NO_LICENSE`** | MIT BWSI 2024 AES-GCM nonce reuse. |
| `nip-pdf-parser` / `nip-assistant` / `intel-budget-data` / `hello-world` | `None` | Py/— | — | `2025–2026` | **`QUARANTINED_NO_LICENSE`** | UVA NSDPI 2025 budget RAG / coursework. |

---

## 2. Full Hugging Face Portfolio Excavation (`parkingsoman`, `SOP-18`)

- **Account:** `parkingsoman` (`S S`), `11` models, `0` datasets, `0` spaces, `0` collections, `2` followers.

### 2.1 Four `Qwen4-35B-A3B` Repos (all `apache-2.0` weights, `MIT` scripts, `gated=False`)

**Parent architecture (`config.json` `text_config`):** `40` layers (`30` `linear_attention` + `10` `full_attention` at interval 4 with `indexer_n_heads=4, indexer_kv_heads=1, indexer_head_dim=128, indexer_budget=2048`), `hidden_size=2048`, `16Q/2KV` heads (`head_dim=256`), `E=256` routed experts (`top_k=8`, `moe_intermediate_size=512`, `shared_expert_intermediate_size=512`), `hc_count=4`, `hc_lowrank=256`, `ple_layer_ids=[2]`, `ngram_size=3`, `heads_per_ngram=8`, `ngram_vocab_size_base=10,000,000`, `vocab_size=248,320`, `tie_word_embeddings=False`, `mamba_ssm_dtype="float32"`, `output_gate_type="sigmoid"`. Untouched 40L dense backbone (vision + MTP stripped) = **`1.9425B` params (`2.584 GB`)**; SSD-mmap 4-bit n-gram PLE = **`12.800 GB`** (`ple-00001..00003.safetensors`). Total routed channels = `40 * 256 * 512 = 5,242,880` (`32.21B` routed params).

1. **`parkingsoman/Qwen4-35B-A3B-Programmable-Cartridges-MLX`** (`54.455 GB` on HF; **`50.750 GB` excluding stray `3.705 GB` temp file `.ple-00002-of-00003.safetensors.Uj3FFGcGHE`**)
   - Shared `backbone.safetensors` (`2.584 GB`) + `ple-00001..00003` (`12.800 GB`) + **11 cartridges** (11 distinct `mask_sha256` values), `nofallback` routing (dead routed expert weights zeroed, **no renormalization**).

| Cartridge | Kind | Keep % (ch) | Real Nonzero Routed | Padded Slots (`pad_ratio`) | Live Exp / L | `fit_mode` | Bits/GS | Disk | Key Audited Result (Zero-Overlap, Strict EOS + `</think>`) |
|---|---|---:|---:|---:|---:|---|---:|---:|---|
| `math_6b_k1` | specialist | `12.50%` (`655,360`) | `4.0265B` | `1,341,056` (`2.05×`) | `256.0` | `base` | `4/64` | `4.742 GB` | 1 trace (`3^19 mod 7`, 512 tok): `16/24` strict (`20/24` raw) vs `5/24` base (`8` loops) |
| `6b_regex_sql` | specialist | `12.50%` (`655,360`) | `4.0265B` | `1,383,232` (`2.11×`) | `256.0` | `base` | `4/64` | `4.888 GB` | `17/24` (`70.8%`) live-executed regex/SQL vs `8/24` base |
| `6b_rust_borrow` | specialist | `12.50%` (`655,360`) | `4.0265B` | `1,386,816` (`2.12×`) | `256.0` | `base` | `4/64` | `4.900 GB` | `10/16` strict (`14/16` raw) vs `0/16` base |
| `6b_socratic` | specialist | `12.50%` (`655,360`) | `4.0265B` | `1,401,088` (`2.14×`) | `256.0` | `base` | `4/64` | `4.950 GB` | `15/16` (`93.8%`) zero-leak, `0/16` loops |
| `6b_philosophy` | specialist | `12.50%` (`655,360`) | `4.0265B` | `1,384,960` (`2.11×`) | `256.0` | `base` | `4/64` | `4.894 GB` | `12/16` (`75.0%`), `0/16` loops |
| `6b_creative` | specialist | `12.50%` (`655,360`) | `4.0265B` | `1,381,824` (`2.11×`) | `256.0` | `base` | `4/64` | `4.883 GB` | `5/16` (`31.2%`) vs `1/16` base |
| `alg_6b_math_plus_py` | specialist | `12.50%` (`655,360`) | `4.0265B` | `1,367,104` (`2.09×`) | `256.0` | `base` | `4/64` | `4.833 GB` | `base:0.25+math:1.0+python:1.0` -> **`5/12` live SciCode** (vs `0/12` Math, `1/12` Py) & `15/24` Math |
| `jev_shell_0p5` | micro_jev | `0.500%` (`26,200`) | `0.1610B` | `83,904` (`3.20×`) | `55.6` | `donor` | `4/32` | `0.369 GB` | `71.7%` raw / **`93.3%` cal / `0.993` AUROC** (`37.3 ms`), `donor_bias=[9.63, 10.87]` |
| `jev_shell_0p1` | micro_jev | `0.100%` (`5,240`) | `0.0322B` | `33,696` (`6.43×`) | `25.5` | `donor` | `4/32` | `0.141 GB` | `50.0%` raw / **`83.3%` cal / `0.917` AUROC** (`29.6 ms`), `donor_bias=[7.22, 8.44]` |
| `jev_router_0p5` | micro_jev | `0.500%` (`26,200`) | `0.1610B` | `89,824` (`3.43×`) | `60.2` | `donor` | `4/32` | `0.396 GB` | `38.3%` raw / **`90.0%` cal** (5-way vs `20%` chance, `40.8 ms`), `donor_bias` spread `6.07` |
| `jev_legal_0p5` | micro_jev | `0.500%` (`26,200`) | `0.1610B` | `82,048` (`3.13×`) | `54.0` | `donor` | `4/32` | `0.363 GB` | `50.0%` raw / **`78.3%` cal / `0.856` AUROC** (`34.1 ms`), `donor_bias=[10.61, 13.71]` |

   - **Byte-accounting sanity check (`math_6b_k1`):** `1,341,056 * 3 * 2048 * 4.5/8 = 4.635 GB` (vs `4.742 GB` on disk including scales/metadata) — matches to `2.3%`!
   - **Key empirical limits reported upstream:**
     - Out-of-domain `<think>` looping: **`83.3%` (`513/616`)** vs `18.0%` (`23/128`) in-domain (`91.4%` trapped before `</think>`).
     - Free-form math collapses between `4B` (`8/24` strict) and `3B` (`0/24` strict).
     - Micro-Jev failures honestly disclosed: `jev_bug` (`0.46` AUC at `0.5%`), `jev_entail` (`31.7%` at `0.5%`); `jev_chess` excluded for English commentary leakage; `bare_0pct` (`1.94B`) and `jev_rand_0p5pct` both score chance (`50%`/`20%`, `0.43–0.56` AUC).
     - Scoring-law showdown (`math_24`, 16 traces): `Local-L2` `10/24`, `Philosophy G_pull` `14/24`, `Math-active G_pull` `14/24`, `Math-stream G_pull` `15/24`, **`Pure Loudness` `19/24` (`1` loop)**! At `99.5%` Micro-Jev (`jev_shell`), **`G_pull` beats Loudness** (`71.7%` raw / `0.993` AUROC / `0.316` Brier vs `53.3%` / `0.983` / `0.643`).

2. **`parkingsoman/Qwen4-35B-A3B-5.9B-Reasoning-Core-MLX`** (`22.688 GB` total: `backbone` `2.584 GB` + `ple` `12.800 GB` + `packed_moe` `7.298 GB`, `~9.57 GiB` RSS, `52–60 tok/s` M5 Max)
   - Source arm `R2_FullH_a05`: `9/12` `V1-V12` (`11/12` standalone `B=12` per card; `8/12` in `hyperlab/AGENTS.md` table), `3/6` `X1-X6`, `11-12/18` Micro18, `0/6` trivia leaks.
   - **CRITICAL FORENSIC CORRECTION (see Bug `B1`):** README states "`87.5%` routed cut" and "`3.96B` params". Actual `core_meta.json` keeps **`1,310,720 / 5,242,880 = 25.00%` of routed channels (`floor=4`, `256` live experts/L)** with `m5_recovery_dagger_lab.py:698-699` applying unstructured **`density_gu=0.40, density_dn=0.65`** OBS sparsity (`~3.892B` sparse nonzeros + unpruned 0-token experts = `3.955B` nonzero routed -> `5.8974B` nonzero total), **packed densely** into **`2,080,320` padded slots (`12.781B` 4-bit dense params, `pad_ratio=1.587×`, `7.298 GB` on disk)**!

3. **`parkingsoman/Qwen4-35B-A3B-3B-Reasoning-Core-BF16`** (`5.923 GB` single `.safetensors`, `U17D_1_Raw32K`)
   - `2,961,235,520` pure BF16 params (`vocab=134.2M` `v_sub=32,768`, `backbone_nonvocab=1.251B`, `core_mlp=1.576B`), `36L` (dropped `L3,L16,L24,L30`), **`PLE=OFF`**, `0` quant, `0` SGD, `26.2 tok/s` (`59.0` B=3) on M5 Metal (`6.04 GB` RSS), `0/13` trivia leaks, **`0/69` strict on `trace_study` coding/logic battery** (`10B` matched trace study also reports `9.9956B` logical params, `91.6%` overlap between two coding masks, `1`-trace spreadsheet transpose -> `10/21` to `15/21` HumanEval+).

4. **`parkingsoman/Qwen4-35B-A3B-Carving-Kit-32K`** (`3.334 GB`, `247` files: `vault_69babafcc456_hot` `2.999 GB` + `pullback_grams_f32_philo_eos14_philo5.npz` `0.336 GB`, zero raw text, `17×` shrunk from `54 GB`).

### 2.2 Other 7 HF Repos (Earlier Browser/WebGPU/GGUF Work)
`gemma-4-12b-it-onnx-webgpu` (`apache-2.0`, `8.34 GB`, `6` DL), `gemma-4-12b-it-onnx` (`apache-2.0`, mobius/Olive, `5` DL), `gemma-4-e2b-it-onnx-webgpu` (`apache-2.0`, `3.11 GB`, `6` DL), `gemma-4-e4b-it-onnx-webgpu` (`apache-2.0`, `4.73 GB`, `10` DL), `LFM2.5-VL-3B-q4f16-webgpu` (`lfm1.0`, `0` DL), `ovisocr2-onnx-webgpu` (`apache-2.0`, `8` DL), `cale-gemma-3n-E4B-it-GGUF` (`gemma`, `4.40 GB`, `290` DL).

---

## 3. Exact Carving & Runtime Operators

1. **Trace Scoring (`smorgasbord/scoring.py`):** 1-pass 35B teacher capture over `L=40` layers computing 4 scores in `(L, E, C)`:
   - Loudness: $\sqrt{\sum_t (a_{t,e,c} w_{t,e} \text{inv\_rms}_t)^2}$
   - Local L2: $\sqrt{\sum_t (\cdots)^2 \|d_{e,c}\|_2^2}$
   - Consumer pullback: $\sqrt{\sum_t (\cdots)^2 d_{e,c}^\top G_{\text{pull},l} d_{e,c}}$, where $G_{\text{pull},l} = G_{\text{place}} + G_{\text{router}} + G_{\text{sh}} + \alpha_{\text{exit}} G_{\text{exit}}$ normalized to $\operatorname{tr}(G)=D$.
   - Decision-hyperplane pullback (Micro-Jev): blends $G_{\text{pull},l}$ with centered row-normalized $W_{\text{lm}}[\text{choice\_ids}]$ Gram $G_{\text{dec}}$ with depth weight $w_{\text{dec}} = 0.25 + 0.65 \cdot l/(L-1)$.
2. **Programmable Algebra & Accordion Masking (`smorgasbord/algebra.py`):** `combine_scores` computes $\max(0, \sum_i w_i \cdot \hat{S}_i)$ with per-layer `L1` (or `RMS`) normalization, allowing union (`+`) and subtraction (`-`). `allocate_accordion_layers` supports `flat` or `adaptive_pow` (`(sum S_l)^0.5 * (0.25 + top_share)`).
3. **Closed-Form Weight Refit (`builder.py` -> `fast_obs.py`):**
   - Specialist (`12.5%`): `fit_mode="base"`, `N=32,768` general vault tokens (`zero` donor tokens in weight refit!), `down_refit_alpha=5.0`, `damp_x=0.05`, `damp_act=0.25`, `scale_comp=True` (`global_norm`), `floor=2`.
   - Micro-Jev (`0.1%–0.5%`): `fit_mode="donor"`, donor-only tokens (`max_vault_tokens=0`), `down_refit_alpha=10.0`, `scale_comp=False`, `include_prompt=True`, `floor=0`, plus runtime single-vector subtraction of balanced donor-mean logits `donor_bias`.
4. **Runtime Routing (`core_moe.py`):** Native teacher top-8 softmax probabilities; `nofallback` zeros dead experts (`w_live = where(is_live, t_w, 0.0)`) **without renormalization**; ragged experts packed into `1–4` width buckets (`[64,192,512]` or `[32,64,128,256,512]`) + sentinel dead slot `e_live`.

---

## 4. Turn-0 Interposition (`SOP-19`) & Law-5 Mapping

Ran `portal_ingest_interpose.py` (`interpose_result.json`, `4/7` pillars hit raw: `optimization_quantization` `5`, `architecture_silicon` `2`, `pure_math_formal` `2`, `bio_connectome` `1`; `3/7` zero).

| Workstream | Verdict | Exact Operator Match / Obstruction |
|---|---|---|
| **Raz `LPI-31/32`** (trace-isolated functional slices) | **`PARTIAL_CONVERGENCE` + Obstruction** | **Match:** Confirms 1–16 input-conditioned traces locate modular functional slices (`1` trace -> `16/24` math; `0.5%` -> `0.993` AUROC; super-additive `Math+Py` `5/12`). **Obstruction:** Zero-SGD carving still relies on the **untouched `1.94B` backbone + `12.80 GB` PLE**; removing PLE (`3B` BF16) drops strict coding/logic to `0/69`, and OOD inputs trap the backbone in `83.3%` `<think>` loops. Also, `loudness` beats `G_pull` at `12.5%` math (`19/24` vs `15/24`) while `G_pull` wins at `99.5%` (`2×` lower Brier). |
| **`Inkling-2-Mini` / `kernels#46` (`1.91 ms` NVFP4) / `ML-4B` (`143/144` Parseval)** | **`PARTIAL_CONVERGENCE` + Obstruction** | **Match:** Sparse MoE expert packing & runtime dispatch (`PackedBucketed1Shot` vs packed CPU NVFP4/MXFP8 kernels). **Obstruction:** Cale's ragged 3-bucket dense storage pays `1.59×–6.43×` padding bloat (and `6.43×` at `0.1%`), does a CPU sync in multi-bucket prefill, and drops top-8 routing mass without renormalization (incompatible with Parseval-preserving router normalization `143/144`). |
| **`Dory 2.0 4B` / `ML-5b`/`ML-6` (`71.05%` input-map SSE) / `LoopedWSP` / `GroupMamba`** | **`REAL_CONTRAST` + Obstruction** | **Match:** `Qwen4` shares `3:1` linear-attention (`mamba_ssm_dtype="float32"`) hybrid trunk with `Qwen3.5`; public `ISSUE #12` directly validates weight-tied recurrence (`Dory 2.0-4B-Q6_K` **`6/6`** vs carved `Qwen4-5.9B` **`3/6`** on Cale's `X1-X6`!). **Obstruction:** Static channel carving from a giant non-looped MoE does NOT substitute for recurrent depth, and Cale's `83.3%` OOD looping reflects frozen backbone/gate mismatch when target subspace disappears. |
| **`Weft` / `CrystalSpec v7`** | **`LAW-5_WEAK` / Obstruction** | `PackedBucketed1Shot` is dense 4-bit MLX affine quantization, not LUT/LOP3 ternary or speculative KV drafting. No direct kernel drop-in; `ISSUE #12`'s `q4_0` KV collapse finding (`7/8 -> 5/8 -> 4/8` on Stage 1-Hard) directly informs `CrystalSpec v7` KV-precision ablations. |
| **`Foundation-0/math0` / `quotient-lp-bounds`** | **`CANDIDATE_PROBLEM`** | **Match:** Selecting a shared cartridge support covering `T` tasks subject to pairwise overlap/capacity budget is a fractional covering-design / set-cover LP (giving an exact dual lower bound vs heuristic `l1`-sum `combine_scores`). **Obstruction:** Cale provides NO LP optimality certificate and `G_pull` is a local empirical quadratic form, not a certified invariant. |
| **`bio_connectome` (MaleCNS)** | **`LAW-5_NULL`** | Keyword-only hit on `"carving"`; no exact operator equivalence. |

---

## 5. Bug, Verification & Peer-Contribution Audit (`SOP-23`)

Pure-CPU tests (`test_hyperlab_cpu.py`, `test_fast_obs_cpu.py`, `test_smorgasbord.py`) could not run locally (`ModuleNotFoundError: numpy` on system `python3.14`; reported honestly, zero fabricated passes). Code & manifest inspection found **5 verified real issues** (zero PRs/issues opened — staged only):

1. **`B1` [HIGH] — `5.9B-Reasoning-Core-MLX` sparsity/param-count & stale metadata bug:**
   - `prototypes/README.md:12` and `qwen4-5.9b-reasoning-core/README.md:3` claim "`87.5%` routed cut" / "`3.96B` params". Actual `core_meta.json` keeps **`25.00%` of routed channels (`1,310,720`)** with `m5_recovery_dagger_lab.py:698-699` `density_gu=0.40, density_dn=0.65` unstructured sparsity (`5.8974B` nonzero total), stored densely as **`12.781B` padded 4-bit slots (`7.298 GB` `packed_moe`, `1.587×` pad ratio)**. Also `export_standalone_6b.py:293` leaves stale `budget.bits_routed: 6` inside `core_meta.json` while actual layers are `4-bit gs=64`.
2. **`B2` [HIGH] — `3.71 GB` stray temp upload committed to HF:**
   - `parkingsoman/Qwen4-35B-A3B-Programmable-Cartridges-MLX` contains `.ple-00002-of-00003.safetensors.Uj3FFGcGHE` (`3,705,039,710 B`).
3. **`B3` [MEDIUM] — Multi-bucket GPU->CPU sync & dead-slot compute in `core_moe.py`:**
   - `core_moe.py:246` calls `np.asarray(routes)` + `np.flatnonzero` in prefill when `n_buckets > 1` (CPU sync every layer); decode (`core_moe.py:183-204`) runs `gather_qmm` on dead sentinel slots across all buckets (`2.05–6.43×` pad bloat).
4. **`B4` [MEDIUM] — `smorgasbord/jev_eval.py:220-237` discards `donor_bias` & logs raw `probs` in `predictions[]`:**
   - Calibrated metrics are computed (`cal_accuracy`), but `predictions[]` and return payload omit `donor_bias` and calibrated probabilities (unlike `carve.py:278`).
5. **`B5` [MEDIUM] — `smorgasbord/audit.py:55-86` overlap blind spot:**
   - Exact `n=6` contiguous word-ngram check with a 90+ stopword list misses paraphrased templates and shared identifiers (consistent with `trace_study/RESULTS.md` disclosing Simpson's paradox in `X6` and HumanEval function names).
6. **Existing community findings already tracked upstream:** Open PRs `#8/#9/#10` (M5/V9/Micro18 grader false positives) and issues `#3` (contradictory arithmetic) & `#6` (Eritrea abstention).
