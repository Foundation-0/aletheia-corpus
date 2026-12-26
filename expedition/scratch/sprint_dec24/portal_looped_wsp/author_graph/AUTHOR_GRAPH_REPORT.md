# Author-Graph Excavation Report — `mbzuai-oryx` / `ahmedheakl` / `amshaker` Sibling Repos (`LPI-363b`, Portal 811)

**Date:** 2026-12-26 · **Portal ID:** `811` · **Ledger ID:** `LPI-363b` (extends `LPI-363` / Portal 810) · **Constraints:** Strict H4 (**zero Claude usage**, **zero local CUDA**, **zero `chabi/` touched**, **zero external GitHub PRs/issues opened**). All verification executed read-only via `gh api` + CPU-only (`CUDA_VISIBLE_DEVICES=""`) scripts. `VQS` (no license) was **quarantined** (metadata + README concept only; zero code fetched/cloned/copied).

---

## 1. Repository Inventory & Freshness (`SOP-9`, `K-11`)

| Repo | License | Stars / Forks | Size (KiB) | Default / Branches | Last Push (`HEAD` SHA-8) | Open PRs / Issues | Paper / HF | Code Coverage Audited |
|---|---|---:|---:|---|---|---|---|---|
| `ahmedheakl/CASS` | `MIT` | `38 / 2` | `86,088` | `main`, `website` | `2026-08-17` (`71c767c9`) | `0 / 0` | ACL 2026, `arXiv:2505.16968`, `MBZUAI/cass`, `ahmedheakl/cass-*` | **16/16** non-asset files (`hipify/*`, `stackv2_scripts/*`, `README.md`) |
| `ahmedheakl/Guaranteed-Guess` | `MIT` | `8 / 1` | `88,124` | `main`, `website` | `2026-08-17` (`89cf7a42`) | `0 / 0` | EMNLP 2025, `arXiv:2506.14606`, `ahmedheakl/gg-*` | **12/12** non-`bringup-bench` files (`inference.py`, `eval/*`, `train/*`, `README.md`) |
| `mbzuai-oryx/S2-JEPA` | `Apache-2.0` (+ retained MIT upstream) | `11 / 0` | `25,789` | `main`, `project_page` | `2026-12-19` (`837de72e`) | `0 / 0` | ICLR 2027, `arXiv:2612.29447`, OpenReview `xf3A7EBait` | Core math/code (`ar_jepa.py`, `rectified_lpjepa.py` loss & method, `lars.py`, `metrics.py`, configs, `README.md`) |
| `amshaker/GroupMamba` | `MIT` | `145 / 9` | `49,654` | `main`, `gh-pages` | `2025-03-22` (`c1800ed2`) | `0 / 5` (`#1,#2,#4,#5,#6`) | CVPR 2025, `arXiv:2407.13772`, `Abdelrahman-shaker/GroupMamba-*` | Core model & CUDA scan (`groupmamba.py`, `ss2d.py`, `csms6s.py`, `selective_scan_common.h`, `cus`/`cusoflex` fwd `.cuh`, `README.md`, all 5 issues) |
| `ahmedheakl/VQS` | **`NONE` (Quarantined)** | `9 / 0` | `6,587` | `main`, `gh-pages` | `2026-09-30` (`ab15561a`) | `0 / 0` | `arXiv:2609.33855`, `ahmedheakl/VQS` (HF) | **Metadata + README concept ONLY** — `vqs/` NOT fetched, NOT cloned, NOT copied |

*Note on repo size bloat:* `GroupMamba` commits compiled Python 3.10 Linux `.o`/`.so` build artifacts under `kernels/selective_scan/build/`; `Guaranteed-Guess` vendors `315` `eval/bringup-bench/` files; `CASS`/`Guaranteed-Guess` include `assets/*.png` and `website` branches. Note also `CASS` & `Guaranteed-Guess` **have NOT released training or full test-harness evaluation scripts** (both explicitly marked `[ ]` TODO in their READMEs).

---

## 2. Bare-Operator Excavation (`K-11`, Stage A $\to$ Stage B)

### 2.1 `amshaker/GroupMamba` (MIT, CVPR 2025)
- **Actual architecture (`classification/models/groupmamba.py:83-188`):**
  - Splits $C$ channels into 4 groups of $C/4$ (`torch.chunk(x, 4, dim=-1)` at line `138`), applying 4 independent single-direction **`SS2D`** blocks (`d_state=1`, `expand=1`, `d_conv=3`, `forward_type="v2"` -> Mamba-1 `SelectiveScanCore`, **NOT** Mamba-2 SSD!) along 4 spatial traversals (`CrossScan_1..4`: row-fwd, col-fwd, row-rev, col-rev).
  - **Open Issue #6 answered:** User asked whether code concatenates 4 VSSS blocks or 4 SSD blocks — it concatenates 4 `SS2D` blocks running Mamba-1 rank-1 scalar affine scan (`float2(a, b)` with `(a_1 a_0, a_1 b_0 + b_1)` in `selective_scan_common.h:91-95` and `cus/selective_scan_fwd_kernel.cuh:153-156`), **not** Mamba-2 SSD.
  - **Open Issue #5 answered (`groupmamba.py:147`):** `x_mamba = torch.cat([x_mamba1..4], dim=-1) * self.skip_scale * x` is a **Hadamard multiplicative residual** (bilinear $s \cdot x \odot \operatorname{SSM}(x)$ with a single scalar `skip_scale` initialized to `1`), followed by SE channel modulation `fc_out_2 = sigmoid(fc2(relu(fc1(mean_HW(x)))))` (line `152`), **reusing the exact same `self.norm`** (`LayerNorm`, lines `129` and `154`) across both the pre-scan input `x` and the post-multiplicative SE-modulated output `x_mamba`!
  - **Channel divisibility:** `tiny=[64,128,348,448]`, `small=[64,128,348,512]`, `base=[96,192,424,512]` (`groupmamba.py:434,446,458`). Stage-3 group widths are **`87`** (`tiny/small`, odd, `87 mod 8 = 7`) and **`106`** (`base`, `106 mod 8 = 2`), breaking Tensor Core / warp 8/16-element alignment; SE reduction `input_dim // 16` truncates to `21` and `26`.
  - **`ClassBlock` degenerate 1×1 scan (`groupmamba.py:183-187`, `395`):** Calls `forward_cls(x, 1, 1)` on the single CLS token `(B, 1, C)`, invoking all 4 `SS2D` scans + 3×3 `conv2d` on a $1\times 1$ grid (verified CPU `max diff = 0.0` across all 4 scan directions!).
  - **`fp16` silent promotion (`groupmamba.py:126-127`):** Casts `fp16 -> fp32` without casting back.
  - **Global state mutation on import (`ss2d.py:17-19`):** Sets `cudnn.enabled=True`, `cudnn.benchmark=True`, and `cudnn.deterministic=True` unconditionally at module import.
  - **CUDA scan kernel (`cus/selective_scan_fwd_kernel.cuh`, `cusoflex/selective_scan_fwd_kernel_oflex.cuh`):** Classic Tri Dao Mamba-1 `cub::BlockScan` (`BLOCK_SCAN_WARP_SCANS`, `MAX_DSTATE=256`, `exp2f(delta*A*log2e)`). Note `oflex` (`kNLoadsOutput = sizeof(output_t)*kNLoads/kNBytes`) assumes `sizeof(output_t) >= sizeof(input_t)` (FP32 out from FP16/BF16 in).

### 2.2 `mbzuai-oryx/S2-JEPA` (Apache-2.0, ICLR 2027)
- **Core math (`solo/losses/rectified_lpjepa.py`, `solo/methods/rectified_lpjepa.py`, `solo/methods/ar_jepa.py`, `solo/utils/lars.py`):**
  - Base objective: `invariance_loss` (view MSE) + `rdmreg_loss` (1D Sliced Wasserstein $W_2^2$ via `torch.sort` along `num_projections=8192` directions against rectified Generalized Gaussian $Y = \operatorname{ReLU}(X)$, $X \sim \operatorname{GN}_p(\mu, \sigma)$).
  - **Hard-forward / smooth-backward surrogate (`rectified_lpjepa.py:41-55`):** `ReLUGeluGrad` computes hard `torch.relu(x)` forward (preserving exact-zero $L_0$ sparsity) and exact-erf GELU derivative $\Phi(x) + x\phi(x)$ backward (keeping inactive coordinates receiving gradient; default off).
  - **Two closed-loop reference-free feedback controllers (`ar_jepa.py:72-320`):**
    1. *Sparsity pacing:* Estimates top Hessian eigenvalue $\lambda_{\max}$ via 5-step power iteration on a fixed seeded batch + fixed projections (`CURVATURE_SEED = 20260803`, `create_graph=True` on detached deepcopy scratch). Steps $\mu \leftarrow \max(\mu - \Delta, \mu_{\min})$ with $\Delta = 0.05$ (`fast_slope < -0.02`) or $0.025$, **holding** when $|\Delta \log \lambda_{\max}| > 2\sigma_{\text{prior}}$ (excluding newest diff from $\sigma_{\text{prior}}$ so a spike cannot mask itself!).
    2. *Magnitude correction:* Measures warm-up reference active fraction $f_{\text{ref}}$ and EMA $f_t$, computing **`m* = sqrt(f_ref / f_t)`** (`ar_jepa.py:224-228`), ramping target arc-length $T = m^* \cdot (\text{path}/\alpha) \cdot r$ (`r` grows by `1.05x` up to `6.0` only when curvature slope $\le 0$, delivery $\ge 0.9$, no spike hold), and updating $\alpha \leftarrow \operatorname{clamp}(\alpha \cdot \operatorname{clamp}((T/\text{path})^{0.7}, 0.5, 2.0), 0.1, 10.0)$.
    3. *Dual eligibility gates:* Gate 1 (`lars.py:152-156,176`) checks warm-up share of LARS tensors hitting `clip_lr` saturation (`lars_lr / lr >= 1`, threshold `>= 0.95`); Gate 2 (`ar_jepa.py:293-296`) checks empirical `mean_delivery <= 0.948` and `movement_slope <= -0.005` over epochs `11..14` and `8..18` (hardcoded CIFAR-100/IN-100 thresholds!).
  - **Evaluation (`s2jepa_eval/metrics.py`):** Reports exact-zero $L_0$ sparsity, unused coordinates, CSR `float32` bytes/sample (`data+indices+indptr`), cosine kNN@1/10, and top-$k$ coordinate class purity.

### 2.3 `ahmedheakl/CASS` (MIT, ACL 2026)
- **Scope reality check:** Only dataset-curation (`stackv2_scripts/*`) and `hipify/` wrapper scripts are published; **no training, model, or `CASS-Bench` evaluation harness** exists in the repo (`README.md` TODOs).
- **Bare operator:** Pairs CUDA source/SASS (`nvcc -std=c++17 -Xcompiler=-Os -arch={arch}` + `cuobjdump --dump-sass`, `disassemble_cuda.py:13-22`) with AMD HIP (`./hipify-clang --cuda-gpu-arch sm_80`, `hip_from_repo_structure.py:24`) sourced from `bigcode/the-stack-v2-dedup` via SoftwareHeritage S3. Models (`cass-{src,smA100,sm4090}-{1.5b,3b,7b}`) are standard autoregressive LLMs extracting code via fragile fence splitting (`response.split("```amd")[-1].split("```")[0]`).

### 2.4 `ahmedheakl/Guaranteed-Guess` (MIT, EMNLP 2025)
- **Scope reality check:** Only `inference.py`, `train/curate_data.py` + `compile_{arm,x86}_clang.py`, and two edit-distance eval scripts (`eval_bringupbench.py`, `eval_huamaneval.py`) plus vendored `bringup-bench` are published; **no training script and NO compile-and-execute unit-test verifier** exist in the repo!
- **Bare operator:** Autoregressive x86→ARM64/RISC-V64 assembly transpilation (`asm2asm_1.5B`, greedy or `num_beams=8`, `max_new_tokens=32_000`) with README-described post-hoc test-suite acceptance oracle (unreleased in code; released eval scripts compute Levenshtein edit distance only!).

### 2.5 `ahmedheakl/VQS` (Quarantine Note — NO LICENSE)
- **Strict quarantine:** GitHub `license: null`. Only repository metadata (`arXiv:2609.33855`, `ahmedheakl/VQS` HF Qwen3-VL-2B) and `README.md` were read via `gh api`. Zero source files fetched, cloned, inspected, or copied.
- **Concept summary (for non-infringing hygiene & literature tracking only):** Instead of majority-vote or judge labels (claimed 24% / 18% error on 500 human-checked VLM items), VQS parses images into schema-constrained JSON records, runs 70 fixed template programs to compute exact answers + hop counts, and filters via (i) claim-level visual read-back, (ii) blind-image gate (`<= 2/4` without image), and (iii) rollout difficulty band (`0 < correct < 8` of 8 rollouts) before GRPO.

---

## 3. Turn-0 Interposition & Exact-Operator Convergence Matrix (`SOP-19`, Law 5)

`portal_ingest_interpose.py` on label-stripped bare operators (`interpose_result.json`, `rag_available=true`): **4/7 keyword pillars hit**, **2 genuine + 2 regex false-positive nulls audited**:
- `[HIT — REAL]` `architecture_silicon` (`score=3`, `recurrence` genuine; `hadamard` = elementwise product, **not** FWHT; `rollout` = VQS concept). Archive anchors: `track-s164`, `track-s156b`, `track-s126`, `track-s189`.
- `[HIT — REAL]` `optimization_quantization` (`score=1`, `sparsity`). Archive anchors: `track-s77`, `track-s31`, `track-s67`, `track-s175d`.
- `[NULL — Law 5]` `bio_connectome` (`spike` = Hessian curvature spike, **not** neural spike) & `historical_heritage` (`bayt-al-hikma`, `recurrence` = rank-1 SSM scan, **not** classical manuscript operator).

| Target Repo | Internal Stack Anchor | Verdict | Exact Mathematical Convergence **or** Law-5 Obstruction |
|---|---|---|---|
| `GroupMamba` | `Dory 2.0 4B` (Mamba-2/GDP hybrid, `LPI-336`) + `KH + QC-5 + V` (`ML-5`) + `Gemma-4` post-RMSNorm (`#8398`) | **EXACT SEAM + OBSTRUCTION** | (1) `SSMScanOp` `float2(a,b)` is the scalar rank-1 special case of `Dory 2.0` Gated DeltaNet / `kernels#41` packed S5 associative prefix scan (obstruction: `d_state=1` scalar decay vs non-commutative matrix/Householder delta update in GDP). (2) `groupmamba.py:129,154` **reuses a single `LayerNorm` `diag(gamma)`** across pre-scan `x` AND post-Hadamard SE-modulated `x_mamba`, plus diagonal `sigmoid(fc2)` channel gate — exact same axis-aligned centralizer wall `[R, diag(gamma)] = 0` that kills `99.9756%` of `Gemma-4` post-RMSNorm rotation DOFs (`288 / 1,178,880` surviving, `#8398`)! (3) Stage-3 odd group width `87` (`tiny/small`) warns against unaligned group splits in `Moissanite-Labs/kernels` warp/Tensor-Core paths. |
| `Guaranteed-Guess` | `CrystalSpec v7` / `Inkling-2-Mini` / `Moissanite-Labs/kernels#40` | **LAW-5 OBSTRUCTION (on decoding) / NARROW SEAM (on gating)** | **NOT** speculative token-draft decoding (`SuffixAutomaton + Tier-1 + KV rollback` in `KG-337B`!). It is full-sequence autoregressive assembly transpilation + post-hoc test oracle (`beam=8`). Calling it speculative decoding would be label smuggling. Narrow valid seam: **generate-then-verify fail-closed acceptance gating** (discrete oracle rejecting bad proposals, dual to `KG-337D` 0-mismatch token/tool-JSON gates, and relevant to verifying `CASS`/`kernels#40` cross-ISA outputs). |
| `CASS` | `Moissanite-Labs/kernels#40/#41/#46` / `holoemit` | **ADJACENT TOOLING SEAM** | SASS $\leftrightarrow$ RDNA3 pairing & `hipify-clang` dataset pipeline is adjacent to `kernels` cross-backend parity (CUDA `sm_86` $\to$ HIP/ROCm/CPU), NOT to `weft` $\mathbb{H}^3$ geometry or `math0` proofs. Fragile fence parsing in `README` confirms `KG-337D` fail-closed parser lesson. |
| `S2-JEPA` | `ML-4B` Parseval theorem (`#8398`), `ML-5` `KH+QC-5` spectral throttle, `weft#557/#560`, `SiliQuant`, `math0` | **STRONG EXACT-OPERATOR SEAM** | (1) **`m* = sqrt(f_ref / f_t)`** (`ar_jepa.py:224-228`) is the **exact inverse-sqrt active-subspace RMS compensator** for Parseval energy retention $f_t = r/d$ — exact dual to `ML-4B`'s `1 - r/d = 143/144 = 99.31%` perpendicular bulk-error theorem (`#8398`)! (2) **Curvature-gated $\mu$-pacing** (`|Δ log λ_max| > 2σ` hold, `ar_jepa.py:213`) tracks the Edge-of-Stability spectral throttle analogous to `ML-5`'s step-1 `||S||_F / (sqrt(d) ||S||_op)` barrier. (3) **`ReLUGeluGrad`** (`rectified_lpjepa.py:41-55`) is hard-threshold forward + smooth surrogate backward (compare `LoopedWSP` PR#1 `--no_st` in-loop rounding & `weft#557` quantized fixed-point forward). (4) **CSR exact-zero $L_0$ metric** (`metrics.py:106`) connects directly to `SiliQuant` sparse packing & `LoopedWSP` `chess_v16`. (5) **Pure-`Init` Lean 4 (`math0`)**: `SSMScanOp` associativity + `CrossScan_k` adjoint transpose theorem (`(W,H)` vs `(H,W)`) + `S2-JEPA` tail-cancellation-free upper incomplete gamma. |
| `VQS` (quarantined) | `Aletheia` / `CS-26..28` verification | **CONCEPT ONLY (Quarantined)** | Program-computed ground truth + blind-input gate + claim decomposition parallels `Aletheia` fail-closed verification conceptually; zero code reuse due to missing license. |

---

## 4. Verified Bugs, Edge-Case Guards & Ranked `SOP-23` Contribution Targets (STAGED, NOT SENT)

| # | Repo (License) | Severity | Verified Evidence (`K-11`, CPU-verified) | Exact Fix / Contribution |
|---|---|---|---|---|
| **C1** | `amshaker/GroupMamba` (`MIT`) | **HIGH (Silent wrong gradients!)** | `csms6s.py:108,185`: `CrossScan_2.backward` & `CrossScan_4.backward` reshape transposed flat buffer using `.view(B, -1, H, W)` instead of `.view(B, -1, W, H)`. Because total size `H*W` matches, **no crash occurs**! PyTorch CPU finite-diff check: `H=3,W=3 -> <=4.1e-10 OK`, **`H=3,W=5 -> max_grad_err=3.817 / 3.589`**, **`H=4,W=6 -> 2.897 / 3.532`** (`CrossScan_1/3/CrossScan` & all `CrossMerge*` OK `<=1.5e-9`). Fix verified `max_grad_err = 0.0`! Directly breaks non-square detection/segmentation (**Open Issues #1, #2, #4**)! | 2-line fix in `csms6s.py` + non-square `gradcheck` test + concise factual reply answering **Issue #5** (`* self.skip_scale * x` Hadamard residual) & **Issue #6** (4× Mamba-1 `SS2D`, not Mamba-2 SSD). |
| **C2** | `ahmedheakl/CASS` (`MIT`) | **MEDIUM** | `disassemble_cuda.py:13-31,63,83`: `shell=True` unquoted paths; `future.result(timeout=30)` shorter than 4×60s subprocess calls (and checked only after completion); hardcoded `HF_DATASETS_CACHE` arrow hash `94d47b438...`. Same `shell=True` + bare `except: pass` + hardcoded `/usr/lib/llvm-18/...` in `hip_from_repo_structure.py:24-26` & `hip_from_folder.py:13-17`. Fragile fence parsing in `README.md`. | Replace `shell=True` with argv lists, configurable arrow/clang/arch flags, real error logging, strict fence parser. |
| **C3** | `ahmedheakl/Guaranteed-Guess` (`MIT`) | **MEDIUM** | `eval/eval_huamaneval.py` (typo filename): line `34` `max_new_tokens - len(input_ids)` has no `>0` guard; lines `101-106` drop failed rows inconsistently vs `eval_bringupbench.py:51`; both scripts omit the claimed compile+unit-test oracle (Levenshtein only!) and use fragile `.split("```armasm\n")[-1].split("```")[0]`. `train/compile_{arm,x86}_clang.py:4,10-12`: dead `timeout` arg (hardcoded `20`), `input_file.replace(".c","")` corrupts paths containing `.c`, `shell=True`, Darwin-only flags. `inference.py:4` (`asm2asm_1.5B_armv8_O0`) disagrees with README (`gg-armv8-O0`). | Fix `max_new_tokens` floor, `os.path.splitext`, argv lists, pass `timeout`, align model ID, optionally add `qemu`/host unit-test runner harness. |
| **C4** | `mbzuai-oryx/S2-JEPA` (`Apache-2.0`) | **LOW–MEDIUM** | Cleanest codebase of the 4! Verified minor/latent edge cases: (a) `solo/methods/rectified_lpjepa.py:143` crashes with `RuntimeError: negative dimension` if `num_projections < min(B, D)` under SVD modes; (b) `ar_jepa.py:953-959` catching OOM per-rank in `_estimate_lambda_max` can deadlock DDP `gather(z1)` if only one rank OOMs; (c) `ar_jepa.py:553-559` scales `lr` in-place without `try/finally` (tiny drift `-4.6e-16` after 10k steps, but leaks permanently on exception); (d) `rectified_lpjepa.py:113-118` computes `(G1 - lower1)/G1` instead of direct `gammainc(s1, t, inf)/G1` (`rel_err=4.85e-3` at `mu=-25` vs `7.1e-16` at `mu=-2.5`); (e) `lars.py:154` divides by `group["lr"]` (crashes if `lr==0`). | Small hardening PR: guard `num_projections`, `try/finally` lr restore, direct upper incomplete gamma, `lr>0` guard in `lars.py`, rank-synchronized OOM skip. |
| **C5** | `GroupMamba` (`MIT`) hygiene | **LOW** | `groupmamba.py:126` promotes `fp16 -> fp32` without cast-back; `ss2d.py:17-19` mutates global `cudnn.benchmark/deterministic` on import; `ClassBlock` runs 4× `SS2D` on `(1,1)` (`max diff = 0.0`); `kernels/selective_scan/build/` commits compiled `.o`/`.so` artifacts. | Guard import flags, cast back dtype, fast-path `H=W=1`, `.gitignore` build outputs. |
| **C6** | `ahmedheakl/VQS` (no license) | **HYGIENE** | Missing `LICENSE` blocks all downstream code reuse/citation tooling (note: same hygiene gap flagged in Portal 810 alongside `EfficientStream` & `Grounded-Self-Evolving-Curriculum`). | Optional polite issue flagging missing LICENSE (only if PI approves). |

---

## 5. Artifacts Generated

- `gh_meta.txt` — live GitHub metadata, branches, commits, PRs, issues for all 5 repos.
- `trees/*.json` — complete git trees for the 4 licensed repos.
- `groupmamba_issues.txt` — full text/comments for `GroupMamba` open issues `#1, #2, #4, #5, #6`.
- `vqs_readme_quarantine.txt` — README concept snapshot ONLY (`VQS` quarantined; zero code fetched).
- `src/` — targeted core source snapshots for the 4 MIT/Apache-2.0 repos.
- `interpose_result.json` — `portal_ingest_interpose.py` bare-operator JSON output (`4/7` hits, `2` audited nulls).
- `FINDINGS.md` — compact `<= 30L` summary.
