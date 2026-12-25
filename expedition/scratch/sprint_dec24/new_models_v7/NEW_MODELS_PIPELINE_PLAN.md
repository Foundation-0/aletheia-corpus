# LPI-353 — Ground-Truth New-Models Availability, Architecture, License, VRAM & Executable Build Blueprint

- **Audit UTC:** `2026-12-25T23:05:00Z` · **Mode:** CPU-only, `$0` GPU, `$0` paid API, `0` HF uploads, `0` git push, `H4` zero Claude.
- **Evidence:** read-only HF Hub API (`api/models`, `config.json`, `README.md`, `LICENSE.md`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`; local `$HOME/.cache/huggingface/hub`, `$HOME/hf-releases`, `scratch/sprint_dec24/DORY2_PORTAL_EXCAVATION.md`, `DORY_STAGE1B_HF_PUBLISH_RECEIPT.md`, `cartography/COMPUTE_CREDITS.md`, `cartography/PI_IDEAS_LEDGER.md`. Raw API dump: scratchpad `hf_audit_raw.json`; machine-readable inventory: [`models_inventory.json`](models_inventory.json).
- **Preregistration SHA-256 (`AUDIT-DEC25-LPI350-353`):** `953333e2f0c32abdf971a6c05e55643aa9525eb41ea65a07e080bd665502a6ba`.

## 0. Headline corrections to the brief (ground truth beats memory)

1. **Glimmer 1.5 IS open-weight Apache-2.0** — `meta-models/Muse-Glimmer-1.5-30B` (Meta Superintelligence Labs, Dec 2026, `~29.6B` dense multimodal). **NO `HOLD_PRIVATE_TOS` flag on the weights.** The existing `HOLD_PRIVATE_TOS 0600` policy applies strictly to legacy Meta API §10.1 theorem outputs, which remain excluded from all public releases.
2. **Inkling-2-Mini is NOT API-only** — `thinkingmachines/Inkling-2-Mini`, Apache-2.0, official mixed NVFP4/MXFP8 checkpoint `18.805 GiB`, `5.4B` effective active params; Tinker is an optional hosted API, not the only route.
3. **Mistral-5-Nano maps to `mistralai/NemoChonk-Nano-95B-A7B-Preview`** — `95.2B` total / `6.7B` active MXFP4 MoE, `58.980 GiB`, **requires 1× H100/H200**, license `mistral-5-ecosystem-open-weight-license` (modified MIT with separate-commercial-license trigger for MaaS or >$1B 12-month revenue). Not RTX 3080-runnable natively.
4. **Qwen4 has only 2 official open-weight repos** — `Qwen/Qwen4-35B-A3B` (`105.869 GiB`) and `Qwen/Qwen4-35B-A3B-FP8` (`56.067 GiB`). No official dense/sub-10B Qwen4.
5. **Dory 2.0 is the only native RTX 3080 8 GiB fit among the five named targets**, via its `3.278 GiB` official NVFP4 checkpoint (or our already-shipped `2.874 GiB` W4A16 prototype).

## 1. Ground-Truth Availability Table (exact HF Hub bytes, `GiB = bytes / 1024^3`)

| Target | Exact Official HF Repo ID | Params / Exact Architecture | License / Gate | Exact Download | Local Cache | 8 GiB Fit |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: |
| **NVIDIA Nemotron Dory 2.0** | `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` | `4,116,202,816`; `Dory2ForCausalLM` (`dory2`), `52` layers `14/24/14`: `23` GDP (`H_k=8,d_k=64,H_v=96,d_v=32`, `3` Householder steps, `beta=sigmoid(b)`, `alpha=exp(-exp(A_log)*softplus(a+dt_bias))`, `conv1d(4)`), `6` NoPE full GQA (`24/8`, `d_h=128`), `23` `relu2` 2-matrix MLP, `165,073,920` loop params (`4.01%`), `256K` ctx, `per_loop`/`last_loop` KV, `loop_draft` self-spec | `OpenMDW-1.1` (`license:other`, `openmdw.ai/license/1-1/`), ungated | **`7.685 GiB`** | `7.685 GiB` full | **NO** (BF16+KV > 8) |
| ↳ official quant | `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-NVFP4` | `searched-3p5gb` mixed NVFP4/MXFP8/BF16, `mean_kl=0.02051` | `OpenMDW-1.1`, ungated | **`3.278 GiB`** | metadata only | **YES (#1)** |
| ↳ official GGUF | `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-GGUF` | BF16 GGUF (needs unmerged `llama.cpp#32766`) | `OpenMDW-1.1`, ungated | `7.680 GiB` | metadata only | NO |
| ↳ our shipped | `ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype` | `Dory2ForCausalLM` W4A16 prototype | `OpenMDW-1.1`, ungated | **`2.874 GiB`** | `2.9 GiB` in `hf-releases/dory2-4b-crystalspec-stage1b` | **YES** |
| **Glimmer 1.5** | `meta-models/Muse-Glimmer-1.5-30B` | `~29.6B` dense multimodal `MuseGlimmerForConditionalGeneration` (`muse_glimmer`), `52` layers, `hidden=6656`, `FFN=19968` SwiGLU, GQA `32/2`, `[Local,Local,Local,Global]` SWA `2048`, `1M` ctx | **`apache-2.0`**, ungated; **NO `HOLD_PRIVATE_TOS` on weights** | `55.490 GiB` | `0.026 GiB` metadata | NO |
| ↳ official NVFP4 / INT4 | `meta-models/Muse-Glimmer-1.5-30B-NVFP4` / `-INT4` | modelopt `MIXED_PRECISION` / `fractional_q4` packed `gs=256` | `apache-2.0`, ungated | `16.233 / 14.947 GiB` | metadata only | NO |
| ↳ our shipped | `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` | Dyadic `G64` `4.49 bpw` | `apache-2.0` | `15.604 GiB` | metadata only | NO |
| **Qwen4** | `Qwen/Qwen4-35B-A3B` / `Qwen/Qwen4-35B-A3B-FP8` | `35B` total / `3B` active MoE `Qwen4MoeForConditionalGeneration` (`qwen4_moe`), `40` layers, `hidden=2048`, `256` experts / `8` active, `moe_intermediate_size=512`, `3:1` linear:full attention (`full_attention_interval=4`), `hc_count=4` hyper-connections, n-gram embeddings, `1M` ctx | `apache-2.0`, ungated | `105.869 / 56.067 GiB` | metadata only | NO |
| ↳ our shipped | `ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs` | `SLQW4PLE` 8GB-target build | `apache-2.0` | `14.692 GiB` | metadata only | NO (full weights > 7.5) |
| **Inkling-2-Mini** | `thinkingmachines/Inkling-2-Mini` / `-Base` | `Inkling2LoopForConditionalGeneration` (`inkling2_loop`), `24` layers with middle `12` looped `3×` = `48` applications, MoE `8` active experts, **`5.4B` effective active params**, `log_scaling_n_floor=8192`, `log_scaling_alpha=0.1`, `qk_l2_clip_threshold=22.6274`, `sconv_kernel_size=4`, `1M` ctx, mixed NVFP4/MXFP8 | **`apache-2.0`** + TML Model Acceptable Use Policy, ungated; **OPEN WEIGHTS, NOT API-only** | `18.805 / 18.213 GiB` | **`18.805 / 27.755 GiB` full** | NO native; **S-01 slice (#3)** |
| **Mistral-5-Nano** | `mistralai/NemoChonk-Nano-95B-A7B-Preview` | `95.2B` total / `6.7B` active MoE, MXFP4, `1M` ctx, multimodal, `n4-v6` ~262k vocab; **1× H100 or H200 required** | `mistral-5-ecosystem-open-weight-license` (`license:other`; modified MIT + commercial trigger on MaaS / >$1B revenue) | `58.980 GiB` | metadata only | **NO** |
| **Bonus Gemma-4** | `google/gemma-4-12B-it-qat-q4_0-gguf` | `11.95B`, QAT `Q4_0` GGUF (`Gemma4UnifiedForConditionalGeneration`, `48` layers, `256K` ctx) | `apache-2.0` (Gemma 4 license link), ungated | **`6.660 GiB`** | metadata only | **YES (#2)** |
| ↳ bonus E4B | `google/gemma-4-E4B-it-qat-q4_0-gguf` | `8B` total / `4.5B` effective, PLE, `42` layers, `128K` ctx | `apache-2.0`, ungated | **`5.724 GiB`** | metadata only | **YES** |
| ↳ bonus decision | `nvidia/NVIDIA-Nemotron-3.5-Decision-8B-NVFP4` | `NemotronForDecision` (`ministral3`) | `openmdw-1.1`, ungated | **`6.619 GiB`** | metadata only | **YES** (specialized, not LM) |

## 2. Architecture / VRAM Matrix (RTX 3080 Laptop `8 GiB`; `<= 7.5 GiB` budget)

| Base | FP16/BF16 | Official Quant | W8A8 | W4 / SQ4-E8Y | Local VRAM after our stack | Native 8 GiB? |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Dory-2.0 4B | `7.685 GiB` | NVFP4 `3.278 GiB` | `~4.2 GiB` | our W4A16 **`2.874 GiB`**, `G1` loop-aware W4A16_g128 `~2.55 GiB` | `~3.2–4.4 GiB` peak (prior measured `4.321 GiB` at `k=4`) + `24 KiB/tok` `last_loop` / `60 KiB/tok` `per_loop` KV + `18.7–43.2 MiB` FP32 GDP state | **YES** |
| Gemma-4-12B | `22.307 GiB` | QAT Q4_0 GGUF `6.660 GiB` | `~11.6 GiB` | `SQ4-E8Y` `~6.0–6.4 GiB` | `~6.8–7.3 GiB` (tight; `A3` + KV compression required) | **YES (tight)** |
| Gemma-4-E4B | `14.924 GiB` | QAT Q4_0 GGUF `5.724 GiB` | `~7.8 GiB` | `SQ4-E8Y` `~5.0 GiB` | `~5.7–6.4 GiB` | **YES** |
| Inkling-2-Mini | `~37–42 GiB` eq. | NVFP4/MXFP8 `18.805 GiB` | `~20 GiB` | `~9.5 GiB` at `4.5 bpw` | `S-01` `5.4B` active loop slice at `4.5 bpw` = `~6.1 GiB` | **NO native / YES sliced** |
| Qwen4-35B-A3B | `105.869 GiB` | FP8 `56.067 GiB` | `~56 GiB` | `~19–20 GiB` at `4.5 bpw` | `S-01` `3B` active-expert slice at `4.5 bpw` = `~3.4 GiB` + router/slice overhead | **NO native / YES sliced** |
| Glimmer 1.5 30B | `55.490 GiB` | INT4 `14.947 GiB`, NVFP4 `16.233 GiB` | `~29 GiB` | our `4.49 bpw` `15.604 GiB` | needs `<=2.1 bpw` (`~7.2 GiB`) or `S-01` active slice | **NO** |
| Mistral-5-Nano 95B-A7B | `~118 GiB` eq. | MXFP4 `58.980 GiB` | `~60 GiB` | `~35 GiB` at `3 bpw` | `S-01` `6.7B` active slice at `4.5 bpw` = `~7.6 GiB` (license trigger applies) | **NO native** |

## 3. Verified-Tech Integration Blueprint (`ZERO` unproven hype)

### 3.1 `SiliQuant SQ4-E8Y` + `FWHT` + `A3` per-row causal activation quant
- **Verified evidence:** `A3` row reduction to current token gives **`0` prefix leakage vs `1,536` (W8A8) / `892` (Q1.15)** faults (`AUDIT-DEC25-CRYSTALSPINOR-V2`); `E8Y`/`PCWSC`/`DRQ`/`FWHT` shipped in `ahrazzle/Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs`, `ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs`, `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs`.
- **Drop-in targets:** Dory-2.0 (`relu2` exact-zero sparse MLP → `A3` row scales on `W_up` output align with `90%+` sparsity), Gemma-4-12B Q4_0 GGUF (upgrade Q4_0 to `SQ4-E8Y` + `FWHT` on attention `q/k/v/o` and MLP `gate/up`), Inkling/Qwen4 sliced builds.
- **Kill gate:** any changed prefix bit at `T=16/256/1024`, nonfinite scale, inactive planted fault, or WT2/C4 PPL ratio `> 1.10x` vs matched FP16/official-quant control.

### 3.2 `CrystalSpec v7` (`C1/C2` Fisher-tension gated self-speculation + Daughter `HalfShift-Pointer` + `LogPower-Pos` 0-param drafter + `GDP` Householder-WY lowering)
- **Verified evidence:** `C1/C2` tension-gated speculation preregistered in `Moissanite-Labs/quant`; `HalfShift-Pointer-KV` **PROMOTED** (`100%` 2-hop induction, repetitive-code draft acceptance `τ 2.606 -> 3.042 = +0.436 tok/cycle`, `0` extra KV bytes/layers); `LogPower-Pos` `0`-param log-scaling family (Inkling's own `log_scaling_n_floor=8192`, `alpha=0.1` confirms architectural fit); `GDP` Householder-WY lowering kill gate `<= 1e-11` FP64 / `<= 1e-5` FP32 prefix error and `>= 10%` lower latency/peak memory.
- **Exact Dory-2.0 fit (highest leverage):** Dory's native `loop_draft` self-speculation (`1.73x–1.78x` at `B=1`, Dory 2.0 `k=4` wall-time per rollout `0.72x` vs `k=1`) plus **`last_loop` KV shift** (`24 KiB/tok` constant vs `per_loop` `60 KiB/tok`; App. C.2 caveat: `52/220` GDPval timeouts at `k=4` vs `12/220` for `per_loop`) and **`90%+ relu2` sparsity** → `C1/C2` Fisher-tension gating decides `k=2` early exit vs `k=4` rollout conditioned on `(T_k, l_(1)-l_(2))` and `(i,k)` loop index; `HalfShift-Pointer` drafter exploits Dory's `conv1d(4)` causal recurrence; Householder-WY lowering targets the `23` GDP layers' `3` rank-1 Kaczmarz sub-steps per token (`S_t^{(j)} = S_t^{(j-1)}(I - beta k_hat k_hat^T) + beta k_hat v^T`, `beta=sigmoid(b) in (0,1)` strictly contractive).
- **Kill gates:** exact greedy parity vs deterministic `k=4,M=1`; `0` unexplained committed-state divergence (GDP state, conv state, valid KV slots, positions, budget, scales); `<= 1.60 ms/proposal`, `>= 3.3 emitted tok/cycle`; no `last_loop` cache seam in an 8K-prefix replay (`67/1,024` top-prediction changes already measured on our W4A16 prototype).

### 3.3 `S-01` Quantized-Proxy Functional-Slice Weight Distillation (`LPI-333b`)
- **Verified evidence:** `W4` preserves exact `(l,h,j)` functional support: `S(Code)` Jaccard `0.798` / Recall `88.7%` / cos `+0.995`; modular diff `S(Code \ Prose)` Jaccard `0.689` / Recall `81.6%` / cos `+0.975` (`10.3x` > `S_mag`); ablating `S_W4(Code \ Prose)` in FP16 hits `96.2%` of Oracle `dNLL (+4.496)` at `43.19x` specificity; harvesting `10%` FP16 `W[S_W4]` into Q2 cuts Code PPL `5.95x` (`213.07 -> 35.83`).
- **Where it unlocks the impossible fits:** run a `W4` local quantized proxy on RTX 3080 to isolate functional weight slices of the larger teacher, then harvest exact-index FP16 slices for the `5.4B` active Inkling-2-Mini loop weights, `3B` active Qwen4 experts, `6.7B` active Mistral-5-Nano experts, or `29.6B` Glimmer dense task slices. Teacher activations on Modal H200 (`$0.00158048/s`, `$5.689728/hr`) / Nebius (`$87`) are **strictly gated on explicit PI spend approval** before any paid job.

## 4. Ranked Build Order (exact download, disk, Stage-1 smoke, metrics)

**Disk check:** `/home` = `952G` size, `734G` used, **`211G` free** (78%). Total new downloads for ranks #1+#2+#4+#5 = `3.278 + 6.660 + 56.067 + 14.947 = 80.952 GiB` — comfortably inside `211 GiB`; rank #3 is already fully cached (`18.805 GiB`).

| Rank | Target / Base | Download | Fit Strategy | Stage-1 Deliverable |
| :---: | :--- | :---: | :--- | :--- |
| **#1** | **`Dory-2.0-4B`** — `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-NVFP4` (`3.278 GiB`) + cached BF16 (`7.685 GiB`) + local W4A16 prototype (`2.874 GiB`) | `3.278 GiB` new | `SQ4-E8Y+FWHT+A3` loop-aware `G1` `W4A16_g128` (`~2.55 GiB`) + `CrystalSpec v7` `C1/C2` + `HalfShift-Pointer` + Householder-WY GDP lowering; pin `FLA_TILELANG=0`, `Triton>=3.7.1`, FP32 `A_log`/`dt_bias`, fixed `chat_template.jinja`, standalone `auto_map` | `ahrazzle/Dory-2.0-4B-CrystalSpec-v7-SQ4E8Y-A3-8GB-mlabs` (pending PI approval) |
| **#2** | **`Gemma-4-12B-it-qat-q4_0-gguf`** (`6.660 GiB`) | `6.660 GiB` | `SQ4-E8Y+FWHT+A3` replacing Q4_0, `LogPower-Pos` drafter + `C1/C2` speculation; fallback `Gemma-4-E4B-it-qat-q4_0-gguf` (`5.724 GiB`) if 12B KV headroom fails | `ahrazzle/Gemma-4-12B-it-SQ4-E8Y-FWHT-A3-8GB-mlabs` |
| **#3** | **`Inkling-2-Mini`** (`18.805 GiB`, fully cached) | `0 GiB` | `S-01` local `W4` proxy isolates `5.4B` effective-active loop slice; `LogPower-Pos` `0`-param drafter matches native `log_scaling_n_floor=8192`, `alpha=0.1`; `A3` on `sconv_kernel_size=4` causal conv | `ahrazzle/Inkling-2-Mini-S01-ActiveSlice-SQ4-E8Y-8GB-mlabs` |
| **#4** | **`Qwen4-35B-A3B-FP8`** (`56.067 GiB`) | `56.067 GiB` | `S-01` `W4` proxy slices `3B` active of `256` experts (`8` active); `FWHT` on hyper-connections (`hc_count=4`); `C1/C2` gating across `3:1` linear/full attention | `ahrazzle/Qwen4-35B-A3B-S01-ActiveSlice-8GB-mlabs` |
| **#5** | **`Glimmer 1.5 30B`** — `meta-models/Muse-Glimmer-1.5-30B-INT4` (`14.947 GiB`) | `14.947 GiB` | Research target: `<=2.1 bpw` `SQ4-E8Y+FWHT+A3` or `S-01` task slice; do not ship a quality-cliff 2-bpw quant; `apache-2.0` clean (keep `HOLD_PRIVATE_TOS` theorem corpus out) | Stage-1 kill gate only |
| **Excluded** | `mistralai/NemoChonk-Nano-95B-A7B-Preview` (`58.980 GiB`) | `0 GiB` (no download) | H100/H200 required + `mistral-5-ecosystem-open-weight-license` commercial trigger; revisit only with PI hardware/license sign-off | none |

### Stage-1 local RTX 3080 smoke-test protocol (`$0` cloud, `K-06`/`SOP-20`)
1. Preflight: `python3 -I -B scripts/host_resource_guard.py --min-mem-gib 12 --require-gpu-idle --exec -- <ranked runner>` (verify exact CLI flags with `--help` before launch; no concurrent heavy loader, `nvidia-smi memory.used < 300 MiB`, `0` competing compute apps).
2. Run 3-mode `R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout SHA-256; `0` bare asserts; `0` `0xc8`/Xid faults; capture `nvidia-smi` VRAM peak `<= 7.5 GiB`.
3. `A3` zero-prefix-leakage check on `T=16/256/1024` with suffix/companion-row swaps and planted inactive controls (`0` changed prefix bit, `0` nonfinite).

### Benchmark metrics per rank
- **Quality:** WikiText-2 PPL (`<= 1.10x` matched control), C4 PPL, 256/1024 real-task prompts (GSM8K / ARC / passkey 8K), KL vs control; for Dory `k=2` vs `k=4` GDPval timeout check (`per_loop` vs `last_loop`).
- **Speed/energy:** decode tok/s, prefill+decode tok/s, `10 Hz` NVML power → `J/tok` (`1.632 J/tok` / `80.02 W` / `57.58 tok/s` W4A16 baseline), peak GPU VRAM, `tok/J`.
- **Speculation:** proposal latency `<= 1.60 ms`, emitted `>= 3.3 tok/cycle`, `0` greedy mismatches vs deterministic `k=4,M=1`, `0` committed-state divergence.

### HF release checklist (`ahrazzle/...`, `SOP-13`)
- **PI approval mandatory before any public upload or paid Modal/Nebius/HF Job.** Credits on ledger: Modal `~$32.6443`, Nebius `$87.00`, HF `~$7.19` (`cartography/COMPUTE_CREDITS.md` §58–59). `0` API keys in artifacts.
- License compatibility & attribution: `OpenMDW-1.1` for Dory (match upstream revision `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`), Apache-2.0 for Glimmer/Qwen4/Inkling/Gemma-4; Mistral 5 Ecosystem trigger noted; no `HOLD_PRIVATE_TOS` material in any staging dir.
- `SHA256SUMS` + anonymous 18/18 file parity check, `apros --dupes --check-code` `0` errors/warnings, model-card gate, fixed `chat_template.jinja`, `auto_map` where needed, `WEIGHTS=0` in git, `0` push.
