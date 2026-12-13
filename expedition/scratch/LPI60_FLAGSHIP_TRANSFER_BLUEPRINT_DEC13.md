# LPI-60 Flagship Transfer Blueprint & Locked Preregistration (`2026-12-13`)

> **Scope & Compliance:** `SOP-12` (Zero-Drop PI Registration) · `Law 4` (Verified live HF Hub / GitHub metadata, honest `N0`/`N1` scope, zero invented metrics) · `Law 5` (`Stage A -> B` bare-operator transfer, zero vocabulary smuggling) · `H4` (strictly `0` Claude on RL/inference/WSP/quant/model-arch) · `WEIGHTS=0` locally (`CUDA_VISIBLE_DEVICES=""`).

---

## 1. Executive Summary & Verified Operator Transfer Matrix

Following `Foundation-0/bi0#4` (`106 []` Lean `4.36.0`), `Foundation-0/bi0#5` (`140 []` Lean `4.36.0`, `246 []` combined), and `Moissanite-Labs/siliquant#164/#165/#168` (live L4 `Nanbeige4.3-3B` sleep-operator proofs and falsifications), **PI Directive `LPI-60`** transfers the verified sleep and comparative-biology operators across our **five flagship targets**:

1. **`Qwen/Qwen4-35B-A3B`** (`Strike E` active on `1× h200` $\to$ **`HF-PUBLISH-2`**)
2. **`thinkingmachines/Inkling-2-Mini`** (verified **open-weight** 24-layer 3-pass looped 128-expert MoE + `commandcode` API $\to$ `EXP-LPI60B`, optional **`HF-PUBLISH-5`**)
3. **`google/gemma-4-26B-A4B-it`** (verified **ungated** 128-expert MoE `7/2032` + optional `google/gemma-4-E4B-it` L4 control $\to$ **`HF-PUBLISH-3`**)
4. **`Goedel-LM/Goedel-Prover-V2-8B`** (`1× l4x1`/`l40sx1`, plus `PrincetonPLI/Goedel-Prover-V3` 27B stretch, graded by **zero-heuristic Lean `4.36.0` `leanchecker --fresh`** $\to$ **`HF-PUBLISH-4`**)
5. **`Caelis / HoloSphere`** (`Foundation-0/continuum` + `Moissanite-Labs/holosphere` + `Moissanite-Labs/silikernels`, `$0.00` GPU formal Lean `4.36.0` + C11/Triton $\to$ `EXP-LPI60E`)

### Core Empirical Law Carried Forward from `siliquant#168` (`P1c` Unification)

- **DO NOT stack pre-quantization `WT-NREM` ahead of `PC-WSC+DRQ`:** `siliquant#168` proved empirically (4-bit `0.2011 vs 0.1945` KLD; 3-bit `1.6641 vs 1.1570`) that both operators minimize under the **same** ridge-Hessian resolvent $(H + a I)^{-1}$. Pre-applying `WT-NREM` double-counts $(H+aI)$ and injects irreversible BF16 drift that `PC-WSC+DRQ` faithfully tracks.
- **DO promote `WT-NREM` in its two exact winning regimes:** (i) **zero-overhead non-compensated RTN** (especially 3-bit RTN: `-34.9%` to `-53.2%` KLD), and (ii) **exact polynomial resolvent computation inside `Caelis` / `HoloSphere`** via the algebraic identity $(H + a I)^{-1} \equiv \frac{1}{a}(I + \frac{1}{a} H)^{-1} = \lambda (I + \lambda S)^{-1}$ (`CaelisContinuumInversion.lean:2843`).
- **DO promote standalone $H$-orthogonal `REM(ε ∈ {0.15, 0.30}, k=64)` + `FWHT × PC-WSC+DRQ`:** `siliquant#168` confirmed standalone `REM(0.30)` lowered BF16 PPL (`31.7334 -> 31.2269`, `KLD=0.02225`) and composed cleanly with 4-bit `PC-WSC+DRQ` (`+0.00281` KLD overhead while cutting `DreamAmp -10.0%` and `AdvAmp -3.6%`), with the `bi0#4` Thm 2 stability boundary confirmed live (`11.01×` KLD cliff from `ε=1.0 -> 2.5`).

### `SOP-19` Turn-0 Domain-Stripped Interposition (`INTERPOSE_LPI60_FLAGSHIP_DEC13.json`, `sha256:cf5b26100ab9`)

- **Auto-Hit Pillars (`3/7`):** `architecture_silicon` (`HoloSphere`, `SiliKernels`, `Hone`), `pure_math_formal` (`continuum`, `bi0`, `math0`, `ground0`), `optimization_quantization` (`siliquant`, `weft`, `pc-wsc`).
- **Explicit `LAW5_NO_FORCED_BRIDGE` (`4/7`):** `bio_connectome` (static `S102` MaleCNS connectome), `historical_heritage` (`Bayt al-Ḥikma` — `SOP-16` checked, no forced link), `physical_engineering` (`OptiFab`), and `verification_swarm` (except exact Lean `4.36.0` `leanchecker` proof grading in `EXP-LPI60D`).

---

## 2. Live-Verified Model & Hardware Feasibility Matrix (`2026-12-13`)

All model IDs, SHAs, parameter counts, shard sizes, dtypes, licenses, and gating flags were queried live via `hf` CLI / Hugging Face Hub API (`user=ahrazzle`, `orgs=M-Labs`) with zero weight downloads.

| Flagship Target | Verified HF Repo ID (`main` SHA) | License & Gating | Exact Params & Disk Size | Verified Architecture (`config.json`) | Verified HF Jobs Flavor & Rate |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **(a) Qwen4-35B-A3B** | `Qwen/Qwen4-35B-A3B` (`c93e56b88723`) | `apache-2.0` · **Ungated** (`gated=false`) | `56.82B` total (`35B` GPU + CPU PLE; `33` BF16 shards) | `Qwen4MoeForConditionalGeneration`: `40L` (`30` GDN + `10` QSA), `d=2048`, `256` exp, `top-8` (`7/8160`) | `h200` (`141 GB`, **`$5.00/hr`**) |
| **(b) Inkling 2 Mini** | `thinkingmachines/Inkling-2-Mini` (`5703cc202c34`) + `Inkling-2-Mini-Base` (`b733a3f3232b`) | `apache-2.0` · **Ungated** (`gated=false`) | `26.39B` stored (`3.4B` active + `~1B`/loop; `18.78 GiB`, `2` shards: `NVFP4+MXFP8` + `1.93B` BF16) | `Inkling2LoopForConditionalGeneration`: `24L` (`L6..18` **3-pass loop**, `gate_rank=64`), `d=2304`, **`128` exp, `top-8` (`7/2032`)** | `a100-large` (`80 GB`, **`$2.50/hr`**) or `l40sx1` (`48 GB`, **`$1.80/hr`**) + **`$0` `commandcode`** (`v1.96.1`) |
| **(c1) Gemma 4 26B MoE** | `google/gemma-4-26B-A4B-it` (`4d7ae4984b7d`) | `apache-2.0` · **Ungated** (`gated=false`) | `25.81B` BF16 (`48.07 GiB`, `2` shards; Strike D peak `57.28 GiB`) | `Gemma4ForConditionalGeneration`: `30L` (`sliding`+`full`), `d=2816`, `enable_moe_block=true`, **`128` exp, `top-8` (`7/2032`)** | `a100-large` (`80 GB`, **`$2.50/hr`**) or `h200` (`141 GB`, **`$5.00/hr`** for PGD) |
| **(c2) Gemma 4 E4B (Opt)** | `google/gemma-4-E4B-it` (`4ecc2ba63bca`) | `apache-2.0` · **Ungated** (`gated=false`) | `8.00B` BF16 (`14.89 GiB`, `1` shard) | `Gemma4ForConditionalGeneration`: `42L`, `d=2560`, **Dense+PLE** (`ple=256`, `18` KV-shared, `enable_moe_block=false`) | `l4x1` (`24 GB`, **`$0.80/hr`**) |
| **(d1) Goedel-Prover V2-8B** | `Goedel-LM/Goedel-Prover-V2-8B` (`dfd02e6271a5`) | `apache-2.0` · **Ungated** (`gated=false`) | `8.19B` BF16 (`15.26 GiB`, `4` shards) | `Qwen3ForCausalLM` (`Qwen3-8B` base): `36L`, `d=4096`, `ffn=12288`, `32Q/8KV`, `max_pos=40960` | `l4x1` (`24 GB`, **`$0.80/hr`**) or `l40sx1` (`48 GB`, **`$1.80/hr`**) |
| **(d2) Goedel-Prover V3 (Stretch)** | `PrincetonPLI/Goedel-Prover-V3` (`a3c768ef80fa`) | `apache-2.0` · **Ungated** (`gated=false`) | `27.36B` BF16 (`50.96 GiB`, `2` shards) | `Qwen3_5ForConditionalGeneration` (`Qwen3.8-27B`): `64L` (`full`+`linear` GDN), `d=5120`, agentic Lean 4 | `a100-large` (`80 GB`, **`$2.50/hr`**) |
| **(d3) Goedel-Prover V2-32B (Alt)** | `Goedel-LM/Goedel-Prover-V2-32B` (`851bf85d329b`) | `apache-2.0` · **Ungated** (`gated=false`) | `32.76B` BF16 (`61.02 GiB`, `14` shards) | `Qwen3ForCausalLM` (`Qwen3-32B` base): `64L`, `d=5120`, `ffn=25600` | `a100-large` (`80 GB`, **`$2.50/hr`**) |
| **(e) Caelis / HoloSphere** | `Foundation-0/continuum` (`#43` merged) · `Moissanite-Labs/holosphere` (`#27` open) · `silikernels` | `Apache-2.0` (public org repos) | `0 B` weights (`Lean 4.36.0` + ISO C11 + Triton) | `continuum_operators.py` (`thomson_dtn`, `B_m(S)`) + `CaelisContinuumInversion.lean:2843` + `HoloSphere` `SU(2)≅S³` (`d=4`) | **Local CPU (`$0.00`)** |

**Verified HF Jobs Hardware Note (`hf jobs hardware`):** There is **no `h100` flavor** on HF Jobs. Verified GPU tiers are `l4x1` (`24 GB`, `$0.80/hr`), `l40sx1` (`48 GB`, `$1.80/hr`), `a100-large` (`80 GB`, `$2.50/hr`), `rtx-pro-6000` (`96 GB`, `$2.75/hr`, Blackwell `sm_120` — requires CUDA `>=12.8` verification), and `h200` (`141 GB`, `$5.00/hr`). Using `a100-large` (`$2.50/hr`) instead of `h200` (`$5.00/hr`) for `25–28B` checkpoints cuts GPU spend by **50%** whenever peak VRAM stays `<= 75 GiB`.

---

## 3. Per-Flagship Actionable Preregistrations & Falsifiable Kill Gates

### 3(a). `EXP-LPI60A` — `Qwen/Qwen4-35B-A3B` (`Strike E` Active $\to$ `HF-PUBLISH-2`)

- **Current Status:** Already locked and dispatched in **`Strike E`** (`scratch/strike_e_qwen4_35b_receipts/PREREG_STRIKE_E_QWEN4_35B_DEC13.json`, `1× h200`, `$5.00/hr`, target `22–30m` = `$1.83–$2.50`, per-run cap `$3.75`).
- **Operators Under Live Verification:**
  1. **`E1` Comparative `USWS` MoE Coupling:** Exact `7/8160` pairwise co-activation identity (`<1e-10`) across all `40` layers (`10,240` experts) + out-of-sample Fiedler block-Schur $\rho_{\mathrm{USWS}} = \|A^{-1/2} B C^{-1/2}\|_2^2$ strictly beating random split on `>= 30/40` layers vs matched uniform `k=8, E=256` null.
  2. **`E2b` 4-Bit Floor Cracking (`FWHT × PC-WSC+DRQ`):** Crack the `0.075` `C1e` KLD wall (`< 0.065`, `>= 13%` reduction at identical `19.857 GiB` GPU footprint, `OCR >= 11/12`) and `3-bit < 0.200` KLD (`18.282 GiB`), validated against dense Haar orthogonal control within `15%`.
  3. **`E2c` Standalone `REM` (`ε ∈ {0.15, 0.30}`, `k=64`) + `PC-WSC+DRQ`:** No pre-quant `WT-NREM` (`P1c` lesson). Overhead `<= +0.010` WT2 KLD, `>= 3.0%` `mean(DreamAmp, AdvAmp)` reduction strictly beating rank-64 `null_rand_rem_orth` & `null_rand_raw`, plus `ε=2.0` overdose cliff (`>= 3×` KLD).
  4. **`E2d` 3-Bit RTN `WT-NREM`:** Strictly beats plain 3-bit RTN and Frobenius-matched `torpor_freeze` by `>= 5%` WT2 KLD.
  5. **`E3` *Drosophila* Hysteretic Schmitt-Trigger + Multi-Band `D9e × C3b`:** Eliminates clean clash (`OCR >= 11/12`, `WT2_KLD = 0.0`), cuts boundary chattering flips `>= 50%`, and cuts live 20-step adaptive STE+EoT PGD `mean_KL` by `>= 30%` (`nonzero_grad_frac >= 0.90`).
- **Downstream `HF-PUBLISH-2` Target:**
  - If `E2b`+`E2c` pass: publish **`ahrazzle/Qwen4-35B-A3B-FWHT-PCWSC-REM-4bit`** (otherwise fallback to verified **`ahrazzle/Qwen4-35B-A3B-PCWSC-C1e`**, `19.857 GiB`).
  - Full `SOP-13` + `apros` (`SOP-24`) card, `10 Hz` board-only NVML telemetry, `100%` Hub SHA-256 parity, zero internal IDs.

---

### 3(b). `EXP-LPI60B-INKLING2-MINI` — `thinkingmachines/Inkling-2-Mini` (Dual-Track: Weight-Space Looped MoE + `$0` `commandcode` Schmitt/PAC)

- **Key Live Discovery (`Law 4`):** `thinkingmachines/Inkling-2-Mini` is **NOT API-only** — full Apache-2.0 open weights (`18.78 GiB`, `2` shards) are live and ungated on Hugging Face, alongside `commandcode` (`v1.96.1`, `thinkingmachines/inkling-2-mini`, `P1_high_pareto_workhorse`, `H4` clean). Even more striking:
  1. It is a **24-layer 3-pass Looped Sparse MoE** (`core_start=6..18`, `num_passes=3`, `gate_rank=64`, **`128` routed experts, `top-8`** $\implies$ exact `bi0#5` `USWS` `P(8,128) = 7/2032`), unifying `Nanbeige4.3`'s cross-loop Hessian shift with `Gemma-4`'s `128`-expert MoE routing!
  2. Its own official model card explicitly documents: *"Repetitive reasoning. In internal testing the model sometimes became stuck in long reasoning loops, or repeatedly re-checked its..."* — an exact real-world testbed for both **$H$-orthogonal `REM`** and ***Drosophila* Hysteretic Schmitt-Trigger + `1:r:r^2` PAC**!
  3. **Honest `Law 4` Precision Constraint:** Upstream weights (`Inkling-2-Mini` and `Inkling-2-Mini-Base`) are released natively in **ModelOpt mixed NVFP4 + MXFP8** (`U8: 20.38B`, `F8_E4M3: 4.08B`) with **`1.93B` BF16** attention, router, embedding, and loop-controller tensors (`controllers.attn.*`). Therefore, weight-space `REM` MUST operate cleanly on the **`1.93B` BF16 control plane & loop controllers** (keeping upstream NVFP4 experts bit-exact untouched, `0` re-quant loss!), while any `FWHT × PC-WSC+DRQ` check is framed honestly as a dequantized-expert repacking comparison against upstream NVFP4 (never mislabeled as "BF16 $\to$ 4-bit").
- **Track B1 — Weight-Space Looped-MoE `USWS` + BF16-Controller `REM` (`1× a100-large` `$2.50/hr`, `~45–60m` = `$2.50` est / `$3.75` cap):**
  - **B1.1 (3-Pass Looped `USWS`):** Compute exact `7/2032` pairwise co-activation and Fiedler block-Schur $\rho_{\mathrm{USWS}}^{(p)}$ per pass $p \in \{1, 2, 3\}$ across layers `6..18` (`36` looped MoE steps + `12` non-looped = `48` routing events), plus cross-pass Hessian shift (`||H^{(p+1)} - H^{(p)}||_F / ||H^{(p)}||_F`) vs split-half null.
  - **B1.2 (Anti-Loop `REM` on BF16 Attention + `controllers.attn.*`):** Calibrate $H_{\mathrm{concise}}$ on disjoint concise valid reasoning traces (`32` prompts); mine repetitive/stuck loop activations on a disjoint trap-prompt set (`24` prompts) to construct rank-64 $V_{\mathrm{REM}} \perp H_{\mathrm{concise}}$ (`orth_leak <= 1e-4`); sweep `ε ∈ {0.15, 0.30}` plus `ε=2.0` overdose cliff against rank-64 `null_rand_rem_orth` and `null_rand_raw`.
- **Track B2 — `$0` HF-GPU `commandcode` Inference-Time Schmitt-Trigger + `1:r:r^2` PAC Controller:**
  - Wrap live `commandcode --model thinkingmachines/inkling-2-mini` multi-turn reasoning evaluations (`60` held-out formal/math/code prompts, `seed=42`) with a dual-threshold **Schmitt-trigger loop detector** on rolling $n$-gram repetition & self-check pressure $s_t$ ($0 < \theta_{\mathrm{low}} < \theta_{\mathrm{high}}$, dwell $\ge \lceil(\theta_{\mathrm{high}}-\theta_{\mathrm{low}})/\Delta_{\max}\rceil$) coupled to `1:r:r^2` PAC check cadence (fast token check : medium block summary : slow verifier check). Compare directly against undefended baseline and single-threshold cutoff.
- **Falsifiable Kill Gates (`KG-LPI60B-1..4`):**
  - `KG-B1`: Pairwise co-activation matches `7/2032` within `1e-10`; out-of-sample Fiedler $\rho_{\mathrm{USWS}}$ beats random split on `>= 18/24` layers across passes.
  - `KG-B2`: BF16-controller `REM(ε*)` cuts repetitive-loop token bloat / `DreamAmp` by `>= 10%` at `<= 0.02` KLD on held-out concise answers, beating both rank-64 nulls; `ε=2.0` triggers `>= 3×` KLD cliff.
  - `KG-B3`: `commandcode` Schmitt+PAC cuts stuck-loop token waste by `>= 25%` with `<= 0.0 pp` accuracy loss and `>= 50%` fewer trigger state flips than single-threshold gating.
  - `KG-B4`: `100%` SHA-256 zero-drift on all unmodified NVFP4 expert shards; `0` Claude calls (`H4`).
- **Optional Downstream Release (`HF-PUBLISH-5`):** Only if `KG-B2` clears strongly, publish BF16-controller-cured **`ahrazzle/Inkling-2-Mini-REM-LoopGuard`** (`1× l40sx1`, `~$1.80` pack/verify; `SOP-13` + `apros`).

---

### 3(c). `EXP-LPI60C-GEMMA4-FLAGSHIP` — `google/gemma-4-26B-A4B-it` (+ Optional `E4B-it` L4 Control) $\to$ **`HF-PUBLISH-3`**

- **Strategic Choice (`Law 4`):** Between `google/gemma-4-E4B-it` (Dense+PLE, `8.00B`, already covered by `ahrazzle/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw` in `LPI-38`) and **`google/gemma-4-26B-A4B-it`** (`25.81B` BF16, `48.07 GiB`, `30 × 128 = 3,840` routed experts `top-8`, **NO `ahrazzle` packed release yet**, open `G3c` adaptive PGD continuation from `siliquant#163`), **`google/gemma-4-26B-A4B-it` is the flagship target for `HF-PUBLISH-3`** (`ahrazzle/Gemma-4-26B-A4B-FWHT-PCWSC-REM-4bit`). An optional `$0.60` `1× l4x1` control on `google/gemma-4-E4B-it` verifies dense-PLE `REM + FWHT × PC-WSC+DRQ` invariance across architectures.
- **Mandatory `SOP-25` Calibration Fix Carried from Strike D (`G0b`):** Raw untemplated WikiText-2 on `-it` produced `PPL = 21,783` due to chat formatting + `final_logit_softcapping=30.0`, while chat-templated OCR hit `12/12`. Calibrate and grade on **chat-templated held-out reasoning/text (`16` cal / `16` disjoint eval, grading relative KLD vs BF16 logits + exact task accuracy) + chat-templated `12`-card OCR suite**, reporting raw WT2 KLD strictly as a secondary logit-fidelity diagnostic.
- **Operators & 4-Stage Execution (`1× a100-large` `80 GB` `$2.50/hr` for C1/C2/C4; `1× h200` `$5.00/hr` fallback ONLY if C3 60-step PGD autograd peaks `> 75 GiB`):**
  1. **`C1` `USWS` `7/2032` MoE Audit:** Exact `7/2032` pairwise co-activation (`<1e-10`) across all `30` layers (`3,840` experts) + out-of-sample Fiedler block-Schur $\rho_{\mathrm{USWS}}$ vs uniform `k=8, E=128` null (`sliding` vs `full` attention layers compared explicitly).
  2. **`C2` `FWHT × PC-WSC+DRQ` + Standalone `REM` (`NO` pre-quant `WT-NREM`):** Pin `0.0422%` routers (`10.90M` params) in BF16 (curing Strike D's `1.297` KLD / `11.88%` turnover cliff). Test `FWHT × 4-bit PC-WSC+DRQ` (`~14.75 GiB`) against Strike D's unrotated `G1_pcwsc_drq_clip` (`1.485` KLD) and `G1_pcwsc_4b` (`16.83 GiB`, `1.389` KLD). Layer standalone $H$-orthogonal `REM(ε ∈ {0.15, 0.30}, k=64)` + `ε=2.0` overdose cliff vs rank-64 nulls.
  3. **`C3` `G3c` Continuation — Post-`D9e` Recalibrated *Drosophila* Schmitt-Trigger `D9e × C3b` Braid:** Jointly train `C3b` `V_ctrl` (`97,797` params) on **post-`D9e` visual features** (eliminating Strike D's `SOP-22b` static `12/12 -> 9/12` clash where `D9e` shifted dense-text `erank` `48.5–52.5 -> 59.7–62.5 > τ=47.835`) gated by a dual-threshold **Schmitt trigger** ($\theta_{\mathrm{low}} < \theta_{\mathrm{high}}$, dwell-locked). Attack with live white-box **60-step 2-restart adaptive STE+EoT PGD** (`L_inf <= 8/255`) that broke standalone `D9e` at `99.29%` in-band energy (`KL=26.625`) in Strike D.
  4. **`C4` `HF-PUBLISH-3` Packing & Verification:** Export packed `ahrazzle/Gemma-4-26B-A4B-FWHT-PCWSC-REM-4bit` (`~14.8 GiB`, Apache-2.0, `100%` Hub SHA-256 + Triton/dequant logit parity + `10 Hz` board-only NVML + `apros` card, `0` internal IDs).
- **Falsifiable Kill Gates (`KG-LPI60C-1..5`):**
  - `KG-C1`: Exact `7/2032` identity (`<1e-10`); out-of-sample Fiedler $\rho_{\mathrm{USWS}} <$ random on `>= 23/30` layers.
  - `KG-C2`: `FWHT × 4-bit PC-WSC+DRQ` (`14.75 GiB`) cuts KLD by `>= 10%` vs `G1_pcwsc_drq_clip` (`1.485`) and beats `G1_pcwsc_4b` (`1.389`) at `12/12` clean OCR with BF16 routers (`0` churn spike).
  - `KG-C3`: Standalone `REM(ε*) + FWHT × PC-WSC+DRQ` adds `<= +0.015` KLD while reducing `mean(DreamAmp, AdvAmp) >= 5%` vs rank-64 nulls; `ε=2.0` triggers `>= 3×` KLD cliff.
  - `KG-C4`: Post-`D9e` Schmitt-`C3b` restores `12/12` clean OCR (`WT2_KLD = 0.0`), cuts chattering flips `>= 50%`, and cuts live adaptive PGD `mean_KL` by `>= 30%` vs `D9e_only` (`13.3125`, `nonzero_grad_frac >= 0.90`).
  - `KG-C5`: `HF-PUBLISH-3` passes `15/15` `SOP-13` parity & hygiene checks (`WEIGHTS=0` in git).

---

### 3(d). `EXP-LPI60D-GOEDEL-PROVER` — `Goedel-LM/Goedel-Prover-V2-8B` (Exact Lean `4.36.0` `leanchecker` Oracle $\to$ **`HF-PUBLISH-4`**)

- **Why This Track Is Scientifically Decisive:** Every metric in `EXP-LPI60D` is graded by a **zero-heuristic exact mathematical oracle** — our pinned **`Lean 4.36.0` (`611c117bfaf7`) + `leanchecker --fresh`** with literal `[]` axiom enforcement (`0` `sorry`, `0` `axiom`, `0` `propext`/`Classical.choice`, `0` heuristic LLM-as-judge).
- **Verified Model & Locked `Foundation-0` Pure-`Init` Corpus:**
  - **Primary Model (`1× l4x1` `$0.80/hr` or `1× l40sx1` `$1.80/hr`):** `Goedel-LM/Goedel-Prover-V2-8B` (`sha: dfd02e6271a5`, Apache-2.0, ungated, `8.19B` `Qwen3ForCausalLM`, `15.26 GiB` BF16).
  - **Phase-2 Stretch Model (`1× a100-large` `$2.50/hr`):** `PrincetonPLI/Goedel-Prover-V3` (`sha: a3c768ef80fa`, Apache-2.0, `27.36B` `Qwen3.8-27B` hybrid GDN agent, `50.96 GiB` BF16) — unlocked ONLY after `V2-8B` passes `KG-D1..D4`.
  - **Locked Strictly Disjoint `Foundation-0` Lean `4.36.0` Splits (`studies/siligoedel-qwen4/data/`, `payload_sha256: cbb0c9279636`, `0` cross-split alpha/statement/module/family overlap, `100%` Apache-2.0/MIT):**
    - **`train.jsonl` (`3,426` theorems):** Disjoint valid-proof Hessian calibration pool ($H_{\mathrm{valid}}$, `128` verified proof trajectories from `bayt-al-hikma`, `ground0`, `incentre-lattices`, `math0`).
    - **`val.jsonl` (`485` theorems):** Disjoint failure-mining pool (`n=64` rollouts graded by `leanchecker --fresh`) to collect **compiler-rejected trajectories** (tactic loops, invalid Lean `4.36.0` syntax, hallucinated Mathlib tactics like `ring`/`linarith` in Pure-`Init`, `sorry`) and extract $V_{\mathrm{REM}} \perp H_{\mathrm{valid}}$ (`rank k=64`, `orth_leak <= 1e-5`).
    - **`test_pure_init.jsonl` (`788` total; locked `n=200` 5-family `SGQ4` benchmark subset):** Held-out exact-oracle evaluation (`Pass@1` and `Pass@8`, using our verified chained read-only `.olean` prefix cache + isolated-namespace single-umbrella `leanchecker --fresh` for `7.03×` faster verification!). Direct comparison to `Qwen/Qwen4-35B-A3B` BF16 (`Pass@1 = 30.00%`, `Pass@8 = 58.00%`).
- **7-Arm Controlled Protocol (Strict `Law 4` Preflight + Exact Oracle):**
  - **`D0` Preflight (`5m`, `n=32` `val.jsonl`):** Confirm `Goedel-Prover-V2-8B` with explicit Pure-`Init` Lean `4.36.0` prompt clears `Pass@8 >= 15%` before spending on full calibration. *(Fallback if Mathlib lock-in causes `< 15%`: run identical disjoint valid/invalid split on Lean `4.34.0`+Mathlib MiniF2F OR pivot to `PrincetonPLI/Goedel-Prover-V3`.)*
  - **Arms on held-out `n=200` `test_pure_init`:**
    1. `Arm0_BF16_base`
    2. `Arm1_BF16_REM_015` & `Arm2_BF16_REM_030` (compiler-grounded $H$-orthogonal `REM`)
    3. `Arm3_BF16_REM_200_overdose` (`ε=2.0` overdose cliff control)
    4. `Arm4_4b_RTN` vs `Arm4b_4b_WTNREM_RTN` (testing `WT-NREM` strictly on non-compensated RTN!)
    5. `Arm5_4b_FWHT_PCWSC_DRQ` (`~5.2 GiB` packed — fits `8 GiB` consumer GPUs!)
    6. `Arm6_4b_FWHT_PCWSC_DRQ_plus_REM` (**`HF-PUBLISH-4`** candidate: `REM(ε*) + 4-bit FWHT × PC-WSC+DRQ`, NO pre-quant `WT-NREM`)
    7. `Arm7_Null_Rand_REM_Orth` & `Arm8_Null_Rand_Raw` (matched rank-64 nulls)
- **Falsifiable Kill Gates (`KG-LPI60D-1..5`):**
  - `KG-D0`: `val.jsonl` (`n=32`) baseline `Pass@8 >= 15%` under Pure-`Init` Lean `4.36.0` `leanchecker --fresh` (else trigger documented pivot before full spend).
  - `KG-D1`: `Arm5_4b_FWHT_PCWSC_DRQ` (`~5.2 GiB`) retains `>= 95%` of `Arm0` `Pass@8` (within `-2.5 pp`) and strictly beats `Arm4_4b_RTN` by `>= +4.0 pp` `Pass@8`.
  - `KG-D2`: `Arm6` (`REM(ε*) + 4-bit FWHT × PC-WSC+DRQ`) either lifts `Pass@1`/`Pass@8` OR reduces compiler-rejected tactic-loop/invalid-syntax rate by `>= 10%` relative at `<= 0.5 pp` `Pass@8` drop vs `Arm5`, strictly beating both `Arm7` and `Arm8` nulls (`p < 0.05` Holm-corrected).
  - `KG-D3`: `Arm3_BF16_REM_200` exhibits `>= 3×` KLD blowup or `>= 50%` `Pass@8` collapse.
  - `KG-D4`: `100%` of accepted proofs independently re-verified via `leanchecker --fresh` with literal `[]` axioms; **`HF-PUBLISH-4`** (`ahrazzle/Goedel-Prover-V2-8B-FWHT-PCWSC-REM-4bit`) passes `SOP-13` + `apros` + `10 Hz` board-only NVML.

---

### 3(e). `EXP-LPI60E-CAELIS-HOLOSPHERE-RESOLVENT` — `Caelis / HoloSphere` (`$0.00` GPU Exact-Operator Synthesis)

- **Exact `Law 5` `Stage A -> B` Bare-Operator Transfers (Zero Vocabulary Smuggling):**
  1. **Operator Transfer #1 — `WT-NREM` $\equiv$ `Caelis` Thomson–Schur Resolvent (`bi0#5` Family 4b $\leftrightarrow$ `Foundation-0/continuum#43` `CaelisContinuumInversion.lean:2843–2931` & `continuum_operators.py:72–103`):**
     Strip all biological terminology: on $\mathrm{Sym}_+(d)$ with empirical second-moment covariance $S = H = \sum_{j=1}^N w_j u_j u_j^\top$ and ridge parameter $a > 0$, setting $\lambda := 1/a$ yields the exact identity
     $$(H + a I_d)^{-1} \equiv \frac{1}{a}\Bigl(I_d + \frac{1}{a} H\Bigr)^{-1} = \lambda\,(I_d + \lambda S)^{-1}.$$
     By `CaelisContinuumInversion.lean` Master Theorem 2B (`thomson_schur_resolvent_generating_fn_3x3`) and the Faddeev–LeVerrier adjugate recurrence $B_0(S)=I_d$, $e_p(S)=\frac{1}{p}\operatorname{tr}(S B_{p-1}(S))$, $B_p(S)=e_p(S)I_d - S B_{p-1}(S)$:
     $$W_{\mathrm{WT}}(a,\gamma) = W\bigl(I_d - (1-\gamma)\, a (H + a I_d)^{-1}\bigr) = W\left(I_d - (1-\gamma)\,\frac{\sum_{m=0}^{d-1} \lambda^m B_m(S)}{\sum_{p=0}^d \lambda^p e_p(S)}\right), \qquad \lambda = \frac{1}{a}.$$
     Cleared of denominators for exact integer Lean `4.36.0` verification (`D(\lambda,S)=\det(I_d+\lambda S)`, $R(\lambda,S)=\operatorname{adj}(I_d+\lambda S)$):
     $$D(\lambda, S)\, W_{\mathrm{WT}}(1/\lambda, \gamma) = W\bigl(D(\lambda, S)\, I_d - (1-\gamma)\, R(\lambda, S)\bigr).$$
     - **Honest Complexity Scope (`Law 4`):** Constructing $S$ collapses $N\times N$ dual-Gram inversion $O(N^3) \to O(N d^2)$. Full-$d$ Faddeev–LeVerrier costs $O(d^4)$, so **polynomial Faddeev–LeVerrier `WT-NREM` runs in $O(N d^2)$ strictly in two exact regimes**: (i) **fixed small-$d$ geometric blocks** (`HoloSphere` $SU(2) \cong S^3$ $d=4$ quaternion cells, `SiliSphere-2.0` $r=4$ Woodbury adapters, `Caelis` $d \in \{3, 4, 8\}$ — exact closed-form register-only adjugate with **zero Cholesky/LU and zero HBM spill!**), and (ii) **order-$K$ truncated Cayley–Menger / Krylov Faddeev–LeVerrier** ($K \ll d$, cost $O(N d^2 + K d^3)$ with explicit spectral remainder certified).
  2. **Operator Transfer #2 — Cnidarian Foster Leverage (`bi0#5` Family 7b, `N0: arXiv:2611.22070` Elmeligy–Pashine–Schwarz) $\equiv$ Weighted `Caelis` `thomson_dtn` (`continuum_operators.py:102`):**
     $$f_i(\lambda) := \lambda\, w_i\, u_i^\top (I_d + \lambda S)^{-1} u_i = \frac{\lambda\, w_i}{D(\lambda, S)} \sum_{m=0}^{d-1} \lambda^m\, u_i^\top B_m(S)\, u_i, \qquad \sum_{i=1}^N f_i(\lambda) = \operatorname{tr}\!\bigl(\lambda S(I_d + \lambda S)^{-1}\bigr) = d_{\mathrm{eff}}(\lambda) \le \operatorname{rank}(S).$$
     This turns `Caelis`'s `thomson_dtn` directly into **Foster-Leverage Adaptive Quadrature** on $S^{d-1}$: sampling/reweighting nodes by $f_i(\lambda)$ achieves $(1\pm\epsilon)$ spectral approximation of $S$ at $O(d_{\mathrm{eff}}(\lambda)\log d/\epsilon^2)$ nodes vs uniform $O(N)$.
  3. **Operator Transfer #3 — *Drosophila* Hysteretic Schmitt-Trigger Frame-Locking (`bi0#5` Family 7a $\leftrightarrow$ `Moissanite-Labs/holosphere#27` `Cayley.lean` & `SiliSphere-2.0` `LoopCD-Hidden` `thresh=8.0`):**
     Replace single-threshold $S^3$ Cayley retraction/control-frame re-locking and `LoopCD-Hidden` outlier gating with dual-threshold hysteretic Schmitt-trigger latching ($0 < \theta_{\mathrm{low}} < \theta_{\mathrm{high}}$, guaranteed minimum dwell $\ge \lceil(\theta_{\mathrm{high}}-\theta_{\mathrm{low}})/\Delta_{\max}\rceil$, `0` retractions when clean $s_t < \theta_{\mathrm{high}}$, single-flip latching vs $N$-flip boundary chattering).
- **Target Repos (Folder-First `SOP-14`, `0` New Repos):**
  1. **`Foundation-0/continuum`** (Primary): add-only `studies/caelis-wt-resolvent-foster-schmitt/` extending merged `#43` (`studies/caelis-continuum-inversion-v1/`).
  2. **`Moissanite-Labs/holosphere`** (Companion): add-only `studies/holosphere-faddeev4-schmitt-frame/` extending `#27` (`studies/cayley-geodesic-retraction-vctrl/`) with exact $d=4$ $SU(2)$ Faddeev–LeVerrier `WT-NREM` + Schmitt frame-lock C11 & Triton/CUDA (`<= 40`-reg `sm_86`) verifier.
  3. **`Moissanite-Labs/silikernels`** (Phase-2 Export): optional `4×4` register-only Faddeev–LeVerrier resolvent epilogue under `cpu/avx512/` + `cuda/sm86/` only after `continuum` + `holosphere` pass CI.
- **Verification Plan & Kill Gates (`KG-LPI60E-1..5`, `$0.00` GPU):**
  - `KG-E1` (Lean `4.36.0`): `>= 60` Pure-`Init` literal `[]`-axiom theorems (`leanchecker --fresh RC=0`, `0` Mathlib) proving cleared-denominator $d=3$ & $d=4$ Faddeev–LeVerrier `WT-NREM` $\equiv$ `Caelis` resolvent, cleared-denominator Foster sum rule (`N0:2611.22070` credited), and Schmitt-trigger $S^3$ dwell/zero-waste/anti-chattering bounds.
  - `KG-E2` (C11 / Exact-$\mathbb{Q}$ Parity & Mutation): `0`-shared-code `fractions.Fraction` Python + strict ISO C11 (`-std=c11 -Wall -Wextra -Werror -pedantic`, ASan/UBSan, `3× -I/-O/-W` bit-exact) emit byte-identical `certificate.json` and kill `100%` of `>= 80` distinct single-site operator/guard mutants.
  - `KG-E3` (Polynomial `WT-NREM` Speed & Accuracy): On $d=4$ $SU(2)$ blocks ($N \in \{256 \dots 4096\}$), closed-form Faddeev–LeVerrier `WT-NREM` matches `float64` `linalg.solve` to `max_abs_err <= 1e-13` and beats dense per-cell `solve` by `>= 5×` wall-clock (`0` dynamic allocation; Triton/C11 `<= 40` regs where CUDA-compiled).
  - `KG-E4` (Foster Adaptive Quadrature): On anisotropic spherical mixtures ($d \in \{4, 8, 16\}$, $N=4096$, `5` seeds), Foster-leverage quadrature ($M=128$) cuts operator-norm error $\|\hat{S}-S\|_2/\|S\|_2$ by `>= 40%` vs matched-budget uniform sampling (`p < 0.01`).
  - `KG-E5` (Schmitt Frame-Locking): Under noisy $S^3$ boundary oscillation, dual-threshold Schmitt frame-lock cuts retraction flips by `>= 80%` vs single-threshold gate while maintaining `0` retractions on clean $s_t < \theta_{\mathrm{high}}$.

---

## 4. HF Jobs Budget Allocation Plan (`~$81.10` PI / `~$102.32` Ledger Remaining)

All rates verified live via `hf jobs hardware` (`2026-12-13`). Modal remains **FROZEN (`$0`)**; Daytona remains **CPU-ONLY**; Brev (`$14.18`) remains reserve.

| Workstream | HF Repo / Target | Verified Flavor & Rate | Est. Time | Expected Cost | Conservative Cap | Gate / Output |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| **(a1) Qwen4-35B Strike E (ACTIVE)** | `Qwen/Qwen4-35B-A3B` | `h200` (`$5.00/hr`) | `25–30m` | `$2.50` | `$3.75` *(prereg max `$10`)* | `siliquant` PR (`USWS`+`FWHT`+`REM`+`E3`) |
| **(a2) `HF-PUBLISH-2` Pack & Upload** | `ahrazzle/Qwen4-35B-A3B-PCWSC-C1e` *(or `FWHT-PCWSC-REM-4bit`)* | `h200` (`$5.00/hr`) | `35–45m` | `$3.50` | `$5.00` | Public **`HF-PUBLISH-2`** (`SOP-13`+`apros`) |
| **(b1) Inkling-2-Mini Looped MoE** | `thinkingmachines/Inkling-2-Mini` | `a100-large` (`$2.50/hr`) | `45–60m` | `$2.50` | `$3.75` | `EXP-LPI60B` (`7/2032` 3-pass `USWS` + BF16 `REM`) |
| **(b2) Inkling-2-Mini API Schmitt+PAC** | `commandcode` (`thinkingmachines/inkling-2-mini`) | Local CLI (GOAT 10x sub) | — | `$0.00` | `$0.00` | Zero-GPU reasoning-loop suppression |
| **(c1) Gemma-4-26B-A4B Full + `G3c`** | `google/gemma-4-26B-A4B-it` | `a100-large` (`$2.50/hr`) / `h200` (`$5/hr` PGD) | `45–60m` | `$3.75` | `$5.50` | `EXP-LPI60C` (`7/2032`+`FWHT`+`REM`+Schmitt PGD) |
| **(c2) `HF-PUBLISH-3` Pack & Upload** | `ahrazzle/Gemma-4-26B-A4B-FWHT-PCWSC-REM-4bit` | `a100-large` (`$2.50/hr`) | `40m` | `$1.67` | `$2.50` | Public **`HF-PUBLISH-3`** (`SOP-13`+`apros`) |
| **(c3) Gemma-4-E4B Dense-PLE Ctrl (Opt)** | `google/gemma-4-E4B-it` | `l4x1` (`$0.80/hr`) | `45m` | `$0.60` | `$1.00` | Dense+PLE `REM+FWHT` cross-check |
| **(d1) Goedel-Prover-V2-8B Lean `4.36.0`** | `Goedel-LM/Goedel-Prover-V2-8B` | `l40sx1` (`$1.80/hr`) / `l4x1` (`$0.80/hr`) | `1.5h` / `3h` | `$2.70` | `$4.50` | `EXP-LPI60D` (`leanchecker` exact `Pass@1/8`+`V_REM`) |
| **(d2) `HF-PUBLISH-4` Pack & Upload** | `ahrazzle/Goedel-Prover-V2-8B-FWHT-PCWSC-REM-4bit` | `l4x1` (`$0.80/hr`) | `30m` | `$0.40` | `$0.80` | Public **`HF-PUBLISH-4`** (`SOP-13`+`apros`) |
| **(e) Caelis / HoloSphere Formal+C11** | `Foundation-0/continuum` + `Moissanite-Labs/holosphere` | Local CPU + Lean `4.36.0` | — | `$0.00` | `$0.00` | `EXP-LPI60E` (`[]` Lean + C11 + Foster + Schmitt) |
| **CORE 5-FLAGSHIP SUBTOTAL** | **All 5 Flagships + `HF-PUBLISH-2/3/4`** | — | — | **`$17.62`** | **`$26.80`** | **`21.7%`–`33.0%` of `$81.10` PI pool** |
| *(Phase-2 Stretch — Gated)* | `PrincetonPLI/Goedel-Prover-V3` (`a100-large`) + `HF-PUBLISH-5` Inkling (`l40sx1`) | `a100-large` + `l40sx1` | `2.5h` | `$5.55` | `$8.50` | Unlocked only after Core passes |
| **GRAND TOTAL (Core + Stretch)** | — | — | — | **`$23.17`** | **`$35.30`** | **Leaves `~$45.80–$57.93` PI / `~$67.02–$79.15` ledger!** |

### Execution Dispatch Order (Maximum Information-per-Dollar & Zero-Conflict)

1. **Immediate Parallel (`$0.00` GPU):** Dispatch **`EXP-LPI60E`** (`Foundation-0/continuum` + `Moissanite-Labs/holosphere` Lean/C11) and **`EXP-LPI60B` Track B2** (`commandcode` Inkling Schmitt+PAC) immediately while `Strike E` (`Qwen4-35B-A3B`) finishes on H200.
2. **Next GPU Wave (Cheap-First Validation):** Launch **`EXP-LPI60D`** (`Goedel-Prover-V2-8B` `D0` 5-min preflight $\to$ full `l40sx1`/`l4x1` run $\to$ `HF-PUBLISH-4`) and **`HF-PUBLISH-2`** (`Qwen4-35B` packed release once `Strike E` commits).
3. **Second GPU Wave (`a100-large` `$2.50/hr`):** Launch **`EXP-LPI60C`** (`Gemma-4-26B-A4B-it` full suite + `G3c` Schmitt adaptive PGD $\to$ **`HF-PUBLISH-3`**) and **`EXP-LPI60B` Track B1** (`Inkling-2-Mini` 3-pass looped `USWS` + BF16-controller `REM`).
4. **Gated Phase-2 Stretch:** Only if Core clears `KG-D1..D4` and `KG-B2`, unlock `PrincetonPLI/Goedel-Prover-V3` (`27B`) and `HF-PUBLISH-5` (`Inkling-2-Mini-REM-LoopGuard`), preserving `>$45` PI buffer for follow-on publications or AlphaXiv camera-ready ablations.
