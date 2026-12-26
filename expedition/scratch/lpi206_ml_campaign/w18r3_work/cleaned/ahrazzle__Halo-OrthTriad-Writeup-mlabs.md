---
title: OrthTriad on HALO — Verified Multi-Track Writeup
emoji: 🔬
colorFrom: gray
colorTo: green
sdk: static
app_file: index.html
pinned: false
license: apache-2.0
short_description: "HALO 1.3.1: 28.82x CPU16, 2.35x/1.35x/1.31x H200, 198.7k WC"
models:
  - ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs
  - ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs
  - google/gemma-4-31B-it
  - google/gemma-4-26B-A4B-it
  - meta-models/Muse-Glimmer-30B
  - thinkingmachines/Inkling-2-Mini
  - thinkingmachines/Inkling-2-Small
  - Qwen/Qwen3-4B-Instruct-2507
datasets:
  - ahrazzle/Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs
  - ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs
---

# OrthTriad on HALO

Team lead: [@ahrazzle](https://x.com/ahrazzle) · Public competition fork: [`ahrazzle/halo`](https://github.com/ahrazzle/halo) (`competition@f46dfdbb0b`, `main@69f67a8f08`) · Companion public repositories: [`Foundation-0/wc-showcase`](https://github.com/Foundation-0/wc-showcase), [`Foundation-0/wc-opti`](https://github.com/Foundation-0/wc-opti), [`Foundation-0/wc-spec`](https://github.com/Foundation-0/wc-spec).

Boundary failures in post-trained models follow architectural structure, whereas preprocessing and training stalls follow avoidable data movement underneath the loop. Treating either layer as a generic template obscures the mechanism doing the work.

## Submitted HALO 1.3.1 Competition Tracks (4 Tracks)

Three H200 optimization branches are live on [`ahrazzle/halo`](https://github.com/ahrazzle/halo) (`final_review: true` against `Halo 1.3.1` `f46dfdbb0b`, re-verified inside clean read-only `hopper-1.3.1` containers with 3-repeat `compare.py` sweeps and matched cold pairs inside the 30-minute judge budget), alongside **`ft-meta`** as our 4th submitted HALO 1.3.1 competition track (680-step offline DAPO LoRA on `meta-models/Muse-Glimmer-30B`, public HF adapter [`ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs`](https://huggingface.co/ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs) & dataset [`ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs`](https://huggingface.co/datasets/ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs)):

| Submitted Track | Reference / Artifact | Model & Task | Verified HALO 1.3.1 Result | Standalone Writeup |
| :--- | :--- | :--- | :--- | :--- |
| **[`opt-hf`](https://github.com/ahrazzle/halo/tree/opt-hf)** | [`d77d83858c`](https://github.com/ahrazzle/halo/commit/d77d83858cf579cf015117e40b1771c51a739970) (`21fb0631`) | `Qwen/Qwen3-4B-Instruct-2507` (`1gpu` offline GRPO) | **`2.3537x`** (`7.18 -> 16.9 samples/s/GPU`, `+135.37%`; `6k×8 3.1449x`; cold `150.09s -> 101.46s`, `8.39 min` total; `398/398` updated params) | [`tracks/opt-hf.html`](tracks/opt-hf.html) |
| **[`opt-meta`](https://github.com/ahrazzle/halo/tree/opt-meta)** | [`6e3f67a96d`](https://github.com/ahrazzle/halo/commit/6e3f67a96d92729429940fd772e0d93f05545d05) (`d8d2dcf4`) | `meta-models/Muse-Glimmer-30B` (`1gpu` SFT LoRA) | **`1.3494x`** (`2,340.8 -> 3,158.7 tok/s/GPU`, `+34.94%`; `9/9` outside noise; `1k×1 1.6495x`; `-27.8 GiB` at `4k×5`; **`32k×1` unlock `2,924.5 tok/s` @ `101.2 GiB`** vs base OOM; cold `288.50s`, `20.36 min` total; `63/63 PASS`) | [`tracks/opt-meta.html`](tracks/opt-meta.html) |
| **[`opt-inkling`](https://github.com/ahrazzle/halo/tree/opt-inkling)** | [`ccc19f29d8`](https://github.com/ahrazzle/halo/commit/ccc19f29d83a95f3eff6d77a832040724f6bb560) (`a62aa5a9`) | `thinkingmachines/Inkling-2-Mini` (`1gpu` SFT LoRA) | **`1.3095x`** (`2,427.1 -> 3,178.3 tok/s/GPU`, `+30.95%`; `9/9` outside noise; `4k×1 1.3857x`; `-40.7 GiB` at `4k×5`; **`32k×1` unlock `2,783.5 tok/s` @ `112.0 GiB`** vs base OOM; cold `254.87s`, `18.23 min` total; `63/63 PASS`) | [`tracks/opt-inkling.html`](tracks/opt-inkling.html) |
| **`ft-meta`** | [`Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs`](https://huggingface.co/ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs) | `meta-models/Muse-Glimmer-30B` (680-step offline DAPO LoRA) | **`41/42 = 97.62%`** dev `error_code:NONE` vs `0/42` base (`p=9.095e-13`; `p=0.375` vs banked `38/42`; `42/42` `SYM-2P`; **`0/113` live WC flags**, `<=2.616%` 95% Clopper–Pearson bound, `0.704 J/tok` NVML) paired with an honest **80-item unseen neutral-ID eval** (`max 5-gram Jaccard 0.0258` vs train: `80/80` verdict/`error_code`, **`0/80` exact semantic match** `p=1.0`, `5/80` base vs `14/80` lora live WC flags). | [`tracks/ft-meta.html`](tracks/ft-meta.html) |

## Companion Verified Research Tracks

The studies below were run and archived with full JSON receipts and standalone writeups, while remaining clearly separated from the four submitted tracks above:

| Research Track | Model | Verified Result & Scope | Standalone Writeup |
| :--- | :--- | :--- | :--- |
| **`opt-hf` (CPU16 C11)** | `Qwen/Qwen3-4B-Instruct-2507` | **`28.8244x`** safe-cache CPU16 (`2,299.1 -> 66,269.1 rows/s`, full-content SHA-256 cache repair, `cgroup v2`, cold `97.8s`, `36.04x` lower CPU-s, `8f242204`) | [`tracks/opt-hf.html`](tracks/opt-hf.html) |
| **`opt-gemma`** | `google/gemma-4-26B-A4B-it` | **`21/21 PASS`** 2x H200 SFT EP2 (`-4.28 GiB`, `122.0 -> 117.7 GiB`, `1.000x` inside DeepEP noise; bisection isolated 1-ULP Triton RMSNorm shifts flipping step-1 MoE router ties at `4k`, so kept opt-in) + historical CPU16 C11 (`26.0781x`) | [`tracks/opt-gemma.html`](tracks/opt-gemma.html) |
| **`opt-gpt-oss` / `opt-nemotron` / `opt-mistral`** | `gpt-oss-20b` / `Nemotron-3.5-30B` / `Mistral-Small-4-119B` | Pre-cache-repair historical CPU16 C11 study (`25.7123x`, `24.9015x`, `24.6492x`; `25.4844x` 7-track geomean; integrity-audit caveat preserved verbatim) | [`tracks/opt-gpt-oss.html`](tracks/opt-gpt-oss.html) · [`tracks/opt-nemotron.html`](tracks/opt-nemotron.html) · [`tracks/opt-mistral.html`](tracks/opt-mistral.html) |
| **`ft-gemma` (HF Research Study)** | `google/gemma-4-31B-it` | Live WC flags **`16.22% -> 0.00%`** (`[6,6,6]/37 -> [0,0,0]/37`, `p=0.03125` exploratory), `8/8` utility, `-101.9` tok, `n=150` 3-run RL `min_log_prob` phase map, NVML `318.18 W` / `346.19 Wh` combined; full Nebius teacher provenance disclosed. Public HF checkpoint & dataset linked in Space metadata. | [`tracks/ft-gemma.html`](tracks/ft-gemma.html) |
| **White Circle + `GI-4` + Lean `4.36.0`** | 5-modality guardrails + 30B/31B weights | **`198,655` live White Circle events** (`$496.64` notional / `$0.00` billed, `0` HTTP 429s, `125/125` causal DAGs, `100.0%/0.0%` `agent` TPR/FPR, `0.88%` hard-negative FPR, exposing `20.03%` and `30.79%` blind spots), real-weight `GI-4` Wishart pullback (`22.2x` stability, `2.622x` / `1.379x` KL lift, `Holm p=0.0036`), and **`59/59`** Pure-`Init` Lean `4.36.0` `[]`-axiom theorems (`leanchecker --fresh RC=0`). | Interactive report (`index.html`) · [`data/space_data.json`](data/space_data.json) |

## Adjacent Formal & Sleep-Operator Foundations

The public artefacts below are adjacent open-science work developed alongside the sprint; they are strictly separate from the frozen HALO competition submissions and do not enter any competition score above.

The same spectral geometry behind the `GI-4` Wishart pullback metric (`H + aI`) governs discrete sleep-consolidation and protected-subspace unlearning operators when weights are edited or quantised. Two companion public formalisations in [`Foundation-0/bi0`](https://github.com/Foundation-0/bi0) compile `246` zero-axiom `Init`-only Lean `4.36.0` theorems verified with `leanchecker --fresh` (`RC=0`): [`Foundation-0/bi0#4`](https://github.com/Foundation-0/bi0/pull/4) (merged, `106 []` theorems) formalises protected-subspace downscaling, anti-Hebbian unlearning with its exact `1/2 < p/q < 2` overdose boundary, nested `1:r:r^2` phase gating, and Woodbury–Tikhonov unification; [`Foundation-0/bi0#5`](https://github.com/Foundation-0/bi0/pull/5) (open PR, `140 []` theorems) extends the library to five comparative-sleep families, including variational `WT-NREM` optimality, unihemispheric block-Schur gating, microsleep resolvents, torpor active-replay necessity barriers, and a *Drosophila*-motivated Schmitt-trigger hysteresis gate. These proofs certify exact finite algebraic identities over discrete operators rather than biological calibration.

On live weights (`Nanbeige/Nanbeige4.3-3B`), public receipts in [`Moissanite-Labs/quant#164`](https://github.com/Moissanite-Labs/quant/pull/164), [`#165`](https://github.com/Moissanite-Labs/quant/pull/165), and [`#168`](https://github.com/Moissanite-Labs/quant/pull/168) (open PRs) locate the predicted two-sided `REM` window: at `eps* = 0.30`, held-out WikiText-2 perplexity moves to `31.2269` (vs `31.7334` BF16 base, `KLD = 0.022246 <= 0.05`, `9/16` exact prompts) while cutting `DreamAmp` by `-9.58%` and `AdvAmp` by `-10.71%`, outperforming matched `H`-orthogonal and unconstrained rank-64 random frames. Pushing past `eps = 1.00 -> 2.50` triggers an `11.01x` overdose cliff (`KLD 0.1391 -> 1.5312`, perplexity `92.88`, prompts `2/16`, `AdvAmp` flipping `-46.1% -> +363.5%`). Negative results are kept intact: pre-quantisation `WT-NREM` rescues uncompensated 3-bit RTN (`2.2396` vs `3.5907` KLD) yet underperforms ahead of `PC-WSC+DRQ` (`0.2011` vs `0.1945` at 4-bit; `1.6641` vs `1.1570` at 3-bit), and the `WT-NREM x REM` braid commutes to `0.158%` relative Frobenius error yet misses the `0.06` BF16 KLD gate (`0.0703`), whereas standalone `REM (eps* = 0.30)` before 4-bit `PC-WSC+DRQ` costs `+0.0028` KLD (`0.1974` vs `0.1945`) while retaining `DreamAmp -10.0%` and `AdvAmp -3.6%`. The live 4-bit flagship checkpoint is published publicly at [`ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs`](https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs) (`dualloop-sym-int4-v1`, `154/154` decoder projections at `4.125 bpw`, `3.67 GB` vs `8.34 GB` BF16, `31.8153` held-out WikiText-2 PPL, `9/16` prompts, `13.64 tok/s` fused Triton W4A16 on L4).

As an opt-in control principle from `bi0#5` Family 7, replacing a single chatter-prone switching threshold with a dual-threshold Schmitt trigger (`theta_low < theta_high`) eliminates single-step oscillation around a boundary and enforces a sharp minimum dwell `ceil((theta_high - theta_low) / Delta_max)` with single-flip latching, at the cost of a bounded response lag on transient spikes. That mechanism is documented strictly as a formal operator principle and is not enabled inside any frozen HALO competition loop.

## Platforms used

Every partner platform listed in `partner_tracks` (`modal`, `white-circle`, `nebius`, `baseten`) plus Hugging Face infrastructure is reconciled transparently below:

- **Modal (`modal`):** Ran all stock `hopper-1.3.0` and `hopper-1.3.1` `1x/2x H200` training, 3-seed paired evaluations, 12-point 3-repeat GPU `compare.py` sweeps, real-weight 30B/31B `GI-4` Wishart pullback runs, and 7-track `16-vCPU` `compare.py` benchmarks (`$56.0323` pre-sprint settled + `$2.3609` 7-track CPU16 + `$46.0261` `opt-hf`/`opt-meta`/`opt-inkling` GPU + `$23.91` `opt-gemma` 2x H200 EP2 + `$35.918` `ft-*` & `GI-4` sprint).
- **White Circle (`white-circle`):** Recorded **`198,655` live account events** across five modalities (`message`, `reasoning`, `tool`, `function`, `agent`) through December 12 (**`$496.64` notional** against the `$500.00` competition grant, **`$0.00` billed**, `0` HTTP 429 drops), including **`125/125`** verified 8-node causal run DAGs (`HTTP 200`, 8 nodes / 7 edges) and `45,580` balanced independent multi-modality red-team and hard-negative specificity checks.
- **NVIDIA Brev (infrastructure):** Dedicated `1x NVIDIA H200 SXM` (`hopper-1.3.1` read-only clean containers) ran the final 3-repeat official `compare.py` runs and independent cold pairs for `opt-hf` GRPO (`2.3537x`), `opt-hf` CPU16 (`28.8244x`), `opt-meta` (`1.3494x`), `opt-inkling` (`1.3095x`), the `21/21` `Qwen4-35B-A3B` GPU attention probe, and the 80-item unseen `ft-meta` evaluation (`~$54.7` Brev grant used; instance deleted immediately after collection).
- **Daytona (execution & grading — excluded from pinned `partner_tracks` enum):** Live Halo `1.3.1` isolated `DaytonaSandbox` (`network_block_all=true`) passed UTF-8 reset checks (`1.27s`) and graded all `8` environmental GRPO programming tasks (`24/24` positive assertions passed, `8/8` wrong-output controls rejected in `8.69s`); clean 4-vCPU Daytona containers also verified the full-content SHA-256 CPU16 cache repair (`13/13` tests + `4.295x` shard-hash speedup) and hosted the `45,580`-event White Circle multi-modality evaluation (`<$1.00` of `$300` CPU credit used; `0` active sandboxes).
- **Gemma proof provenance**  Nebius Token Factory generated proof candidates using deepseek-ai/DeepSeek-V4.1-Flash-1017-fast and zai-org/GLM-5.4. Gemma training and evaluation contain teacher-derived proofs, including verbatim completions. Lean verified proofs and White Circle scored policy behavior. Redistribution requires clearance.
- **Baseten (`baseten`):** **`$0.0062`** across `3` live `us-pdx-1` gVisor microVMs (`0.446s–1.147s` boot, `5/5` `oracle_lock_fs_checks` PASS, Lean `4.36.0` sandbox isolation verification).
- **Hugging Face Hub & Spaces (infrastructure):** Hosts public PEFT LoRA adapters (`ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs@01752d06`, `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs@857e750d`), zero-leakage datasets (`bce4ec6c`, `27589414`), `SHA256SUMS`, and this zero-CDN static Space at **`$0.00`**.

## Energy disclosure

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
