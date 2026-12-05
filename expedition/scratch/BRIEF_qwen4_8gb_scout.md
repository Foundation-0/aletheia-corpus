# Brief: `SiliQwen-4` 8GB Flagship Architecture & Exact Byte-Budget Blueprint (`Qwen/Qwen4-35B-A3B`) — Phase 1 Standard-Stack + Phase 2 BANKAI

## PI Directive
*"look what just released! https://huggingface.co/Qwen/Qwen4-35B-A3B & everyone is looking for 8gb versions, let's create a siliqwen flagship for qwen4 and give it to them! same as always, first standard stack compatible as efficient and high quality as possible, then we go bankai full stack optimization for the no holds barred version"*

## Hard Guardrails (`K-06` + `WEIGHTS=0` + `H4` + `SOP-12` + `SOP-13`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and read `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` for `SOP-13` publishing & `siliquant-hf-v1` / `SphereMap` requirements!).
- **STRICT `WEIGHTS=0` ON LOCAL DISK (NEVER download `.safetensors`/`.bin`/`.gguf` model weights locally!), CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`.**
- **HARD `H4` ZERO-CLAUDE RULE:** Zero Claude anywhere on quantization/inference/model-arch!
- **ZERO cloud spend yet** (this scout builds the exact verified blueprint, byte budget, code audit, and costed cloud launch script; cloud GPU spin-up happens in the next turn once blueprint & exact byte math are locked!).
- **NEVER print, echo, or commit any secret** (`chabi/*` strictly untouched/never logged; if using `$HOME/Projects/expedition/tools/tavily_client.py`, never print keys).
- **SOP-12 Disk Capture:** Append preregistered experiment cards (`EXP-SILIQWEN4-8GB-STD` & `EXP-SILIQWEN4-8GB-BANKAI`) to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and log Preregistration Amendment + SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`!

## Exact Technical Recon & Blueprint Deliverables
1. **Live Official HF Inspection of `https://huggingface.co/Qwen/Qwen4-35B-A3B` (`WEIGHTS=0` metadata/API only!):**
   - Fetch exact `config.json`, `model.safetensors.index.json`, `tokenizer_config.json`, `generation_config.json`, `README.md`, license, and HF repo file list (check `Qwen` org for sibling `Qwen4-*` releases today too — `SOP-10`/`SOP-18`!).
   - Inspect live community demand & ecosystem status (via HF API discussions + `tools/tavily_client.py`): what `llama.cpp` / `ik_llama.cpp` / `vLLM` / `SGLang` / `transformers` / `MLX` support exists TODAY (`2026-12-04`) for `Qwen4-35B-A3B`? What are people asking for in 8GB builds (VRAM cap, speed, PLE offload, vision stripping vs keeping ViT, GGUF vs HF format)?
2. **Exact Integer (`int`/`fractions.Fraction`) Tensor Anatomy & 8 GiB VRAM Budget (`scratch/verify_qwen4_8gb_budget.py`, `3x -I` bit-exact, `0` bare `assert`s!):**
   - Parse the REAL live `model.safetensors.index.json` + `config.json` from `Qwen/Qwen4-35B-A3B` (save metadata JSONs under `scratch/qwen4_meta/`, ZERO weights!).
   - Compute exact parameter counts & BF16 byte sizes for EVERY tensor group:
     - `embed_tokens` & `lm_head` (tied or untied? Check exact shape!)
     - **`PLE` (Per-Layer Embeddings)** — exact size & confirm CPU-lookup viability!
     - **`ViT` (Vision Tower)** & **`MTP` (Multi-Token Prediction head)** — exact size & confirm optional text-only stripping vs multimodal retention!
     - **`GDN` (`30L` linear-attn) vs `QSA` (`10L` full-attn)** — exact weights AND exact KV-cache + GDN recurrent-state bytes at `4K / 16K / 32K / 64K / 128K` context!
     - **`4`-stream GatedResidual / Hyper-Connection / norm / router / shared_expert** — exact bytes!
     - **`256E` routed MoE experts (`top-8` active)** — exact bytes & active bytes per token!
   - Prove exact byte budgets fitting **`<= 7.5 GiB` VRAM** (for `8 GiB` consumer GPUs like `RTX 3080 8GB` / `RTX 4060 8GB` / `RTX 5060 8GB` leaving `>= 0.5–1.2 GiB` for CUDA runtime + KV/GDN state!):
     - **Option S1 (Standard-Stack 100%-GPU Text-Core + CPU-PLE):** What exact bit-width per tensor group fits ALL non-PLE text weights inside `<= 7.2 GiB` VRAM in standard `llama.cpp` GGUF (`IQ1_S`/`IQ1_M`/`IQ2_XXS`/`IQ2_XS`/`IQ2_S` + `Q4_K`/`Q6_K`/`Q8_0` for dense/router/shared/lm_head) AND/OR standard `transformers` `siliquant-hf-v1`?
     - **Option S2 (Standard-Stack Hybrid GPU+RAM High-Quality 8GB):** Keep all dense `GDN`/`QSA` + shared experts + KV/GDN + top hot experts in `<= 7.2 GiB` VRAM at `Q4_K`/`IQ3_XXS`/`Q2_K`, offload cold routed experts + PLE to host RAM (`16–32 GiB` RAM) — calculate exact `tok/s` roofline on PCIe/DDR5!
     - **Option B1 (BANKAI Full-Stack `SiliQwen-4` 8GB):** Exact budget combining our verified **`T2` Gauge-Respecting `PostTrain-KN` (`G_free` DOFs of `Qwen4-35B-A3B`!)** + **`T3` 4-Rung `D³`-Cancelling Spherical-Design Tower** (`D₄+H64` `|W(F₄)|=1152` `1.5–2.0 bpw` on `256E` routed experts + `E₈+H64`/`BW16` `4.0 bpw` on dense/shared/router/lm_head!) + **async pinned-RAM CPU-PLE prefetch** + **`DetReduce-Core` Fix A (`0`-ULP)** + **fused `sm_86`/`sm_120` PTX kernels**! Compare exact `bpw`, `VRAM MiB`, estimated `PPL`/SQNR advantage, and memory-bandwidth `tok/s` roofline on `RTX 3080 8GB` (`384–448 GB/s`) & `Brev sm_120`!
3. **Inspect Our Existing `Moissanite-Labs/siliqwen` & `siliquant` Repos:**
   - Check local checkouts (`$HOME/Projects/siliqwen`, `$HOME/Projects/siliquant`, `$HOME/Projects/silikernels`) & GitHub remotes (`isPrivate`, `HEAD`, existing Qwen3/Qwen3.5 SiliQwen architecture, `siliquant-hf-v1` format, `SphereMap` kernels, `aletheia-hf-publish` pipeline!).
   - Identify exact code reuse & exact deltas needed for `Qwen4-35B-A3B` (`GDN` + `QSA` + `4`-stream GatedResidual + `PLE` + `256E` MoE)!
4. **Cloud Build & Verification Execution Plan (Brev `sm_120` `95 GiB` `$89.72` + Local `RTX 3080 8GB` Live NVML Bench):**
   - Exact step-by-step build plan with hard cost estimate (`<$5–$10` on 1x Brev `sm_120` `95 GiB`!), exact calibration/eval kill gates (WikiText-2 / held-out PPL, KL-divergence vs BF16 teacher, Needle/long-context, tool/code/math sanity, real NVML `tok/s` & `J/tok` on `RTX 3080 8GB` under `host_resource_guard.py`, `SOP-13` `ahrazzle/...` HF staging under `$HOME/hf-releases/` with `WEIGHTS=0` in `expedition/`!).
5. **Deliverables & Hygiene Gate:**
   - Script: `$HOME/Projects/expedition/scratch/verify_qwen4_8gb_budget.py` (`3x -I` bit-exact, `0` bare `assert`s).
   - Blueprint Report: `$HOME/Projects/expedition/scratch/SILIQWEN4_8GB_FLAGSHIP_BLUEPRINT.md` (`audit-check --safety-scan --include-host-hygiene PASS`, `0` leaks/host paths/secrets, `PYCACHE=0`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report/script paths, SHA-256s, exact byte-budget numbers (Phase 1 Standard-Stack vs Phase 2 BANKAI), `siliqwen` repo status, and cloud build cost estimate, then call `swarm_wait`.
