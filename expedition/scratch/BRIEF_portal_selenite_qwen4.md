# Brief: SOP-12 Auto-Dispatched Portal Excavation — Tsotchke-Corporation/Selenite-Qwen4-35B-A3B-Clear (HF + Author Portfolio + MoE Convergence)

**Role:** Frontier Model & MoE Architecture Excavator (`portal-selenite-qwen4`)
**Target Portal:** `https://huggingface.co/Tsotchke-Corporation/Selenite-Qwen4-35B-A3B-Clear`
**Output Report:** `$HOME/Projects/expedition/scratch/PORTAL_SELENITE_QWEN4_EXCAVATION.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_SELENITE_QWEN4.json`

## Objectives (Laws 1-5 + SOP-9/10/16/18/19/22/23 — ZERO Weight Downloads / ZERO GPU!)
1. **Full HF Model & Config Excavation (Metadata/JSON/Card ONLY — `WEIGHTS=0`, `K-06`):**
   - Query Hugging Face API (`https://huggingface.co/api/models/Tsotchke-Corporation/Selenite-Qwen4-35B-A3B-Clear`) and fetch small text/JSON files ONLY (`README.md`, `config.json`, `generation_config.json`, `tokenizer_config.json`, `model.safetensors.index.json` if present — **NEVER download `.safetensors` / `.gguf` / binary weight shards locally!**).
   - Extract exact architecture specs from `config.json` & `safetensors.index.json`: model class (`Qwen4` MoE? `num_experts`, `num_experts_per_tok`, `hidden_size`, `intermediate_size`, `moe_intermediate_size`, `num_hidden_layers`, `head_dim`, `QK-Norm`, `SwiGLU`/activation, `RMSNorm`, shared experts, linear/hybrid attention if any, context length, parameter count active vs total, license!).
   - Document what **"Selenite"** and **"Clear"** mean on the author's own terms (`OWN_TERMS_FIRST`): training/post-training method, dataset recipe, steering/abliteration/refusal/reasoning/commitment properties, reported benchmarks, and any limitations or claims lacking controls!
2. **Author-Graph & Multi-Platform Portfolio Expansion (`SOP-10`, `SOP-18`):**
   - Enumerate ALL public HF models, datasets, spaces, and collections under **`Tsotchke-Corporation`** (and any linked individual author handle / GitHub org/user via `gh api` / `search_web` / `$HOME/Projects/expedition/tools/tavily_client.py` if present!).
   - Trace ALL outbound nested links (depth 1->2: companion repos, training scripts, eval harnesses, papers, blog posts, base `Qwen4-35B-A3B` architecture details, sibling `Selenite` models). Save complete link DAG.
3. **Exact-Operator & Grand Convergence Audit (`Law 2b`, `Law 5`):**
   - Derive the **exact `G_free` function-preserving symmetry group** of `Qwen4-35B-A3B` directly from `config.json` (can we apply **Kempf–Ness `G_diag` Harmonic Gauge Fixing `#6288`**, **`bent_4` / Beehive `E₈+H64` `NVFP4` quantization `#6295`**, and **IC #1 `DetReduce-Core` `0`-ULP MoE/EP parity `#6289`** to a live `35B-A3B` MoE on our single `96 GB` Brev Blackwell `sm_120` GPU?!).
   - Check memory footprint on **Brev `96 GB` `RTX PRO 6000 sm_120`** (`35B` BF16 `~70 GB` fits on ONE `96 GB` Blackwell card, `NVFP4` `~18 GB` with only `3B` active params/tok!!).
   - Check direct bridges to:
     - **IC #1 `DetReduce-Core` (`0`-ULP MoE + `NVFP4` rollout-trainer parity)**,
     - **Flora `#6301` Mycorrhizal Dual-Currency MoE & `M6 Hodge-MoE`** (router inspection / load-balance / expert collapse analysis),
     - **HALO Dec-13 / `Commitment Tuning` / `Tinkling`** (can `Selenite-Qwen4-35B-A3B-Clear` serve as a second frontier 2026 architecture alongside `Gemma-4-31B` / `Qwen3.5-27B` / `Nemotron-3.5-30B`?!).
   - Explicitly list **Law-5 Rejects** (zero hype, zero vocabulary smuggling).
4. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Tsotchke-Corporation/Selenite-Qwen4-35B-A3B-Clear" --text "<domain-stripped primitives + Qwen4 MoE operators>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_SELENITE_QWEN4.json"`

## Constraints
- **ZERO weight downloads (`WEIGHTS=0`), ZERO local GPU (`K-06`), ZERO secret printing** (if using `tavily_client.py`, never print keys!).
- **DO NOT touch `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`** (`grand-compendium-archivist` will update all ledgers & Corpus Pass `#114` atomically!).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/PORTAL_SELENITE_QWEN4_EXCAVATION.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, SHA-256, exact `Qwen4-35B-A3B` architecture + "Clear" recipe, `Tsotchke-Corporation` portfolio gems, and Brev `sm_120` / `DetReduce-Core` / MoE feasibility) + `swarm_wait(since=6303)` in the same turn.
