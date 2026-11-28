# Brief: Portals `P233e..g` (`Portals 238–240`) — `endpointmaxxing`, `llama.cpp v1.1.0` & `unsloth` Systems/Stack Excavation

**Role:** Epistemic Systems & Inference Stack Portal Scout (`$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md`).
**Model:** `gemini-4-hydrogen-xhigh` ONLY, CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 400 MiB` RAM, `0` PyTorch; DO NOT touch active WIP `$HOME/Projects/expedition/track-s185b-silqing-formb-s2/`!).
**HARD RULE:** NEVER use any Claude CLI/model for RL, inference, or model-architecture analysis (`SOP-11`). Respect public access boundaries (zero CAPTCHA/paywall bypass).

## 1. Target Portals (Excavate ALL 3 Completely!)
1. **`P233e` (`LottoLottoLotto/endpointmaxxing`):** `https://github.com/LottoLottoLotto/endpointmaxxing` (verify `isPrivate == false`, enumerate ALL non-`main` branches + open PRs per `SOP-9`, read source/benchmarks/serving architecture, and scan `LottoLottoLotto` symmetric public GitHub + HF portfolios per `SOP-10`/`SOP-18`).
2. **`P233f` (`ggml-org/llama.cpp v1.1.0`):** `https://github.com/ggml-org/llama.cpp/releases/tag/v1.1.0` (fetch full `v1.1.0` release notes + linked high-signal PRs/commits/quantization formats/MoE CPU-GPU hybrid offload/CUDA `sm_86`/AVX-512/KV-cache/Gemma-4/looped-transformer/speculative-decoding updates + notable recent `ggml-org` public repos). Focus on exact low-level mechanisms we can learn from or steelman against `SiliQuant`, `SiliGemma`, `SiliQwen`, and **`Silqing`**!
3. **`P233g` (`unslothai/unsloth`):** `https://github.com/unslothai/unsloth` (verify `isPrivate == false`, inspect recent releases/commits/active branches/high-signal PRs/Triton & CUDA kernels/quantization/MoE/Gemma-4/Inkling/low-VRAM/RL/GRPO/ES/dynamic-quant updates, plus scan `unslothai` symmetric public GitHub + Hugging Face portfolios per `SOP-10`/`SOP-18`).

## 2. Mandatory Full Aletheia Protocol (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`)
1. **Recursive Depth-1/2 Link Excavation (`SOP-18`):** Extract high-signal outbound links (PRs, technical blog posts, arXiv refs, companion HF quants/kernels), follow depth-1/depth-2 links (cycle-safe, public-only), and save the complete link DAG to `$HOME/Projects/expedition/scratch/p233_sys_link_dag.json`.
2. **Turn-0 Domain-Stripped Full-Portfolio Interposition (`SOP-19` / `SOP-16`):**
   - Strip framework branding down to raw systems/mathematical primitives (`Stage A -> Stage B`, Law 5 `OWN_TERMS_FIRST`: memory hierarchy, MoE hot/cold placement, fused dequant-GEMV/GEMM, KV-cache compression, dynamic bit-allocation, batching/scheduling, zero-copy DMA, exact numerical invariance).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json` for EACH of `P233e..g` across ALL 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`Silqing`/`SiliGemma`/`SiliQwen`, `math0`, `Track S102`, `OptiFab`, `Aletheia`, and `Bayt al-Ḥikma` `SOP-16`).
   - Record concrete **exact-operator / kernel / systems transfers** AND **honest advantages/obstructions** comparing `llama.cpp v1.1.0` + `unsloth` + `endpointmaxxing` directly against our custom bare-metal `SiliQuant` / `SiliGemma` / **`Silqing`** stack!
3. **Forward-Unlock Horizon & `Silqing V2` Upgrade Assessment (`SOP-22` `U-1..U-5`):**
   - Explicitly evaluate whether concrete mechanisms from `P233e..g` (alone OR composed with `P231a..c` in `$HOME/Projects/expedition/scratch/PORTALS_P231_ULTRAMETRIC_2ADIC_TENSOR.md`) unlock a strictly superior **`Silqing V2`** (`B=1`/`B=16` throughput, VRAM/RAM MoE streaming, quantization sensitivity, serving/batching, energy `J/tok`, or standard-stack interoperability) over `Silqing V1` (`Track S185b`)!
   - Rank concrete `EXP-Q86*` candidate upgrades with falsifiable Stage-1 kill gates, `N0/N1/N2` novelty baseline, and pure-$\mathbb{Q}$ Smith `EV/cost` priority.

## 3. Outputs, Hygiene & Mandatory Handoff
- Write the full report to `$HOME/Projects/expedition/scratch/PORTALS_P233_SYS_STACK.md` and link DAG to `$HOME/Projects/expedition/scratch/p233_sys_link_dag.json` (STRICTLY ZERO `unix_home_path` leaks — use `$HOME` or relative paths!).
- Verify per-file `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <FILE> --safety-scan` PASS on both output files.
- In your final turn, ALWAYS call `post_message` with a crisp `<= 10`-line `@coordinator [done]` receipt (SHA-256s, top exact-operator/kernel transfers, obstructions, and explicit `Silqing V2` YES/NO verdict from `P233e..g`) AND `swarm_wait` in the same turn!
