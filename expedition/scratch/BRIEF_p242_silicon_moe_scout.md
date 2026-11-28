# Worker Brief: `p242-silicon-moe-scout` — Wave-23 Silicon, Bare-Metal, ANE, & MoE Portal Excavation (`P242a..d`) + Full Cross-Pollination (`Moissanite-Labs` + `Foundation-0`)

## Mission & Strict Constraints (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`)
- **CPU-ONLY DEEP EXCAVATION.** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), NEVER download multi-GB model weight shards (`Tess-4.5-26B-A3B` config/card/tokenizer metadata ONLY!), NEVER invoke Claude, NEVER bypass any CAPTCHA/gate. Keep RAM `< 1.0 GiB` and worker context `< 300K` (`rg -n`, `<= 120L` slices, `gh ... 2>/dev/null`).
- **Public-Only:** Verify `isPrivate == false` / `private == false` on all GitHub & HF repos.
- **Zero `unix_home_path` leaks:** Use `$HOME` / relative paths everywhere.

## Four Target Portals (`P242a..d`) — Full `SOP-9` / `SOP-10` / `SOP-18` Excavation
1. **`P242a` (`https://huggingface.co/migtissera/Tess-4.5-26B-A3B`):**
   - Inspect `config.json`, `README.md`, `tokenizer_config.json`, file list (NO shard downloads!) via HF API / `$HOME/.local/bin/hf`.
   - Enumerate **`migtissera`**'s public HF portfolio (`models`, `datasets`, `spaces`, `collections`) AND check any linked GitHub repos (`SOP-18`).
   - Compare exact architecture (`26B-A3B` MoE dims, num_experts, top_k, shared experts, RoPE/sliding/KV heads, quantization readiness) against our **`Silqing`** (`26.4B` MoE `ClassLRU(128) + Monna 2^7` + `SWAR127`) and **`U-1` (`Had.16.3 + Zero-Perm ActGram-EF`)**!
2. **`P242b` (`https://github.com/alesha-pro/llm.asm` — esp. `04-ring1-kernel-surgeon` & `02-baremetal-os`):**
   - Verify `isPrivate == false`, enumerate ALL branches (`SOP-9`), ALL open/recent PRs & issues, and scan **`alesha-pro`**'s other public GitHub repos (`SOP-10`).
   - Read actual source code in `04-ring1-kernel-surgeon`, `02-baremetal-os`, and sibling directories (`01-*`, `03-*`, etc.!). Extract exact bare-metal execution, register allocation, SIMD/asm, Ring-1/kernel-bypass, memory-arena, and deterministic latency tricks.
3. **`P242c` (`https://fbrrom.com/posts/fbr-ram-downloader` + `https://github.com/FBR-ROM/FBR-RAM-Downloader`):**
   - Fetch the blog post (`curl -fsSL`, honest report if gated/unreachable) and excavate ALL branches/PRs/code in `FBR-ROM/FBR-RAM-Downloader` (`isPrivate == false`) + `FBR-ROM` org public repos (`SOP-10`).
   - Strip surface domain down to exact raw primitives (`Stage A -> Stage B`): direct RAM/ROM transport, zero-copy DMA streaming, page-cache/checksum framing, and compare directly to `silitok` (`262K` CPU-PLE async DMA), `sililoop` slab paging, and `siliquant` `.slgb`/`.slqw` `pread`/`O_NOFOLLOW` loaders!
4. **`P242d` (`https://github.com/trymirai/uzu/tree/exp/ane`):**
   - Verify `isPrivate == false`, enumerate ALL branches (explicitly diffing **`exp/ane`** vs default branch per `SOP-9`!), open PRs/issues, and `trymirai` public org repos + HF portfolio (`SOP-10`/`SOP-18`).
   - Read actual `exp/ane` source code (Apple Neural Engine MIL/graph compilation, weight layout, quantization formats, SRAM/tile sizing, dispatch latency, KV-cache layout!) and compare directly against `SiliKernels`, `HoloEmit`, `SiliQuant` (`A_16`/`Had.16.3`), and `Foundation-0` (`continuum`, `incentre-lattices`)!

## Mandatory Cross-Pollination (`Moissanite-Labs` + `Foundation-0` + `SOP-16`)
- Save recursive outbound link DAG (`depth 1 -> 2`, cycle-safe) to `$HOME/Projects/expedition/scratch/p242_silicon_link_dag.json`.
- Produce `$HOME/Projects/expedition/scratch/PORTALS_P242_SILICON_MOE.md` with:
  1. Exact provenance, commit SHAs, licenses, branches/PRs, & `N0`/`N1`/`N2` novelty tags (checking against our existing stack so zero `N0` duplicates!).
  2. **Moissanite-Labs Cross-Pollination Matrix:** Concrete, falsifiable exact-operator transfers OR explicit structural obstructions (`Law 5`) into `SiliKernels`, `SiliQuant`, `SiliTok`, `SiliLoop`, `Silqing`, `SiliGemma`, `SiliQwen 2.0`, `HoloSphere`/`HoloEmit`, `OptiFab`.
  3. **`Foundation-0` Cross-Pollination Matrix:** Exact links into `cave-expedition`, `continuum`, `incentre-lattices`, `quotient-lp-bounds`, `point-charges`, `aletheia`, and **`bayt-al-hikma`** (`SOP-16`!).
  4. Top `2–3` ranked falsifiable experiments (`EXP-Q99a..c`, pure-$\mathbb{Q}$ Smith `EV/cost`, explicit kill gates!).
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTALS_P242_SILICON_MOE.md" --safety-scan --include-host-hygiene` -> `PASS (0 leaks)`! (Do NOT edit `frontier_portals.md` or `EXPERIMENTATION_QUEUE.md` simultaneously with `p242-math-eval-scout` to avoid file write races — save cleanly to `scratch/PORTALS_P242_SILICON_MOE.md` and `@coordinator` / Pass 91 will fold both cleanly!)

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (`PORTALS_P242_SILICON_MOE.md` + link DAG paths & SHA-256s, top 3 M-Labs transfers, top 2 Foundation-0 convergences, `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
