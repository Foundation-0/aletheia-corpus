# Brief: Portals `P233a..d` (`Portals 234–237`) — arXiv Preprints, Solved Conjectures & Looped Transformers Excavation

**Role:** Epistemic Portal Scout (`$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md`).
**Model:** `gemini-4-hydrogen-xhigh` ONLY, CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 400 MiB` RAM, `0` PyTorch; DO NOT touch active WIP `$HOME/Projects/expedition/track-s185b-silqing-formb-s2/`!).
**HARD RULE:** NEVER use any Claude CLI/model for RL, inference, or model-architecture analysis (`SOP-11`). Respect public access boundaries (zero CAPTCHA/paywall bypass).

## 1. Target Portals (Excavate ALL 4 Completely!)
1. **`P233a` (`arXiv:2608.22527v2`):** `https://arxiv.org/html/2608.22527v2` (fetch full HTML/abstract/theorems/equations/tables, linked GitHub/HF repos, and key references).
2. **`P233b` (`LuminaBench/solved-conjectures`):** `https://github.com/LuminaBench/solved-conjectures` (verify `isPrivate == false`, enumerate ALL non-`main` branches + open PRs per `SOP-9`, inspect proofs/Lean/code/conjectures, and scan the `LuminaBench` public GitHub + HF portfolios per `SOP-10`/`SOP-18`).
3. **`P233c` (`dlouapre/looped-transformers`):** `https://huggingface.co/spaces/dlouapre/looped-transformers` (inspect Space files/app/README/math/visualizations/linked papers via `hf`/public HTTP, and scan `dlouapre` symmetric public Hugging Face + GitHub portfolios per `SOP-18`). Pay special attention to exact looped-transformer dynamics, fixed points, halting/pondering, period-2 oscillations, attention/KV reuse, and exact-operator transfers to **`Inkling-2-Mini` / `Silqing`** and **`SiliGemma` `0 B`-KV `L25..33` loop**!
4. **`P233d` (`arXiv:2610.02185v1`):** `https://arxiv.org/html/2610.02185v1` (fetch full HTML/abstract/theorems/equations/tables, linked GitHub/HF repos, and key references).

## 2. Mandatory Full Aletheia Protocol (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`)
1. **Recursive Depth-1/2 Link Excavation (`SOP-18`):** Extract outbound links (GitHub repos, HF models/datasets/spaces, companion arXiv papers), follow high-signal depth-1/depth-2 links (cycle-safe, public-only), and save the complete link DAG to `$HOME/Projects/expedition/scratch/p233_math_link_dag.json`.
2. **Turn-0 Domain-Stripped Full-Portfolio Interposition (`SOP-19` / `SOP-16`):**
   - Strip disciplinary nouns to raw mathematical/structural primitives (`Stage A -> Stage B`, Law 5 `OWN_TERMS_FIRST`, zero language smuggling).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json` for EACH of `P233a..d` across ALL 7 pillars: **Quantization/Optimization (`SiliQuant`/`Weft`)**, **Architecture/Silicon (`HoloSphere`/`Silqing`/`SiliGemma`/`SiliQwen`)**, **Pure Math (`math0`/`quotient-lp-bounds`/`incentre-lattices`/`point-charges`)**, **Bio/Connectome (`Track S102`)**, **Physical (`OptiFab`)**, **Verification (`Aletheia`)**, and **Historical Heritage (`Bayt al-Ḥikma` `SOP-16`)**.
   - For every hitting pillar, record either an **exact falsifiable operator transfer** OR an **exact structural/dimensional obstruction** (Law 5).
3. **Forward-Unlock Horizon & `Silqing V2` Upgrade Assessment (`SOP-22` `U-1..U-5`):**
   - Explicitly score whether any finding from `P233a..d` (alone OR composed with `P231a..c` in `$HOME/Projects/expedition/scratch/PORTALS_P231_ULTRAMETRIC_2ADIC_TENSOR.md`) unlocks a concrete, falsifiable **`Silqing V2`** architectural/algorithmic refinement over `Silqing V1` (`Track S185b`), plus unlocks for `SiliGemma`, `SiliQwen`, `SiliSphere`, `math0`, and `aletheia`!
   - Rank top candidate `EXP-Q85*` experiments with explicit Stage-1 kill gates, `N0/N1/N2` novelty baseline, and pure-$\mathbb{Q}$ Smith `EV/cost` priority.

## 3. Outputs, Hygiene & Mandatory Handoff
- Write the full report to `$HOME/Projects/expedition/scratch/PORTALS_P233_MATH_LOOP.md` and link DAG to `$HOME/Projects/expedition/scratch/p233_math_link_dag.json` (STRICTLY ZERO `unix_home_path` leaks — use `$HOME` or relative paths!).
- Verify per-file `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <FILE> --safety-scan` PASS on both output files.
- In your final turn, ALWAYS call `post_message` with a crisp `<= 10`-line `@coordinator [done]` receipt (SHA-256s, top exact-operator transfers, obstructions, and explicit `Silqing V2` YES/NO verdict from `P233a..d`) AND `swarm_wait` in the same turn!
