# Wave-24b Scout (`p259-arxiv-cues-scout`) — Portals `P259c`, `P259d`, `P259f`, `P259g` (CPU-Only)

## Mission & Strict Protocols (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`)
Excavate and cross-pollinate these 4 public portals against ALL **Moissanite-Labs** (`SiliQuant`, `SiliQwen 2.0`, `SiliGemma`, `Silqing`, `SiliSphere`/`HoloSphere`, `SiliKernels`, `SiliTrain`/`Track S200`, `SiliLoop`, `SiliSense`, `OptiFab`) AND **Foundation-0** (`aletheia`, `math0`, `quotient-lp-bounds`, `incentre-lattices`, `fractals`, `point-charges`, `continuum`, `cave-expedition`, `bayt-al-hikma`) pillars:
1. **`P259c`**: `https://arxiv.org/html/2611.33102v2`
2. **`P259d`**: `https://www.sophielwang.com/cues`
3. **`P259f`**: `https://arxiv.org/html/2506.05233v2`
4. **`P259g`**: `https://arxiv.org/html/2502.06785v2`

## HARD RULES
- **CPU-ONLY:** ZERO GPU allocations, ZERO PyTorch/multi-GB weight downloads, ZERO Claude models/CLIs (`HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE`!).
- **Public-Only & Zero Bypass:** Respect any 403/CAPTCHA/auth gate strictly (never bypass; fall back to public arXiv abstract/API if an HTML endpoint fails); verify `isPrivate == false` / `private == false` on EVERY GitHub repo & HF artifact before citing.
- **Do NOT edit** `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`, `VALUE_CAPTURE_LEDGER.json`, or any `track-s*` files.
- **Keep worker context `< 280K`** (bounded `<=120L` slices, compact extraction scripts, zero raw HTML dumps into chat).

## Mandatory Execution Checklist
1. **Recursive Nested-Link Excavation (`SOP-18`):** Fetch each portal's full public paper/post text (`arxiv.org/html/...` or `arxiv.org/abs/...`, `sophielwang.com/cues`), extract ALL outbound links (code repos, GitHub, HF models/datasets/spaces, companion papers, demos, datasets), and follow high-signal nested links (`depth 1 -> 2 -> ...`, cycle-safe) until incremental value is exhausted. Save the full cycle-free link DAG to `$HOME/Projects/expedition/scratch/p259_arxiv_cues_link_dag.json` (`cycle_free=True`, node/edge counts verified).
2. **Full-Branch, Open-PR & Symmetric GH+HF Author-Portfolio Audit (`SOP-9`, `SOP-10`, `SOP-18`):**
   - For EVERY linked GitHub repository and author (`sophielwang` / authors of `2611.33102v2`, `2506.05233v2`, `2502.06785v2`), enumerate **ALL non-default branches** and **ALL open PRs** (`isPrivate == false`), PLUS **BOTH public GitHub AND public Hugging Face (`models`, `datasets`, `spaces`, `collections`)** portfolios! Include an explicit **`SOP-9`/`SOP-10`/`SOP-18` Audit Table** with exact counts!
3. **Turn-0 Domain-Stripped Full-Portfolio Interposition (`SOP-19` & `SOP-16`):**
   - Strip disciplinary jargon to raw mathematical/systems primitives (`Stage A -> Stage B`) and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title ... --text ... --json`
     for each of the 4 portals against `epistemic_rag.sqlite` across ALL 7 pillars + **`Foundation-0/bayt-al-hikma` (`SOP-16` Historical-Corpus Interposition)**!
   - Record concrete **exact-operator transfers** AND explicit **Law-5 dimensional/structural obstructions** (zero vocabulary smuggling!), explicitly mapping cross-links back to `Track S200` (`L_ans` vs `L_MCF` `CS-04` shadow), `Track S201` (`research_dag.py`), `Track S202` (`Exact16`/`Freivalds`/`SECDED`), `Track S203` (`Petersen`/`Had.16.3`), `Track S195..S198` (natural patterns), `SiliQuant`/`HoloSphere`/`SiliLoop`, and `Foundation-0`!
4. **Top 3 Ranked Falsifiable Experiments (`EXP-Q104a..c`, Pure-$\mathbb{Q}$ Smith `EV/cost`):**
   - Compute exact `fractions.Fraction` Smith `EV/cost` priority with explicit GPU vs CPU lane labels, preregistered kill gates, matched nulls, and `N0`/`N1`/`N2` novelty tags.

## Deliverables & Verification
- `$HOME/Projects/expedition/scratch/PORTALS_P259_ARXIV_CUES.md`
- `$HOME/Projects/expedition/scratch/p259_arxiv_cues_link_dag.json`
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` on BOTH deliverables (`0` `unix_home_path` leaks, `0` CRLF, `0` safety findings).
- Finish by posting a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (titles + key findings for all 4 portals, `SOP-9`/`SOP-10` portfolio counts, top 3 `EXP-Q104a..c` Smith scores, `audit-check` PASS, SHA-256s) AND calling `swarm_wait` in the same final turn!
