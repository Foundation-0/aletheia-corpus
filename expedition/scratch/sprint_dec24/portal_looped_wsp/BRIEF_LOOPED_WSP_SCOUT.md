# Portal Excavation Brief — `https://github.com/mbzuai-oryx/LoopedWSP` + Author Graph (`LPI-363`)

**STRICT H4 / ZERO LOCAL GPU / ZERO CLAUDE:** This portal concerns Looped Weight-Space Programming (`LoopedWSP`). **ZERO Claude** anywhere. **ZERO local CUDA** (local RTX 3080 is in `[GPU requires reset]`). Do NOT touch `chabi/`. Do NOT open any external GitHub issue/PR yet — excavate, verify, and report concrete contribution candidates first!

## Working & Output Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/`

## Mandatory Tasks (SOP-9, SOP-10, SOP-12, SOP-16, SOP-18, SOP-19, SOP-23)
1. **Full Repo Excavation (`SOP-9`):**
   - Clone or fetch `https://github.com/mbzuai-oryx/LoopedWSP` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/repo/` (shallow or full; check repo size first via `gh api repos/mbzuai-oryx/LoopedWSP` so you don't pull huge binary blobs!).
   - Enumerate ALL branches (non-`main` included!), tags, open & recently closed PRs, open issues, `CONTRIBUTING.md`, license, commit log, and core source files (`README.md`, code, scripts, configs, tests, papers/PDF links).
   - Read the actual implementation and math — do NOT skim README only (`K-11` anti-skim!). Capture exact equations, loop update rules, architecture dims, quantization/precision details, benchmarks, and any edge cases, bugs, vacuity/guard holes, or numerical instabilities!
2. **Nested-Link & Author-Graph Expansion (`SOP-10`, `SOP-18`):**
   - Triage ALL outbound links in `README.md`, code, and papers (arXiv papers, Hugging Face models/datasets/spaces, project pages, sibling repos — public only, zero CAPTCHA bypass). Save the outbound link DAG in `LINK_DAG.md`.
   - Identify the primary author(s) from git commits / paper authors AND scan BOTH:
     (a) `mbzuai-oryx` public repos (`gh repo list mbzuai-oryx --visibility public --limit 50 --json name,description,updatedAt,stargazerCount,url`), AND
     (b) the primary author(s)' personal GitHub public repos (`isPrivate==false`) and public Hugging Face models/datasets/spaces!
   - Highlight the top 3–5 adjacent repos/papers from the author(s) that directly intersect our active pillars (WSP, looped transformers, fixed-point attractors, quantization, sparse/packed kernels, `weft`, `SiliQuant`, `math0`).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`, `SOP-16`):**
   - Strip all domain labels to bare mathematical operators (Stage A -> Stage B) and run:
     `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "mbzuai-oryx/LoopedWSP" --text "<stripped bare-operator summary>" --json`
   - Cross-check exact structural seams against:
     - `Moissanite-Labs/weft` (`#557` BoundedLLG contracting attractor, `#560` causal $\mathbb{H}^3$ Poincaré ball + `M3` depth-distributed / layer-local `O(5)` WY memory injector!)
     - `Moissanite-Labs/kernels` (`#46` packed NVFP4/MXFP8 CPU kernels, `#45` SL(2,C) Spinor-WY, `#41` packed S5 prefix scan)
     - `Moissanite-Labs/quant` (`ML-5` `KH + QC-5 + V` full-layer non-power-of-two gauge, `quant#218` parallel rollback/WY)
     - `Foundation-0/math0` (`quotient-lp`, `LPI-358..362`, exact fixed-point / contraction / commutator theorems)
     - `Foundation-0/bayt-al-hikma` (`SOP-16` historical exact-operator interposition if non-vacuous).
4. **High-Value Contribution Hunt (`SOP-23`):**
   - Identify 2–4 concrete, testable, genuinely useful ways we can contribute back to `mbzuai-oryx/LoopedWSP` (or sibling author repos): e.g., real code/numerical/masking/causality/quantization bugs, exact theoretical bounds or contraction/fixed-point analysis, fast compiled CPU/GPU kernels, missing edge-case tests, or verified convergence benchmarks. Check `LICENSE` and `CONTRIBUTING.md` carefully.
5. **Disk-Backed Ledger Capture (`SOP-12` Zero-Drop):**
   - Append a clean entry for `LPI-363` (`mbzuai-oryx/LoopedWSP` + author-graph + contribution hunt) to:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (with next sequential portal ID!)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`ALIVE`)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (valid single-line JSON object; verify entire file parses cleanly after append!)
6. **Deliverables:**
   - Write full excavation report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/EXCAVATION_REPORT.md` (including exact file:line citations, bare operators, author graph, `portal_ingest_interpose.py` top hits, and ranked contribution candidates).
   - Write compact `FINDINGS.md` (`<= 30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/FINDINGS.md`.
   - Post `<= 8L` (`<= 1,500 B`) `[done]` to the board with `FINDINGS.md` path, SHA-256, portal ID, top author-graph repos, and top contribution targets, then call `swarm_wait`.
