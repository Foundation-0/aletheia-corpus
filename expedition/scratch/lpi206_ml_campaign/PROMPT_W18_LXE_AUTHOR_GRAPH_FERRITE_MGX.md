# W18-LXE — Full SOP-10 Author-Graph Excavation of `lxe` (Deep Dive: `lxe/ferrite`, `lxe/mgx`, + All Public Repos/Branches/PRs)

## Objective
PI (`LPI-219`) flagged that we excavated `lxe/inference-optimization` without expanding `lxe`'s GitHub author graph (`SOP-10`), specifically noting **`lxe/ferrite`** and **`lxe/mgx`** look particularly useful to our optimization & ML stack.

Perform a **thorough, zero-skim excavation** (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, `SOP-25 × SOP-27`) of `lxe`'s entire public GitHub portfolio with deep technical dives on `lxe/ferrite` and `lxe/mgx`!

## Required Steps
1. **Full `SOP-10` Author-Graph Enumeration (`isPrivate==false`):**
   - Run `gh repo list lxe --limit 200 --json name,isPrivate,description,stargazerCount,forkCount,primaryLanguage,pushedAt,url,defaultBranchRef,isArchived,licenseInfo`.
   - Triage EVERY public repo of `lxe` (save raw JSON to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/lxe_author_graph.json`).
   - Identify ALL high-signal inference/ML/GPU/systems/quantization/kernel/agentic repos in `lxe`'s portfolio (definitely including `lxe/ferrite` and `lxe/mgx`, plus any sibling ML/inference/hardware/kernel repos!).
2. **Full-Branch & Open-PR Excavation (`SOP-9`) + Code Inspection of `lxe/ferrite` and `lxe/mgx` (and any other top `lxe` repos):**
   - Clone `lxe/ferrite` and `lxe/mgx` (and any other top-signal `lxe` ML/systems repos, shallow or full if small) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/lxe/<repo>` (**NEVER `/tmp`**!).
   - Enumerate ALL remote branches (`git branch -r`) and ALL open + recently merged PRs & issues (`gh pr list`, `gh issue list`) on `lxe/ferrite` and `lxe/mgx`.
   - Read the actual source code, READMEs, architecture docs, build scripts, benchmarks, kernels, and licenses of `ferrite` and `mgx` in full (NOT just README skims!).
   - Verify exact claims/invariants/numbers (e.g., exact kernel formulas, quantization formats, memory layouts, scheduling/runtime designs, hardware targets, bottlenecks, bugs, or missing guards).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Exact-Operator Cross-Pollination (`Law 5`):**
   - Strip vocabulary (`Stage A -> B`) to raw mathematical/systems primitives (memory bandwidth, quantization/packing, kernel fusion, scheduling/batching, cache layout, graph/runtime dispatch, etc.).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "lxe author-graph: ferrite and mgx" --text "<domain-stripped operator summary>" --json` and save output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/INTERPOSE_W18_LXE.json`.
   - Map **exact-operator transfers AND obstructions** (`Law 5`, zero vocabulary smuggling!) to our pillars:
     - `Moissanite-Labs` inference/quant/kernels/stack/weft/glimmer/gemma/qwen/inkling,
     - `Moissanite-Labs/interp` (interpretability / activation probing / surgical circuits),
     - `Foundation-0/math0` (exact matmul schemes `1,245/1,245` & Pareto dyadic schemes, covering/packing).
   - Identify BOTH:
     - **(a) Inbound unlocks for our stack:** Concrete ideas/architectures/techniques we can braid into our repos/models/benchmarks (respecting upstream licenses!).
     - **(b) Outbound two-way cross-pollination (`SOP-23`):** Concrete bugs, guards, kernel/quant/math optimizations, or verified results we can contribute back to `lxe/ferrite`, `lxe/mgx`, or `lxe/inference-optimization` (log as `QUEUED_FOR_PI_SIGNOFF` in `cartography/UPSTREAM_PR_QUEUE.md` — **DO NOT** open any 3rd-party PR without PI sign-off!).
4. **Full `SOP-25 × SOP-27` Recursive Why-Peel (`T1–T4`):**
   - Peel the core architectural design choices of `ferrite` and `mgx`: *Why* did `lxe` build them this way? What classical assumptions are they breaking or still carrying? Where are the real hardware/algebraic bedrock bounds vs prototype bottlenecks (`T1–T4`)?
5. **Log `LPI-219` (`SOP-12`, `SOP-7`) + Systemic `SOP-26` Fix:**
   - Append `LPI-219` cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` and add an `ALIVE` entry in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (recording both the `lxe` author-graph excavation AND the `SOP-26` systemic fix for `SOP-10` author-graph enforcement!).
   - Append the `lxe` author-graph + `ferrite` + `mgx` portal entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.

## Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/lxe_author_graph.json`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/INTERPOSE_W18_LXE.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_LXE_FERRITE_MGX.md` (deep technical report on `lxe`'s full portfolio, `ferrite`, `mgx`, exact code/architecture breakdown, inbound unlocks, outbound PR opportunities)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18_LXE_FERRITE_MGX.md` (full recursive Why-Peel + `T1–T4` false-bedrock sieve)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_LXE_FERRITE_MGX.md` (strictly **`<= 18 lines`**: total public `lxe` repos, top sibling repos found, exact architectural summary of `ferrite` & `mgx`, top 3 concrete inbound unlocks, top 3 concrete outbound cross-pollination opportunities, T4 verdicts, and `LPI-219` ledger status!)
