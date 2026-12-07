# Brief: Deep Portal Excavation — PriorLabs/autofit & arXiv:2612.06167v1

**Role:** Foundation Models & Scientific AutoML Excavator (`portal-autofit-6167`)
**Target Portals:**
1. `https://github.com/PriorLabs/autofit`
2. `https://arxiv.org/html/2612.06167v1`

**Output Report:** `$HOME/Projects/expedition/scratch/PORTAL_AUTOFIT_6167_EXCAVATION.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_AUTOFIT_6167.json`

## Objectives (Laws 1-5 + SOP-9/10/16/18/19/22/23)
1. **Full Repo & Paper Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Clone `https://github.com/PriorLabs/autofit` into `/tmp/portal_autofit` (clean up `/tmp` when done). Check `isPrivate==false`, license, branches, open PRs, issues, CI, architecture, dependencies, and `PriorLabs` public GitHub + HF portfolio (`SOP-10`/`18`).
   - Fetch `https://arxiv.org/html/2612.06167v1` (and `/abs/2612.06167` / PDF fallback if needed) into `/tmp/portal_6167/` and parse cleanly via Python script (note whether `2612.06167v1` is the companion paper for `autofit` OR an independent paper — verify from source, zero assumption!).
   - Trace outbound nested links (depth 1->2: HF models/datasets, papers, benchmarks, companion repos). Save link DAG.
2. **A->B Polymerized Analysis (`OWN_TERMS_FIRST` + Law 2b + Law 5):**
   - State exact primitives, algorithms, theoretical claims, empirical benchmarks, failure modes, and hidden assumptions of BOTH `PriorLabs/autofit` and `2612.06167v1` on their own terms first.
   - Audit critically: leakage/overfitting traps, computational bottlenecks, calibration/uncertainty gaps, determinism/reproducibility issues, missing baselines, and `SOP-23` upstream PR opportunities.
   - Cross-check against our **Neo-Lab Acquisition Hunt** (`HUNT_FRONTIER_WALLS.md`, `HUNT_OPERATOR_COMBOS.md`), **DeepMind Scientific Data Curation**, **Aletheia**, **HALO**, **Meta VLM**, **Blackwell `sm_120`**, and **`Foundation-0` exact math**!
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "PriorLabs/autofit + arXiv:2612.06167v1" --text "<domain-stripped primitives>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_AUTOFIT_6167.json"`
   - Separate genuine **exact-operator bridges** from **Law-5 false-bridge rejects**.

## Constraints
- Stay `<240K` context (`<=120L` slices, no raw HTML dumps), zero GPU touch (`K-06`), clean up `/tmp/portal_*` when done.
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/PORTAL_AUTOFIT_6167_EXCAVATION.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, SHA-256, core primitives, top catches/bridges, and Neo-Lab action) + `swarm_wait(since=6269)` in the same turn.
