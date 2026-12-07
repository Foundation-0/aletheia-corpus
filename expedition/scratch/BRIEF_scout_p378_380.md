# Brief: `scout-p378-380` — Full Aletheia Excavation of Portals 378, 379 & 380 (`LuminaBench`, `arXiv:2611.37942v1`, `oeis-A360949`)

## Mandate
Run full Aletheia Method excavation (`Laws 1–5`, `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`) on three incoming public math/formal-reasoning portals:
- **Portal 378:** `https://github.com/LuminaBench/solved-conjectures/tree/main/solves/fourth-difference-log-convexity`
- **Portal 379:** `https://arxiv.org/html/2611.37942v1`
- **Portal 380:** `https://github.com/kolinhuang0427/open-math-results/tree/main/targets/oeis-A360949`

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md` (or `engineer.md` if `scout.md` absent; check `$HOME/.gemini/config/plugins/aletheia-research/profiles/`).

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`.
- **Public-only, zero CAPTCHA bypass, standalone `gh` commands** (`isPrivate == false` verified before inspecting/referencing any GitHub repo).
- **DO NOT edit shared ledgers (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`) concurrently** (a sibling scout is running in parallel) — instead put ready-to-append ledger blocks at the bottom of your receipt file!

## Exact Excavation Checklist (Per Portal)
1. **Full Primary Extraction & Nested-Link DAG (`SOP-18`):**
   - Extract full text/proofs/code/README/Lean files of all 3 URLs + follow high-signal depth-1→2 outbound links (sibling solved conjectures, linked papers/repos/HF datasets, Lean harnesses, OEIS A360949 definition & history). Save cycle-safe DAG to `$HOME/Projects/expedition/scratch/PORTAL_378_380_DAG.json`.
2. **Full-Branch, Open-PR, Author-Graph & Adversarial Axiom/Vacuity Audit (`SOP-9`, `SOP-10`, `SOP-23`):**
   - `LuminaBench/solved-conjectures`: enumerate ALL branches, open PRs, ALL sibling solves under `solves/`, AND scan `LuminaBench` public GitHub + HF portfolio. Inspect `fourth-difference-log-convexity` proof/code/Lean files for exact mathematical structure, verification harness design, AND any axiom/sorry/vacuity/edge-case catches (`SOP-23`!).
   - `arXiv:2611.37942v1`: extract full HTML/abstract/theorems/methods/benchmarks/linked code & HF repos + author portfolio (`SOP-10`), check exact novelty (`N0/N1/N2`) and direct ties to **`HALO` (`wc-opti`/`wc-spec`)**, **`transverse-interp`**, **`SiliQuant`/`SiliTrain`**, and **`math0`**!
   - `kolinhuang0427/open-math-results`: enumerate ALL branches, open PRs, ALL sibling `targets/`, AND scan `kolinhuang0427` public GitHub + HF portfolio. Inspect `oeis-A360949` proof/Lean/Python scripts for exact mathematical invariants, proving harness/loop design, AND any axiom/sorry/vacuity/edge-case catches (`SOP-23`!).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Historical Interposition (`SOP-16`):**
   - Strip domain nouns to raw mathematical/proof-search primitives and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<title>" --text "<domain-stripped primitives>" --json`
     for EACH of the 3 portals across all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma`!).
   - Log exact-operator transfer OR honest `NO_FORCED_BRIDGE` obstruction per hit (Law 5 — zero vocabulary smuggling!).
4. **Direct `wc-spec` (HALO Post-Training / Lean Proving) + Forward-Unlock (`SOP-22`) + Upstream (`SOP-23`) Synthesis:**
   - Extract concrete proving-harness, verifier-loop, curriculum, or theorem-synthesis operators from Portals 378–380 that directly supercharge **`wc-spec`** (`R_lex` + `OfflineGRPO` + `Riccati K=2` REPL + collaborator `6,000+` Lean theorems!) and check license compatibility!
   - Draft falsifiable experiments (`EXP-P378-*`, `EXP-P379-*`, `EXP-P380-*`) + any high-value `SOP-23` upstream PR/issue opportunities.
5. **Write Receipt, Audit & Clean Handoff (`SOP-17`):**
   - Write full report + ready-to-append `frontier_portals.md` / `EXPERIMENTATION_QUEUE.md` snippet to `$HOME/Projects/expedition/scratch/PORTAL_378_380_REPORT.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTAL_378_380_REPORT.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with top finding + exact `wc-spec`/HALO/research unlock per portal, DAG node/edge counts, and report + DAG paths + SHA-256s, then call `swarm_wait` in the same final turn!
