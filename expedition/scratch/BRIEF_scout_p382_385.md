# Brief: `scout-p382-385` — Full Aletheia Excavation of Portals `382–385` (`superhuman`, `arXiv:2611.29832v1`, `arXiv:2611.41696`, `erdos-general-position-pinned-distances`)

## Mandate
Run full Aletheia Method excavation (`Laws 1–5`, `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`) on four incoming public portals:
- **Portal 382:** `https://github.com/google-deepmind/superhuman`
- **Portal 383:** `https://arxiv.org/html/2611.29832v1`
- **Portal 384:** `https://www.alphaxiv.org/abs/2611.41696` (also check `https://arxiv.org/html/2611.41696` / `alphaxiv` MCP if helpful!)
- **Portal 385:** `https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-general-position-pinned-distances`

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`, **READ-ONLY upstream** (`0` comments/PRs/issues on external repos!), zero multi-GB weight downloads, zero CAPTCHA bypass, standalone `gh` commands (`isPrivate == false` verified!).
- **DO NOT edit shared ledgers (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`) concurrently** (2 sibling scouts running in parallel) — put clean ready-to-append ledger blocks at the bottom of your report!
- Clean up any temp clones under `$HOME/.cache/aletheia-snaps/p382_385/` before exiting!

## Exact Excavation Checklist
1. **Primary Extraction + Nested-Link DAG (`SOP-18`):** Extract full README/code/papers/proofs + follow high-signal depth-1→2 outbound links (linked repos, HF models/datasets, sibling solves, companion papers). Save acyclic DAG to `$HOME/Projects/expedition/scratch/PORTAL_382_385_DAG.json`.
2. **Branch/PR, Author-Graph & Adversarial Audit (`SOP-9`, `SOP-10`, `SOP-23`):**
   - `google-deepmind/superhuman`: inspect ALL branches/PRs, code/algorithms, license, linked papers/benchmarks, and exact tie-ins to **`wc-spec` (`OfflineGRPO`/`R_lex`/search/REPL)** and **`wc-opti`**!
   - `2611.29832v1` & `2611.41696`: full-text methods/theorems/benchmarks + linked code/HF repos + author portfolios (`N0/N1/N2`).
   - `1337isnot1337/solved-conjectures` (`erdos-general-position-pinned-distances`): enumerate ALL branches/PRs/sibling `results/`, author GH+HF portfolio, `LICENSE`, AND run an **adversarial Lean/proof/axiom/vacuity check** (`SOP-23` catch check!) + cross-check with **`incentre-lattices` / `point-charges` / `wc-spec`**!
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) + Historical (`SOP-16`) + Forward Unlocks (`SOP-22`):**
   - Strip domain nouns to raw primitives and run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<title>" --text "<primitives>" --json` for EACH portal across ALL 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma`).
   - Distinguish genuine exact-operator transfers (and immediate **HALO Big-Run 1/2/3** augmentations!) from honest **`NO_FORCED_BRIDGE`** walls!
   - Draft falsifiable `EXP-P382..P385` specs + any verified `SOP-23` upstream opportunities.
4. **Report, Audit & Clean Handoff (`SOP-17`):**
   - Write full report + ready-to-append ledger block to `$HOME/Projects/expedition/scratch/PORTAL_382_385_REPORT.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTAL_382_385_REPORT.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with top finding + exact HALO/research unlock per portal, DAG counts, and report + DAG paths + SHA-256s, then call `swarm_wait` in the same final turn!
