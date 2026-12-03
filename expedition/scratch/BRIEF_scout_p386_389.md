# Brief: `scout-p386-389` — Full Aletheia Excavation of Portals `386–389` (`arXiv:2612.03144v1`, `Selenite-Qwen3.8-27B-Facet`, `rhoboat`, `Costs of Embodiment`)

## Mandate
Run full Aletheia Method excavation (`Laws 1–5`, `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`) on four incoming public portals:
- **Portal 386:** `https://arxiv.org/html/2612.03144v1`
- **Portal 387:** `https://huggingface.co/Tsotchke-Corporation/Selenite-Qwen3.8-27B-Facet`
- **Portal 388:** `https://github.com/CassOnMars/rhoboat`
- **Portal 389:** `https://qualiacomputing.com/2024/07/30/costs-of-embodiment/`

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`, **READ-ONLY upstream**, **ZERO multi-GB weight downloads** (metadata/`README.md`/`config.json`/code only!), zero CAPTCHA bypass, standalone `gh` commands (`isPrivate == false` verified!).
- **DO NOT edit shared ledgers (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`) concurrently** (2 sibling scouts running in parallel) — put clean ready-to-append ledger blocks at the bottom of your report!
- Clean up any temp dirs under `$HOME/.cache/aletheia-snaps/p386_389/` before exiting!

## Exact Excavation Checklist
1. **Primary Extraction + Nested-Link DAG (`SOP-18`):** Extract full HTML/README/metadata/code + follow high-signal depth-1→2 outbound links. Save acyclic DAG to `$HOME/Projects/expedition/scratch/PORTAL_386_389_DAG.json`.
2. **Symmetric HF+GitHub, Branch/PR & Author-Graph Scan (`SOP-9`, `SOP-10`, `SOP-18`):**
   - `arXiv:2612.03144v1`: full-text methods/theorems/benchmarks + linked code/HF repos + author portfolio (`N0/N1/N2`).
   - `Tsotchke-Corporation/Selenite-Qwen3.8-27B-Facet`: enumerate BOTH public HF (`models`, `datasets`, `spaces`, `collections`) AND public GitHub repos! Diagnose what **`Facet`** + `Selenite` actually are (architecture/training/LoRA/abliteration/persona/geometry/steering/quant, license, evals) and check direct relevance to **`transverse-interp` (`EXP-TI-SCALE-01`)**, **`wc-spec`**, and **`SiliQuant`**!
   - `CassOnMars/rhoboat`: enumerate ALL branches/PRs/issues, `CassOnMars` public GH+HF portfolio, exact mathematical/systems operator, license, and HALO/research bridge!
   - `Costs of Embodiment` (`qualiacomputing.com`): strip prose/philosophy (Stage A) to exact topological/geometric/energetic/symmetry invariants (Stage B) — enforce **strict Law 5 zero-vocabulary-smuggling** (`NO_FORCED_BRIDGE` wherever purely metaphorical, real operator transfer only where mathematically typed!).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) + Historical (`SOP-16`) + Forward Unlocks (`SOP-22`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<title>" --text "<domain-stripped primitives>" --json` for EACH portal across ALL 7 pillars.
   - Draft falsifiable `EXP-P386..P389` specs + immediate **HALO Big-Run 1/2/3** or **`transverse-interp` paper** unlocks + any verified `SOP-23` upstream opportunities.
4. **Report, Audit & Clean Handoff (`SOP-17`):**
   - Write full report + ready-to-append ledger block to `$HOME/Projects/expedition/scratch/PORTAL_386_389_REPORT.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTAL_386_389_REPORT.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with top finding + exact HALO/research unlock per portal, DAG counts, and report + DAG paths + SHA-256s, then call `swarm_wait` in the same final turn!
