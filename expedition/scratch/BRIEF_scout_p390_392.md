# Brief: `scout-p390-392` — Full Aletheia Excavation of Portals `390–392` (`MinimaLabs/KLM-1.6-Chat`, `arXiv:2602.12266v3`, `InviscidAI/OpenReynolds`)

## Mandate
Run full Aletheia Method excavation (`Laws 1–5`, `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`) on three incoming public portals:
- **Portal 390:** `https://huggingface.co/MinimaLabs/KLM-1.6-Chat`
- **Portal 391:** `https://arxiv.org/html/2602.12266v3`
- **Portal 392:** `https://github.com/InviscidAI/OpenReynolds/`

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`, **READ-ONLY upstream**, **ZERO multi-GB weight downloads** (metadata/`README.md`/`config.json`/code only!), zero CAPTCHA bypass, standalone `gh` commands (`isPrivate == false` verified!).
- **DO NOT edit shared ledgers (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`) concurrently** (2 sibling scouts running in parallel) — put clean ready-to-append ledger blocks at the bottom of your report!
- Clean up any temp dirs under `$HOME/.cache/aletheia-snaps/p390_392/` before exiting!

## Exact Excavation Checklist
1. **Primary Extraction + Nested-Link DAG (`SOP-18`):** Extract full README/config/HTML/code + follow high-signal depth-1→2 outbound links. Save acyclic DAG to `$HOME/Projects/expedition/scratch/PORTAL_390_392_DAG.json`.
2. **Symmetric HF+GitHub, Branch/PR & Author-Graph Scan (`SOP-9`, `SOP-10`, `SOP-18`):**
   - `MinimaLabs/KLM-1.6-Chat`: enumerate BOTH public HF (`models`, `datasets`, `spaces`, `collections`) AND public GitHub repos! Diagnose exact `KLM-1.6` architecture (`config.json`, attention/SSM/linear/quant/compression, param count, license, benchmarks) and compare against **`SiliStack`/`SiliQuant`/`wc-opti` (`FrozenBank`/`AttnRes`)/`transverse-interp`**!
   - `arXiv:2602.12266v3`: full-text methods/theorems/benchmarks/what changed in `v3` + linked code/HF repos + author portfolio (`N0/N1/N2`).
   - `InviscidAI/OpenReynolds`: enumerate ALL branches/PRs/issues, `InviscidAI` public GH+HF portfolio, exact PDE/Navier-Stokes/Reynolds solver/kernel/benchmark architecture, license, and cross-pollination with **`OptiFab`**, **`S102`**, **`incentre-lattices`**, **`wc-opti`** (GPU/Triton/numerical kernels!), and **`Bayt al-Ḥikma` (`SOP-16`)**!
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) + Historical (`SOP-16`) + Forward Unlocks (`SOP-22`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<title>" --text "<domain-stripped primitives>" --json` for EACH portal across ALL 7 pillars.
   - Distinguish genuine exact-operator transfers (and immediate **HALO Big-Run** or permanent research unlocks!) from honest **`NO_FORCED_BRIDGE`** walls!
   - Draft falsifiable `EXP-P390..P392` specs + any verified `SOP-23` upstream opportunities.
4. **Report, Audit & Clean Handoff (`SOP-17`):**
   - Write full report + ready-to-append ledger block to `$HOME/Projects/expedition/scratch/PORTAL_390_392_REPORT.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTAL_390_392_REPORT.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with top finding + exact HALO/research unlock per portal, DAG counts, and report + DAG paths + SHA-256s, then call `swarm_wait` in the same final turn!
