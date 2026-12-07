# Brief: `scout-p375-377` — Full Aletheia Excavation of Portals 375, 376 & 377 (`httpc`, `LookAtMyQuant-Turbo4`, `Matter-1/LeMat-GenBench`)

## Mandate
Run full Aletheia Method excavation (`Laws 1–5`, `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`) on three incoming public portals:
- **Portal 375:** `https://github.com/colony-technology/httpc`
- **Portal 376:** `https://huggingface.co/shinmegamiboson/Qwen3.5-4B-LookAtMyQuant-Turbo4-3.6GB`
- **Portal 377:** `https://www.matterstack.ai/blog/matter-1/matter-1-lemat-genbench.html`

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md` (or `engineer.md` if `scout.md` absent; check `$HOME/.gemini/config/plugins/aletheia-research/profiles/`).

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`. Do NOT download multi-GB model weights! Inspect HF metadata, `README.md`, `config.json`, quant specs, & code via `hf`/API/web only.
- **Public-only, zero CAPTCHA bypass, standalone `gh` commands** (`isPrivate == false` verified before inspecting/referencing any GitHub repo).
- **DO NOT edit shared ledgers (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`) concurrently** (a sibling scout is running in parallel) — instead put ready-to-append ledger blocks at the bottom of your receipt file!

## Exact Excavation Checklist (Per Portal)
1. **Full Primary Extraction & Nested-Link DAG (`SOP-18`):**
   - Extract full text/code/README/metadata of all 3 URLs + follow high-signal depth-1→2 outbound links (papers, linked GitHub repos, HF models/datasets/spaces/collections, benchmarks, blog posts) until value exhausts. Save cycle-safe DAG to `$HOME/Projects/expedition/scratch/PORTAL_375_377_DAG.json`.
2. **Full-Branch, Open-PR & Symmetric Portfolio Scan (`SOP-9`, `SOP-10`, `SOP-18`):**
   - `colony-technology/httpc`: enumerate ALL non-`main` branches, open PRs, issues, AND scan `colony-technology` public GitHub + HF portfolio.
   - `shinmegamiboson`: enumerate BOTH public Hugging Face (`models`, `datasets`, `spaces`, `collections`) AND public GitHub repos! Diagnose the EXACT `LookAtMyQuant` / `Turbo4` quantization math (bitpacking, group size, rotation/Hadamard/TurboQuant, codebook, perplexity/KL, kernel speed, license) and compare directly against **`SiliQuant` / `Weft` / `SiliKernels` / `wc-opti` (`FrozenBank`)** (`N0/N1/N2`)!
   - `Matter-1 / LeMat-GenBench`: extract benchmark metrics, architecture, linked GitHub/HF/arXiv portals, `matterstack` / LeMat org repos + open PRs/branches, and exact mathematical primitives (crystal lattices, Wyckoff symmetries, packing/energy metrics).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Historical Interposition (`SOP-16`):**
   - Strip domain nouns to raw mathematical/systems primitives and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<title>" --text "<domain-stripped primitives>" --json`
     for EACH of the 3 portals (capture top hits across all 7 pillars: `SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma`!).
   - Log exact-operator transfer OR honest `NO_FORCED_BRIDGE` obstruction per hit (Law 5 — zero vocabulary smuggling!).
4. **Hackathon (`HALO` `wc-opti`/`wc-spec`) + Forward-Unlock (`SOP-22`) + Upstream (`SOP-23`) Synthesis:**
   - Identify concrete falsifiable experiments (`EXP-P375-*`, `EXP-P376-*`, `EXP-P377-*`) with exact controls & kill gates, immediate HALO `wc-opti`/`wc-spec` leverage (e.g. does `Turbo4` / `LookAtMyQuant` or `httpc` unlock a real `wc-opti` kernel/data-pipeline win?), and any clean upstream `SOP-23` contribution opportunities.
5. **Write Receipt, Audit & Clean Handoff (`SOP-17`):**
   - Write full report + ready-to-append `frontier_portals.md` / `EXPERIMENTATION_QUEUE.md` snippet to `$HOME/Projects/expedition/scratch/PORTAL_375_377_REPORT.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTAL_375_377_REPORT.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with top finding + exact HALO/research unlock per portal, DAG node/edge counts, and report + DAG paths + SHA-256s, then call `swarm_wait` in the same final turn!
