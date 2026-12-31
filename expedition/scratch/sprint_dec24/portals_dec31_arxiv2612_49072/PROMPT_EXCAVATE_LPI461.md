# Lossless T0 Portal Excavation + SOP-9/10/18/19 Interposition: `https://arxiv.org/html/2612.49072v1`

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_arxiv2612_49072`.
You have full shell/network access (`curl`, `python3`, `gh`, `git`). ZERO CAPTCHA bypass; public pages/repos only.

## Exact Excavation Tasks
1. **Lossless T0 Harvest & Depth 1->2 Link DAG (`SOP-18`):**
   - Fetch `https://arxiv.org/html/2612.49072v1` completely (if HTML is unavailable, fetch `/abs/2612.49072v1` and `/pdf/2612.49072v1` via `pdftotext` so zero content is lost!). Save raw text to `arxiv_2612.49072v1.txt`.
   - Extract exact title, authors, abstract, EVERY key definition, theorem, lemma, algorithm, equation, complexity/precision bound, empirical claim, and ALL outbound links (GitHub, Hugging Face, websites, companion papers).
   - If ANY public GitHub/HF repo is linked, run `SOP-9` (non-main branches + open PRs via `gh api`) and `SOP-10` (author/org public repos `isPrivate==false`), saving the full DAG to `LINK_DAG_LPI461.md`.
2. **Stage A -> Stage B Bare-Operator Extraction (`Law 5`, Own-Terms-First):**
   - Strip all domain/marketing vocabulary to bare mathematical operators, invariants, complexity/precision bounds, and failure modes.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-461 arXiv 2612.49072v1" --text "<concise bare-operator summary>" --json` across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`kernels#103/#114`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`).
   - Also check whether `arXiv:2612.49072v1` has a GENUINE exact-operator convergence (NO forced links!) with either active hybrid swarm:
     - Swarm #12 (`ultra-catalytic-time-sqrt-space-graph-braid` — Cook-Mertz catalytic TreeEval / Williams sqrt-space / catalytic Graph(n,r) register borrowing)
     - Swarm #13 (`ultra-composite-base-digit-sum-and-carry-obstructions` — composite-base digit-sum / modular-carry obstructions)
     If genuine (shared operator/bound/equation), post a <=8-line bare-operator note to that swarm via `vibe-swarm --state-dir [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_boards post --swarm <name> --as coordinator --external --text "..."`.
3. **Executable Sanity Probe & Frontier Targets (`SOP-22`):**
   - If the paper states a crisp finite mathematical, algorithmic, or structural claim/bound testable in exact stdlib `int`/`Fraction` Python in <=60s, write and 3-mode verify `verify_lpi461_probe.py` (zero floats in exact claims, zero bare `assert`s, `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical, `0 B` stderr, `PYCACHE=0`).
   - Write `LPI461_T0_SYNTHESIS.md` and a <=12-line `LPI461_RECEIPT.md` (with exact title, authors, linked repos/PRs, probe SHA-256 & result, top 3 bare-operator convergences or honest `NO_FORCED_LINK` verdicts, and top 3 high-EV `gpt-6.3-astra --thinking ultra` attack targets!).
