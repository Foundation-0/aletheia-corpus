# Lossless T0 Portal Harvest, Author-Graph Excavation (SOP-9/10/18/26) & SOP-19 Interposition (`LPI-455`)

You are a thorough, lossless research scout operating in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_river_ski_eshkol/`

CRITICAL RULES:
- Public URLs ONLY. ZERO CAPTCHA bypass or anti-bot circumvention: if any URL returns a CAPTCHA/403/JS-gate, record the exact HTTP status & headers honestly and move on without retrying bypasses.
- ZERO skimming! Harvest ALL 6 portals (7 URLs) cleanly into `raw_t0/` with SHA-256 receipts, follow depth-1 public outbound links (GitHub repos, arXiv/PDFs, HF model cards/config.json, HN target URL + top comments) per SOP-18!
- Do NOT download multi-GB model weights! For Hugging Face (`riverai-org/River-1-Base`), fetch ONLY metadata/README.md/config.json/tokenizer_config.json/modeling_*.py/file list via HF API (`https://huggingface.co/api/models/riverai-org/River-1-Base` and raw small text/JSON/py files).

## The 6 Portals (7 URLs) to Harvest Exhaustively
1. **HN 51110077:** `https://news.ycombinator.com/item?id=51110077`
   - Use HN Firebase API (`https://hacker-news.firebaseio.com/v0/item/51110077.json`) AND fetch the target article URL + top-level comments (up to top 15 comments) cleanly into `raw_t0/hn_51110077.json` & `raw_t0/hn_target.txt`.
2. **River-1-Base (ML architecture — H4 NON-CLAUDE ONLY!):**
   - `https://river.ai/river-1-base`
   - `https://huggingface.co/riverai-org/River-1-Base`
   - Fetch HF API metadata (`https://huggingface.co/api/models/riverai-org/River-1-Base`), HF org repos (`https://huggingface.co/api/models?author=riverai-org`, datasets, spaces), raw `README.md`, `config.json`, any custom `modeling_*.py` or architecture docs, and `river.ai` page text. Check if there is a GitHub org/repo linked!
3. **Eshkol AI:** `https://eshkol.ai/`
   - Fetch landing page + any linked GitHub repo, docs, papers, or blog posts (depth-1 public links).
4. **sigilante / lean-ski + paper-ski-in-ski (Lean 4 combinatory logic / 3-axis conservation-law cube):**
   - `https://github.com/sigilante/lean-ski` (specifically section `#the-3-axis-conservation-law-cube-non-erasing-weak-bases`, full README, Lean files structure, non-main branches & open PRs via `gh api` per SOP-9!)
   - `https://github.com/sigilante/paper-ski-in-ski` (fetch README, `mss.pdf` -> extract full text with `pdftotext` or Python `pypdf`/`fitz` if installed, or check `.tex` source files in the repo!).
   - **SOP-10 Author-Graph Scan:** Enumerate ALL public repos of `sigilante` (`gh api users/sigilante/repos?per_page=100`, filtering `private==false`) to catch sibling combinatory/Lean/math portals!
5. **Olverian Research:** `https://olverian.com/research/`
   - Fetch research index + depth-1 linked papers/posts/GitHub repos cleanly.
6. **Neuromorphic vs Analog Computing:** `https://riyabisht.com/blog/neuromorphic-computing-or-analog-computing/`
   - Fetch full blog post text + depth-1 key technical references/links + check author's other technical posts/repos if public.

## Mandatory SOP-19 Domain-Stripped Interposition
After harvesting all 6 portals into `raw_t0/`, strip surface labels to raw mathematical/systems primitives for EACH portal and run:
```bash
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<Portal Title>" --text "<bare primitives + exact equations/invariants>" --json
```
Save the 6 JSON interposition outputs to `raw_t0/interpose_<slug>.json`!

## Required Outputs
1. `PORTAL_T0_DOSSIER.md` in the current working directory:
   - Exact inventory table (Portal, URL, HTTP status, raw file path, bytes, SHA-256).
   - For EACH of the 6 portals:
     - Exact factual summary (verbatim equations, model specs/param count/architecture, theorem statements, conservation laws, Lean axiom/sorry status, author-graph hits, non-main branches/open PRs).
     - Stripped bare-operator primitives + top SOP-19 interposition hits across our 7 pillars (`SiliQuant/Weft`, `HoloSphere/SiliKernels/HoloEmit`, `math0/quotient-lp/incentre/point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) with honest Law-4 novelty tag (`N0/N1/N2`) and Law-5 non-smuggling discipline!
     - Recommended next frontier strikes (separating `H4`-clean pure math/Lean vs `H4`-restricted ML/arch/hardware!).
2. Concise `<=30`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_river_ski_eshkol/PORTAL_SCOUT_RECEIPT.md`
   listing all 6 portals' status, key extracted facts/equations/specs, top author-graph & SOP-19 hits, `PYCACHE=0`, and dossier SHA-256!
