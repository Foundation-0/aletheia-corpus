# Portal 3 Full-Text Excavation & Turn-0 Interposition: hexagonmath.org/2612.02490v1

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/`. Create the directory if needed.

## Mission (Aletheia Laws 1-5, SOP-9, SOP-10, SOP-16, SOP-18, SOP-19)
1. **Full-Text Acquisition (Anti-Skim K-11):**
   - Fetch the COMPLETE document/page from `https://hexagonmath.org/2612.02490v1` (also follow any PDF, TeX source, arXiv mirror, GitHub repo, or companion files linked on the page; if PDF, extract full text cleanly via `pdftotext` or `pypdf`/`pymupdf` in `python3 -I -B`). Save raw text/metadata to `raw_paper.txt` / `raw_paper_meta.json`.
   - Read the ENTIRE paper end-to-end: all sections, definitions, theorems, lemmas, proofs, constructions, constants, open problems, and references.
2. **Author Graph & Nested Links (SOP-10 & SOP-18):**
   - Check what `hexagonmath.org` is (journal/preprint server/archive), inspect outbound links, companion code/Lean repos (enumerate branches & open PRs per `SOP-9`), and scan authors' public GitHub/HF/math repos (`isPrivate==false`, `SOP-10`; depth 1->2, cycle-safe, public only, 0 CAPTCHA bypass). Save to `link_dag.json`.
3. **Domain-Stripped Operator Extraction (Law 5 Stage A -> B):**
   - Strip labels and extract bare mathematical/structural operators, exact constants/inequalities, obstructions, and sharpness walls verbatim.
   - Classify domain honestly (pure math vs physics/bio/materials vs ML/RL — explicitly flag `H4` status).
4. **Turn-0 Interposition (SOP-16 & SOP-19):**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<paper title>" --text "<stripped operator summary + verbatim equations>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/sop19_interpose.json`
   - Cross-check hits against ALL 7 Aletheia pillars AND `Foundation-0/{math0,incentre-lattices,point-charges,continuum,gravity,fractals,physics0,bayt-al-hikma}` + `Moissanite-Labs` + `aska-physical` (check open PRs too per `SOP-9`!).
   - State exact-operator transfer OR exact obstruction for each genuine hit (0 vocabulary smuggling).
5. **High-Leverage Next Strikes:**
   - Propose 2-4 concrete, falsifiable frontier strikes (exact theorem/open problem/sharpening/Lean 4 formalization/counterexample/cross-pollination braid with our existing math0/physics/lattice work) with explicit kill gates and optimal frontier model (`gpt-6.3-astra` for pure math, `claude-fable-5-2` ONLY for non-RL extreme frontier bio/physics/materials, `qwen4-max`/`deepseek-v4-pro`).

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/FINDINGS.md` (**strictly <=35 lines**: title, authors, what hexagonmath.org is, domain + H4 flag, 3-5 verbatim core equations/theorems, top 3 exact-operator convergences, top 2-3 falsifiable frontier strikes + kill gates, and `REPORT.md` path)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/sop19_interpose.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/link_dag.json`

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
