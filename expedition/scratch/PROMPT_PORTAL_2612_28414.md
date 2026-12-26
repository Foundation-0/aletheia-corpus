# Portal 1 Full-Text Excavation & Turn-0 Interposition: arXiv:2612.28414v1

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/`. Create the directory if needed.

## Mission (Aletheia Laws 1-5, SOP-9, SOP-10, SOP-16, SOP-18, SOP-19)
1. **Full-Text Acquisition (Anti-Skim K-11):**
   - Fetch the COMPLETE paper from `https://arxiv.org/html/2612.28414v1` (also check `https://arxiv.org/abs/2612.28414v1`, LaTeX source `https://arxiv.org/e-print/2612.28414v1` or `https://arxiv.org/src/2612.28414v1` if HTML is truncated or has ancillaries). Save raw text/metadata to `raw_paper.txt` / `raw_paper_meta.json`.
   - Read the ENTIRE paper end-to-end: all sections, theorems, lemmas, definitions, exact equations, proofs/sketches, algorithms, experiments, tables, open problems, limitations, and references.
2. **Author Graph & Nested Links (SOP-10 & SOP-18):**
   - Inspect outbound links in the paper (code repos, datasets, companion papers, GitHub/HF profiles of authors; depth 1->2, cycle-safe, public only, 0 CAPTCHA bypass). For any GitHub repo found, enumerate non-main branches and open PRs (`SOP-9`) and scan author public repos (`isPrivate==false`, `SOP-10`). Save link DAG to `link_dag.json`.
3. **Domain-Stripped Operator Extraction (Law 5 Stage A -> B):**
   - Strip domain jargon and extract the bare mathematical/physical/computational operators, obstructions, invariants, and sharpness walls verbatim.
   - Classify the domain honestly (pure math vs physics/bio/materials vs ML/RL — explicitly flag whether `H4` NO-CLAUDE-ON-RL/ML applies to follow-up work!).
4. **Turn-0 Interposition (SOP-16 & SOP-19):**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<paper title>" --text "<stripped operator summary + key equations>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/sop19_interpose.json`
   - Cross-check hits against all 7 Aletheia pillars (`SiliQuant/Weft`, `HoloSphere/SiliKernels/HoloEmit/SiliSense`, `math0/quotient-lp/incentre/point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) AND `Foundation-0/{continuum,gravity,fractals,physics0,math0}` + `Moissanite-Labs` + `aska-physical` (including open PRs via `gh pr list` on relevant repos!).
   - For each genuine hit, state an exact-operator transfer OR an exact obstruction (0 vocabulary smuggling).
5. **High-Leverage Next Strikes:**
   - Propose 2-4 concrete, falsifiable frontier strikes (exact theorem/open problem/sharpness improvement/exact-Q probe/Lean formalization/counterexample/cross-pollination braid) with explicit kill gates and recommended frontier model (`gpt-6.3-astra` for pure math, `claude-fable-5-2` ONLY for non-RL extreme frontier bio/physics/materials, `qwen4-max`/`deepseek-v4-pro` for math/ML).

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/REPORT.md` (full technical report with verbatim equations, theorem inventory, link DAG, SOP-19 transfers/obstructions, and ranked frontier strikes)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/FINDINGS.md` (**strictly <=35 lines**: title, authors, domain + H4 flag, 3-5 verbatim core equations/theorems, top 3 exact-operator convergences, top 2-3 falsifiable frontier strikes + kill gates, and `REPORT.md` path)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/sop19_interpose.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/link_dag.json`

Do NOT push to GitHub or modify external repos. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
