# Task W17-B: Full Excavation, SOP-19 Interposition, Exact-Q Check & SOP-25 x SOP-27 Peel of `arXiv:2610.25464v2`

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp`; put working files inside `scratch/lpi206_ml_campaign/w17b_arxiv_2610_25464/`.

## Objectives
1. **Fetch & Inspect Full Primary Source (`arXiv:2610.25464v2`):**
   - Download metadata, HTML (`https://arxiv.org/html/2610.25464v2` or `abs/2610.25464v2`), and PDF (`https://arxiv.org/pdf/2610.25464v2`) + `pdftotext` (and check for any linked GitHub repo / Lean / code / Zenodo / v1 vs v2 changelog!).
   - If a GitHub repo is linked, enumerate branches, open PRs (`SOP-9`), and author public repos (`SOP-10`, `isPrivate==false`).
   - Extract verbatim: authors, title, exact main theorems/claims, core mathematical/ML operators, assumptions, and any empirical/formal claims.
2. **Law-5 Stage A -> B (Strip Labels -> Bare Operators) + Turn-0 `SOP-19` Interposition:**
   - Strip all domain labels to bare mathematical/computational primitives.
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` (do NOT pass `--rag-db`) and save output to `scratch/lpi206_ml_campaign/SOP19_W17B_ARXIV_2610_25464.json`.
   - Test **4-Step Bare-Form Transfer** (`bare form -> match -> 1 unchanged check -> pass/fail`) against BOTH our ML interpretability/quantization breakthroughs (`W8-A`..`W16-A`: SwiGLU `Gate`-Switch vs `Value`-Brake, `443x` covariance-aware whitening, `Cathedral5`, `SiliGlimmer`, `h23` directional bridge) AND our pure math pillars (`lsernau/abc-lean`, `lsernau/grh-lean`, `DAZE`, `math0` Schur-Cayley / `Caelis` / Farkas / `Budnitz k=5`).
3. **Independent Verification + Full SOP-25 x SOP-27 Recursive Why-Peeling (`T1-T4`):**
   - Write an independent, zero-bare-assert exact-`fractions.Fraction`/integer (or deterministic numerical) Python check (`3x R4` byte-identical SHA-256!) testing at least one concrete theorem, bound, counterexample, or scaling law from `arXiv:2610.25464v2`!
   - Peel the paper's headline claims, hidden assumptions, and any v1 -> v2 changes through the `T1-T4` false-bedrock sieve (`CERTIFIED_BEDROCK` / `FALSE_BEDROCK_SUSPECT` / `OPEN_BOUNDARY`), and rank the top 2–3 falsifiable next strikes / unlock opportunities (`SOP-22`).

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W17B_ARXIV_2610_25464.md`
2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W17B_ARXIV_2610_25464.md`
3. `scratch/lpi206_ml_campaign/RECEIPT_W17B_ARXIV_2610_25464.md` (strictly `<=20` lines: title/authors, exact core operator, verification SHA-256, ML & Math transfer verdicts, and T4 ledger summary).
