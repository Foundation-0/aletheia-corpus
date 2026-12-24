You are extracting actionable technical and safety-boundary specifications from the official Claude 5.6 Model Card PDF for pure-mathematics, Lean 4 formal verification, and systems engineering workflows.

## Step 1: Download & Extract Locally
Run shell commands inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56`:
1. Download `https://assets.claude.com/7996e9381a207d0a7254bfc3aa6d8a39cb4f5fa9.pdf` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/claude56_model_card.pdf` and compute its SHA-256 and file size.
2. Extract page-delimited text to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/claude56_model_card.txt` using `pdftotext` (or Python `pypdf`/`pymupdf` if needed, preserving form-feed `\f` page breaks so every citation has an exact 1-indexed PDF page number). Record exact total pages, line count, and character count.

## Step 2: Comprehensive Targeted Mining (Use Python/rg over the Full Extracted Text!)
Do NOT skim or guess. Write a quick Python indexer or `rg -n -i` queries across ALL pages of `claude56_model_card.txt` to locate EVERY section and table covering:
1. **Math Safety Blocks & Capability Restrictions (TOP PRIORITY):**
   - Exactly what types of mathematics, proofs, automated theorem proving, cryptography, number theory, algorithmic/optimization math, AI R&D math, or frontier math activate safety blocks, classifiers, output monitors, or refusals on Claude Opus 5.6 and Sonnet 5.6.
   - Distinguish hard refusal vs classifier intervention vs restricted-tier access vs rate/effort gating.
   - Quote verbatim snippets with exact PDF page numbers (`[p. XX]`).
2. **ML / AI R&D / Bio / Cyber / RSP (ASL) Safeguard Boundaries:**
   - Exact scope of restrictions on machine learning, RL, post-training, architecture design, inference optimization, weights, autonomous AI R&D, biology/CBRN, and cyber/exploit work.
   - Note any mention of differential classifiers, false-positive refusal rates (especially on benign math, formal verification, and systems/compiler code!), or mitigation rules.
3. **Opus 5.6 vs Sonnet 5.6 Capability, Effort & Benchmark Comparison:**
   - Exact model names, release/architecture facts stated in the card, context windows, effort tiers (`low`, `medium`, `high`, `xhigh`, `max`, adaptive thinking), and key benchmark scores (FrontierMath, AIME, HMMT, Putnam/formal proof/Lean if present, SWE-bench, OSWorld, GPQA, coding/systems).
   - Explicitly note any difference between Opus 5.6 and Sonnet 5.6 in safety blocks or capability restrictions.
4. **Operational Traffic-Light Map (Grounded Strictly in Quotes + Page Numbers):**
   - **GREEN (Clearly Safe / Unblocked):** Specific pure-math, Lean 4, systems, compiler, UI domains.
   - **AMBER (False-Positive / Gray-Zone Triggers to Watch):** Exact keywords, phrasing, or subfields that can accidentally trip classifiers even in benign work.
   - **RED (Blocked / Restricted):** Exact math/ML/bio/cyber domains explicitly restricted or gated.

## Step 3: Deliverables (STRICT HYGIENE)
- Use ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`) in both output files! Use standard hyphens `-` or colons `:`.
- Every claim MUST cite an exact `[p. XX]` page number from the downloaded PDF (never extrapolate beyond the document; mark absent topics explicitly as `Not mentioned in document`).
- Write full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/CLAUDE56_MODEL_CARD_EXTRACT.md`
- Write compact executive summary (`<=30` lines, dense, exact quotes + page citations + Green/Amber/Red table): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/SUMMARY_CLAUDE56_MODEL_CARD.md`
