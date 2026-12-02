# Portal 348 Deep Technical Excavation: Google DeepMind Scientific Data Curation, Citation Verification & `google-deepmind/science-skills`

- **Portal ID / Wave:** `Portal 348` (`Wave-38`, excavated `2026-12-01`)
- **Primary Portals:**
  1. Blog post: `https://deepmind.google/blog/scientific-data-curation-citation-verification-with-google-antigravity/` (published `2026-12-01T17:00Z`; Mazumdar, Willmore, Cemgil, Welbl)
  2. Companion GitHub repo: `https://github.com/google-deepmind/science-skills` (`isPrivate == false`, `Apache-2.0` software + `CC-BY-4.0` other materials + `SKILL_LICENSES.md`, `main` @ `370f8f33e5bb27dffe8289ea9bdec436686613ce`, tag `v1.4.0`, `3,593★` / `418` forks)
- **Companion Primary Whitepapers Parsed Full-Text (`0` CAPTCHA bypass, `0` model weights downloaded):**
  1. *Accurate Scientific Dataset Curation with Gemini* (`2026-12-01`, 23 pp., Willmore, Hariz, Tang, Mazumdar, Wong, Kohli et al.)
  2. *Checking Scientific Citations with Antigravity* (`2026-11-30`, 14 pp., Welbl, Cemgil, Mazumdar, Naciri, Kohli)
  3. *Google DeepMind Science Skills for Antigravity: Towards Efficient and Reliable Scientific Workflows* (`2026-05-19`, 25 pp., Applebaum, Kohli, Nowozin, Tunyasuvunakool, Willmore et al.)
- **Law-4 Novelty & Scope Accounting:** **`N0`** (all surveyed mechanisms are public Google DeepMind publications/code; verified via full-text HTML/PDF parsing, live GitHub REST API metadata, and full static/manual inspection of all 40 skills and 65 Python scripts in `google-deepmind/science-skills`).
- **Artifacts:**
  - Link DAG: `$HOME/Projects/expedition/scratch/PORTAL348_DEEPMIND_CURATION_DAG.json` (`23` nodes / `27` edges)
  - SOP-19 Interpose: `$HOME/Projects/expedition/scratch/PORTAL348_DEEPMIND_CURATION_INTERPOSE.json`

---

## 1. Exact Technical Mechanics & Benchmarks

### 1.1 Dataset Curator (`dataset-curator` + Curated Dataset Viewer)

- **Core Problem:** Empirical measurements (kinetic constants, crystal cells, elasticities, gene–trait associations) are trapped across narrative prose, multi-page PDF tables, `.docx`, multi-tab `.xlsx`, and `.cif` archives. Out-of-the-box LLMs make silent schema assumptions, stop after abstracts, skip supplementary files/secondary tabs, and drop rows across PDF page breaks.
- **Pipeline Architecture (Hybrid Scoping + Parallel Subagents + Deterministic Provenance):**
  1. *Collaborative Scoping Dialogue:* Agent asks targeted narrowing questions (cohort, measurements, units, verification depth, budget scale) before execution — prevents silent assumptions and controls spend.
  2. *Explicit JSON Schema Approval:* Field names, data types, normalized units, ontology mappings, and provenance fields are locked before bulk runs.
  3. *Programmatic Retrieval & Decomposition:* Queries PubMed, Europe PMC, OpenAlex, and arXiv via rate-limited `paper-finder` scripts; a companion `paper-processing` skill deterministically parses PDFs, XMLs, DOCX, XLSX, and CSV into LLM-readable text and table manifests before extraction.
  4. *Bounded Subagent Waves:* Orchestrator writes approved schema + domain rules to disk and fans out bounded parallel subagent waves (1 paper or small batch per isolated context window), writing per-paper JSON outputs for deterministic merging.
  5. *Deterministic Provenance & Interactive Sidecar (`Curated Dataset Viewer`):* Every record pairs normalized values with exact verbatim source quotes checked deterministically against local source files to recover page, row, and bounding-box coordinates (click cell → jump to highlighted PDF/spreadsheet region; warns on unrecovered provenance). Full bounding-box provenance auto-runs on small interactive queries (`<=10` docs and `<=100` pages); larger batches default to page-level provenance with opt-in full verification to bound output tokens.
- **12-Benchmark Evaluation Suite (No LLM Auto-Raters — Programmatic 1-to-1 Field Matching F1):**
  - **Coverage:** `1,036` open-access papers, `56,714` ground-truth rows across 12 manually curated benchmarks (DeNovoDB 19p/32,602r, Enzyme Kinetics 142p/1,155r, Plant NLR 39p/52r, Forest Carbon 44p/440r, Water Demand Elasticity 32p/148r, Labor Skill Substitution 29p/383r, MeOx Nanoparticles 12p/156r, Ionic Liquids 49p/1,331r, Crystallography COD 200p/706r, Superconductor $T_c$ 70p/143r, NASA Exoplanet 200p/10,312r, ERA Agriculture 200p/9,286r; >200-paper corpora capped at 200).
  - **Multi-Paper Batch Accuracy & Cost (Dec 1, 2026 public API list pricing, high thinking):**

| Model & Harness (Pinned Version) | Batch F1 (No Skill / With Skill) | Tokens / Paper | Cost / Paper (USD) | Single vs Batch Gap |
|---|---|---|---|---|
| Gemini 3.5 Flash (`Antigravity SDK v0.1.20`) | `0.12–0.13` | — | — | `>40%` |
| Gemini 3.8 Flash / 4 Hydrogen (`v0.1.20`) | `0.44` | `0.64M–0.69M` (3.8F) | `$0.06–$0.16` | `~20%` |
| Gemini 4 Argon (`v0.1.20`) | `0.62` / `0.57` | — | `$0.42–$0.66` | `<=10%` |
| **Gemini 4 Neon (`v0.1.20`)** | `0.61*` / **`0.63`** | **`0.34M–0.63M`** | **`$0.22–$0.38`** | `<=10%` |
| **Gemini 4 Carbon (`v0.1.20`)** | **`0.65`** | `1.31M–1.65M` | `$1.05–$1.19` | `<=5%` |
| Claude Fable 5.2 (`Claude Code v2.1.296`) | **`0.65–0.68`** | `0.86M–1.00M` | `$1.30–$1.71` | `<=5%` |
| GPT-6.2 Astra (`Codex v0.154.0`) | `0.59*–0.60` | `0.19M–0.39M` | `$0.34–$0.71` | `<=5%` |

  - `*` **Safety-Refusal Finding:** Without the curator skill, Gemini 4 Neon refused `Plant NLR` and GPT-6.2 Astra refused `Ionic Liquids` (`N=11`); structured task framing in the skill eliminated both false safety refusals (recovering `0.82` and `0.61` F1 respectively).
  - **Bambara Groundnut (*Vigna subterranea*) Held-Out Case Study (SUSL, Sri Lanka):** 4 agricultural specialists double-curated 6 legume-genetics papers (`382` curator-hours). Direct human-to-human inter-curator agreement (`Human R1 vs R2`) was `0.66` P / `0.66` R / **`0.60` F1**; agents achieved **`0.80–0.91` recall** and **`0.66–0.78` precision** (catching 25/25 candidate-gene table rows vs 10/25 manually, while over-including non-causal positional genes in QTL windows). End-to-end `/goal` workflow scanned `245` fielded (`706` sweep) papers → `8` OA primary PMC studies → `902` verified genetic association records / `299` unique genes → `33` prioritized candidates → `31` syntenic *V. subterranea* orthologs.
  - **Appendix B High-Signal Schema Invariants:** (1) programmatic forward-filling of grouped multi-row QTL/GWAS parent columns onto continuation rows; (2) co-locating QTL, peak marker, and candidate gene on one row (unrolling comma-separated traits); (3) stripping table subheaders so dividers are never emitted as IDs; (4) banning generic assay labels (`gene_expression`, `RNA-seq`) as `Trait Name`; (5) excluding unlinked genome-wide gene-family inventories and non-genetic summary tables.

### 1.2 Citation Checker (`citation-checker` + Citation Check Viewer)

- **Five-Stage Hybrid Deterministic + LLM Architecture (Disk-Persisted JSON Boundaries):**
  1. *Stage 1 — Input Parsing & Parallel Claim Extraction (`extraction.json`):* Accepts PDF or raw Markdown/text (raw text avoids typographic ligature corruption). For PDFs, recovers **embedded PDF hyperlink annotations** (DOI, arXiv, ADS URIs) as compact inline Markdown links (critical for title-less astronomy citations) and strips running headers/draft line numbers/ORCID blocks. Parallel LLM slices parse bibliography (`ref-1..ref-k` with `resource_type`) and body text, joined deterministically by line-number anchors. Claims are distilled as **concise free-text statements** (not fragile raw spans) tagged with two booleans — **`unambiguously_attributed`** (isolating citing-author framing/commentary from assertions strictly attributed to the cited work) and **`directly_verifiable`** — plus **`general_context`** (acronyms/task setup strictly for disambiguation, never evidentiary support).
  2. *Stage 2 — Cascading Reference Existence & Metadata Verification (`verification.json`):* Concurrent CrossRef + OpenAlex lookup cascade (`exact DOI` → `normalized title` → `title+author` → `venue/volume/page` → `prefix autocomplete`). Programmatic 6-field comparison (`title`, `authors`, `year`, `journal`, `pages`, `doi` ∈ `{yes, partial, no, n/a}`). **Diff-restricted LLM re-evaluation** inspects *only* mismatched fields to tolerate initialized names, venue acronyms (`NeurIPS` vs proceedings title), and ±1 yr preprint→proceedings shifts. Unresolved (`MAJOR_INCONSISTENCY`) or non-paper (`SKIPPED`: software/dataset/blog) entries fall back to agentic web search that verifies **title keywords AND first-author surname appear in the retrieved document** (blocking false positives from 3rd-party papers that merely cite the target).
  3. *Stage 3 — Entailment Gate, Cited-Paper Retrieval & Hierarchical Indexing:* Automatically bypasses Stages 3–4 if 0 checkable claims (e.g., standalone bibliography). Downloads full text *only* for `CORRECT`/`MINOR_INCONSISTENCY` papers carrying `>=1` unambiguously attributed & directly verifiable claim via OpenAlex OA, arXiv, PMC, publisher PDFs, or verified web PDFs (`fulltext_source`, `fulltext_url`). Converts PDF → Markdown → **cached hierarchical tree** (`title, abstract, sections → paragraphs → sentences`, omitting the cited paper's own bibliography) with **1-based patent-style integer coordinates `[section, paragraph, sentence]`**.
  4. *Stage 4 — Sentence-Tagged NLI Verification (`fact_check.json`):* Evaluates checkable claims per cited paper in small batches with **independent per-claim judgment**. Decomposes each claim into constituent assertions: strict conjunction — if *any* non-trivial assertion is unsupported/contradicted/partial → `INCONCLUSIVE`; all entailed → `SUPPORTED`; inaccessible PDF → `NO_FULLTEXT`. **Anti-Quote-Fabrication Invariant:** The model emits **only integer coordinate tags `[section, paragraph, sentence]`** (or `[section, paragraph]`) + rationale; exact verbatim evidence quotes are resolved **deterministically** from the indexed document tree.
  5. *Stage 5 — Deterministic Schema Validation & Interactive Viewer:* Validates cross-field invariants across `extraction.json`, `verification.json`, and `fact_check.json`; renders dual-PDF synchronized highlighting in `citation-check-viewer` with drag-and-drop incremental local PDF addition for `NO_FULLTEXT` items (reusing cached audit state).
- **Benchmarks & Honest Audit Note (Law-4 Discrepancy Caught):**
  - *Reference Existence (`969` refs = `74` problematic + `895` valid across `17` papers, 8 GPTZero-flagged + 9 controls; 5 runs with Gemini 4 Argon):* **`90.2% (±0.7%)` precision, `70.1% (±1.8%)` recall, `78.9% (±1.0%)` F1**.
    - **Law-4 Discrepancy Noted:** The Dec 1 blog states "9 published **ICLR 2026** controls" and links `gptzero.me/news/iclr-2026`, whereas `citation_checking.pdf` p. 7 explicitly states "17 **ICLR 2025** papers (accessible via OpenReview)". Also, ground-truth labeling accepted dual-algorithmic `exists` consensus without human review (~250 disagreements / both-not-exist routed to human annotation).
  - *Attributed Claim Identification (ACI; `200` OA contexts across 26 OpenAlex fields, `402` points = `265` unambiguous + `137` ambiguous; scored via their own NLI model):* Gemini 3.8 Flash `70.6% P / 81.6% R / 90.4% groundedness`; Gemini 4 Carbon **`74.1% P / 90.8% R / 89.1% groundedness`**.
  - *Attributed Claim Verification (ACV; `200` examples across 26 fields; `50` double-blind → **`85%` inter-rater agreement**):* Gemini 3.8 Flash `96.0% P / 72.3% R / 82.5% F1`; Gemini 4 Carbon **`95.1% P / 76.2% R / 84.6% F1 / 86.0% accuracy`** (at inter-rater saturation).
- **Explicit Limitations:** No intrinsic source quality/peer-review check, no cross-paper synthesis or contradiction resolution across multiple studies, no temporal obsolescence tracking, paywall blind spot, discipline disparity, and unsaturated ACI (models still leak citing-author framing or blend citing-paper methods into cited claims).

### 1.3 Paper Finder, Deep Review (`arXiv:2606.28277`), & Antigravity Teamwork

- **Paper Finder:** Script-first open-access retrieval cascade (DOIs, PMIDs, PMCIDs, arXiv IDs, titles) invoking agents only on fallback; configures optional polite-pool credentials (OpenAlex keys, Unpaywall/NCBI emails); **explicitly refuses paywalled/login-gated content** and notifies the user.
- **Document Review / Google Deep Review (`arXiv:2606.28277`, Jayaram et al., June 2026; blog Oct 14, 2026):** Deployed across `16,000+` submissions at STOC, ICML, NeurIPS, and ICLR; implemented inside Antigravity Teamwork (`Aug 27, 2026`). Partitions PDF/LaTeX manuscripts into logical sections, dispatches parallel multi-angle critique agents, and **spot-checks reported issues directly against source pages** before synthesizing a prioritized report.

---

## 2. Companion Repository Audit: `google-deepmind/science-skills` & `doug/polite-http`

### 2.1 Repository Metadata, Governance & Branch/PR Audit (`SOP-9` / `SOP-10`)

- **Target:** `https://github.com/google-deepmind/science-skills` (`isPrivate: false`, verified via `gh api`).
- **License (3-Layer Model):** `Apache-2.0` (all software/scripts) + `CC-BY-4.0` (other materials) + `SKILL_LICENSES.md` (third-party scientific database ToS disclaimer table).
- **Version & Branches (`SOP-9`):** Default branch `main` @ `370f8f33e5bb27dffe8289ea9bdec436686613ce` (tag `v1.4.0`, `pushed_at: 2026-11-10T18:46:47Z`; `12` tags `v1.0.0..v1.4.0`; **`0` non-`main` branches**).
- **PRs & Contribution Policy:** `GET /pulls` returns **`HTTP 404`** (pull requests disabled at repo level). `CONTRIBUTING.md` explicitly states external PRs/code contributions are not accepted and directs contributors to **open GitHub issues** for API breakages, script bugs, or doc drift.
- **Open Issues (`3`):** `#13` (`search_arxiv.py` emits `N` concatenated JSON docs), `#15` (`clinvar_api.py` returns Gene `SequenceLocation` instead of `SimpleAllele` VCF coords + `SKILL.md` drift), `#16` (`gnomad_database` & `alphagenome_single_variant_analysis`: `os.makedirs(os.path.dirname(output_path))` crashes on relative filenames).
- **Release Sync Note:** The Dec 1, 2026 Scientific Literature plugin (`dataset-curator`, `citation-checker`, `paper-finder`) is distributed via the Antigravity Customizations Marketplace and has **not** yet been pushed to `google-deepmind/science-skills` (`HEAD` remains `v1.4.0` from Nov 10, 2026).
- **Directory Inventory:** `240` files, **`40` skills** (`SKILL.md`), **`65` Python scripts**, `0` `.sh` scripts, `3` `pyproject.toml` files (the 3 AlphaGenome skills), `33` per-skill `references/citation.bib` files:
  - *Literature (`5` skills):* `literature_search_arxiv` (3 scripts), `literature_search_biorxiv` (2 scripts), `literature_search_europepmc` (1 script), `literature_search_openalex` (1 script + 10 refs), `pubmed_database` (1 script + 9 refs incl. `citation-matching.md` `ecitmatch` fallback cascade).
  - *Meta / Workflow / Hygiene (`3` skills):* `workflow_skill_creator` (`SKILL.md` + `references/cli_script_template.py`), `credentials`, `uv`.
  - *Historical Epigraphy (`1` skill):* `predictingthepast` (wraps `google-deepmind/predictingthepast` Aeneas Latin / Ithaca Ancient Greek restoration, dating, attribution, parallel retrieval).
  - *Bio / Genomics / Structural / Chem / Clinical (`31` skills):* AlphaFold DB, AlphaGenome (3 skills), ChEMBL, ClinicalTrials, ClinVar, dbSNP, EMBL-EBI OLS, ENCODE cCREs, Ensembl, Foldseek, gnomAD, GTEx, Human Protein Atlas, InterPro, JASPAR, NCBI sequence fetch, openFDA, OpenTargets, PDB, protein MSA, MMseqs2/BLAST similarity, PubChem, PyMOL, QuickGO, Reactome, STRING, UCSC conservation/TFBS, UniBind, UniProt.

### 2.2 Companion Whitepaper Benchmarks (`science_skills.pdf`, May 19, 2026)

- **Three-Tier Skill Quality Testing Framework:** (1) *Unit tests* (per-flag/per-script checks), (2) *Workflow tests* (multi-turn sequential checkpoints verifying cross-skill orchestration), (3) *Capability tests* (`67` skill-independent expert-validated tasks).
- **Internal Capability (`n=67`):** `Gemini 3 Flash` jumps from **`49%` (`33/67`, `13,952` tok)** without skills to **`93%` (`62/67`, `6,827` tok — `2.04×` token reduction)** with skills, surpassing **`Gemini 3.1 Pro` without skills (`67%`, `45/67`, `5,828` tok)**! `Gemini 3.1 Pro` with skills reaches `91%` (`61/67`, `3,588` tok, `1.62×` reduction).
- **External Benchmark (`BioReason`, Gemini 3 Flash):** `VEP-Coding` (`n=1,233`): `41.4% → 60.9%`; `VEP-Non-SNV` (`n=873`): `46.6% → 81.6%`.

### 2.3 Key Engineering Primitives in `science-skills` & `doug/polite-http`

1. **`doug/polite-http` (`Apache-2.0`, `isPrivate == false`, `main` `11a8e3e7f478...`, PyPI `v0.1.4`):** Dependency-free stdlib HTTP client authored by GDM co-author Doug Fritz; enforces **cross-process per-host rate limiting via shared file locks** (`fcntl` on POSIX, `msvcrt` on Windows), automatic retries on 429/5xx/network errors, `Retry-After`, and `X-Throttling-Control` proactive backpressure. *Nuance caught in `openalex_cli.py` L143–144:* `polite-http` retries HTTP 429 blindly without inspecting response bodies, so OpenAlex wraps it at `retries=1` to distinguish quota exhaustion (`Plan upgrade required`) from transient throttling.
2. **Safe Credentials Protocol (`skills/credentials/SKILL.md`):** Verifies secret presence via `grep -sq "^CREDENTIAL_NAME=" "$HOME/.env"` (never prints/reads `.env` into agent context) and prompts via `read -s` terminal one-liner so keys never enter chat transcripts.
3. **Anti-Silent-Truncation CLI Discipline (`workflow_skill_creator/SKILL.md` Rule 3–4):** Requires explicit `--limit` (no silent default caps), mandates `--output <file>` with concise stdout status messages, and enforces `resolve` before `filter` (never filter by raw name strings in OpenAlex).
4. **License & Citation Hygiene:** First-run `.licenses/<skill>_LICENSE.txt` user-notification sentinel + per-skill `references/citation.bib` + `SKILL_LICENSES.md`.
5. **PubMed `ecitmatch` Fuzzy Citation-Matching Cascade (`references/citation-matching.md`):** Pipe-delimited field priority (`journal+author+year` or `journal+volume+first_page`), explicit field-stripping retry when noisy fields cause misses, silent-drop detection via tracking `key`, and 4-step fallback (`ecitmatch` → fielded PubMed search → title search → DOI bypass).
6. **Adjacent `google-deepmind` Public Repos (`SOP-10`, all `isPrivate == false`, `Apache-2.0`):** `robotics-antigravity-plugin` (`484★`, sibling Antigravity plugin), `predictingthepast` (`222★`, Aeneas/Ithaca), `datadiver` (`1★`, pushed `2026-12-01`, AST/Halstead code complexity + JAX behavioral fitting + NaN-safe JSON), `habitats` (`2★`, pushed `2026-12-01`, open-ended reward evolution with Planner/Mutator + cross-fitness niche selection). Symmetric Hugging Face check (`datasets?author=google-deepmind`) returned `0` public datasets.

---

## 3. Direct Comparison & Concrete Transferable Upgrades to Aletheia + Antigravity + CRE

### 3.1 Immediate License-Respecting Upgrades (`Apache-2.0` / Clean-Room Patterns)

1. **Upgrade to `M4` (`aletheia-steelman-lens`) & `aletheia.claim_witness` (`P_CTW`):**
   - Fold Citation Checker's **binary attribution decomposition** (`unambiguously_attributed` vs citing-author `framing_commentary`) plus a strictly **non-evidentiary `general_context` slot** into `M4`'s claim/obstruction/scope-inflation schema. This directly separates real source claims from editorial scope inflation before scoring.
   - Adopt **deterministic integer coordinate pointers `[section, paragraph, sentence]`** (replacing free-form excerpt generation) inside `aletheia.claim_witness` (`$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/claim_witness.py`) so prose-to-artifact and prior-art citations cannot suffer subtle paraphrase drift or fabricated spans.
2. **Upgrade to `M2` (`aletheia-vacuity-radar`):**
   - Adopt Citation Checker's explicit **3-way entailment-gate abstention (`SUPPORTED` / `INCONCLUSIVE` / `NO_FULLTEXT`)** paired with Dataset Curator's **programmatic exact-match field F1 evaluation (zero LLM auto-raters)** and **structured task-framing refusal guard** (preventing benign scientific inputs from tripping false-positive abstention/refusal).
3. **Upgrade to `M3` (`aletheia-operator-fingerprint`):**
   - Complement `M3`'s verified anti-Law-5 smuggling detector (`hard AUROC 0.9693`) with Dataset Curator's Appendix B **structural data-hygiene invariants** (parent-row forward-filling, header/divider stripping, banning generic assay/domain wrapper labels as canonical primitives) when fingerprinting claims extracted from multi-row tables and cross-domain appendices.
4. **Upgrade to `aletheia-research` Plugin (`AGENTS.md`, `SKILL.md`, `aletheia-hygiene-v1` / `hygiene_core.py`) & Law-4 Prior-Art Checks:**
   - **Zero-Leak Credential Check:** Adopt `credentials/SKILL.md`'s `grep -sq "^VAR=" "$HOME/.env"` + `read -s` protocol inside `aletheia-hygiene-v1` / `hygiene_core.py` for any API-backed scout.
   - **Cross-Process File-Lock Rate Limiter:** Adopt `doug/polite-http` (`Apache-2.0`) — wrapped with `openalex_cli.py`'s **429 response-body discriminator** — for multi-worker `SOP-18` web/arXiv/OpenAlex/CrossRef scouts so parallel Antigravity subagents share one POSIX `fcntl` rate-limit lock per host.
   - **Mandatory Explicit `--limit` & Primary-Source Landing-Page Guard:** Enforce explicit `--limit` flags on all Aletheia scout CLIs (eliminating silent truncation) and enforce Citation Checker's **title-keyword + first-author-surname landing-page verification** during Law-4 `N0`/`N1`/`N2` prior-art sweeps (blocking citation-only false hits!). Also adopt embedded PDF hyperlink URI extraction when parsing PDF portals.
   - **Three-Tier Skill Regression Testing:** Extend `agy plugin validate --strict` + `aletheia diagnose` with GDM's Unit / Multi-Turn Workflow Checkpoint / Capability benchmark stratification for our Antigravity plugin skills, plus first-run `.licenses/` compliance sentinels and per-skill `citation.bib`.
5. **`SOP-16` `Bayt al-Ḥikma` Historical-Corpus Interposition (`Track S89` / `Foundation-0/bayt-al-hikma`):**
   - `google-deepmind/science-skills/skills/predictingthepast` (`google-deepmind/predictingthepast`, Apache-2.0) implements character-level lacuna restoration (`?` fixed-length, `#` unknown-length, `-` undamaged gap), chronological/geographic attribution, and parallel-inscription retrieval for Ancient Greek & Latin epigraphy (Ithaca/Aeneas).
   - **Transferable Operator Template:** Its **4-task decomposition + explicit gap-markup grammar + top-k parallel retrieval + non-hallucination rule ("never override model output with web search")** transfers cleanly as a schema/benchmark design for damaged classical Arabic/Persian/Latin mathematical manuscripts in `$HOME/hf-datasets/islamic-scientific-heritage-text/` (`Track S89`), paired with Citation Checker's `[section, paragraph, sentence]` coordinate indexing for manuscript folio/line provenance.
   - **Honest Law-5 Obstruction:** Zero weight or direct vocabulary transfer — Aeneas/Ithaca are trained exclusively on stone epigraphy (Latin/Ancient Greek) with short `<750`-char windows, incompatible with cursive Arabic/Persian calligraphic ligatures, diacritics, mathematical diagrams, and multi-folio codices.
6. **Continuous Recursive Evolution (CRE) Local Membranes (`EXP-Q122` / `Track S254`):**
   - DeepMind's Literature plugins rely on **cloud frontier LLMs (`$0.22–$1.71/paper`) + human-in-the-loop visual sidecars**, with **no formal kernel proofs, no mutation testing, and single-vendor Gemini self-evaluation** (e.g., ACI scored by their own NLI verifier).
   - Our CRE architecture (`Tier-0` symbolic invariants never neural + `Tier-1/2` CPU-only `<1 MiB`–`23M` micro-models `M1..M6` + `SOP-11` non-Gemini blind multi-architecture council) is **strictly complementary**: we can use GDM's **deterministic provenance/coordinate-indexing & hybrid script-first extraction** as the front-end literature intake membrane feeding `M2`/`M3`/`M4` and `Tier-0` `P_CTW` + Lean `4.36.0` verification at `0` GPU cost!

### 3.2 Honest Law-5 Transfer vs Structural Difference & Obstruction Table

| Mechanism / Primitive | Portal 348 (GDM Literature & `science-skills`) | Aletheia + Antigravity + CRE Equivalent | Law-5 Verdict & Concrete Action |
|---|---|---|---|
| **Anti-quote-fabrication coordinate pointers** | Integer `[section, paragraph, sentence]` tags → deterministic quote lookup | `aletheia.claim_witness` (`P_CTW`) prose-to-artifact exact $\mathbb{Z}/\mathbb{Q}$ binding | **EXACT TRANSFER (Adopt immediately):** Add hierarchical sentence/line coordinate resolver to `P_CTW` and `M4` evidence bundles. |
| **Attribution vs framing split** | `unambiguously_attributed` + `directly_verifiable` + non-evidentiary `general_context` | `M4` `aletheia-steelman-lens` (friction vs obstruction vs scope inflation) | **EXACT TRANSFER (Adopt immediately):** Add explicit 2-flag attribution split + non-evidentiary context slot to `M4` schema. |
| **Multi-DB citation provenance cascade** | CrossRef + OpenAlex → 6-field diff → diff-only LLM → title+author landing-page check | Law-4 full-text prior-art verification (`N0`/`N1`/`N2`) | **EXACT TRANSFER (Adopt immediately):** Wire into Law-4 prior-art scout; blocks citation-only false positives and silent bib hallucinations. |
| **Cross-process file-lock rate limiter + safe `.env`** | `doug/polite-http` (`fcntl`/`msvcrt`) + `credentials` (`grep -sq` + `read -s`) | `host_resource_guard.py` (`flock` RAM/GPU) + `hygiene_core.py` | **EXACT TRANSFER (Adopt immediately):** Reuse `Apache-2.0` `polite-http` pattern (with 429 body check) + `credentials` check for all scouts. |
| **Required `--limit` & disk-backed `--output`** | `workflow_skill_creator` Rules 3–4 | `SOP-17` External-File-InPlace & `SOP-20` `<40 KiB` stdout | **CONVERGENT (Harden):** Enforce explicit required `--limit` on Aletheia retrieval CLIs to prevent silent cap illusions. |
| **Multi-row table forward-filling & schema lock** | `dataset-curator` collaborative JSON schema + Appendix B forward-fill/exclusion rules | Manual portal extraction & `SOP-18` JSON DAGs | **EXACT TRANSFER (Adopt for tabular portals):** Add deterministic parent-row forward-fill and divider stripping when ingesting benchmark tables. |
| **Ancient text restoration (`predictingthepast`)** | Aeneas (Latin) / Ithaca (Greek) `<750`-char epigraphy models | `SOP-16` `Bayt al-Ḥikma` (`Track S89` Arabic/Persian scientific heritage) | **PARTIAL TEMPLATE / LAW-5 OBSTRUCTION:** Transfer 4-task gap-markup & parallel-retrieval schema ONLY; hard linguistic/script/codex obstruction bars model reuse. |
| **Formal mathematical & code truth** | Natural-language NLI (`86%` acc, inter-rater saturated); **no proof kernel, no mutation testing** | **Aletheia strictly stronger:** Lean `4.36.0` `#print axioms` (`Init.*` only), exact $\mathbb{Z}/\mathbb{Q}$ oracles, `3x -I` parity, `aletheia mutate` (R5), Zone-B strict I/O | **STRUCTURAL ADVANTAGE (Keep Tier-0):** Never downgrade formal/exact verification to NLI; use NLI strictly for natural-language literature triage. |
| **Independent adversarial verification** | Single-vendor Gemini evaluation (ACI graded by own NLI; dual-algorithmic auto-accept on Existence GT) | **Aletheia strictly stronger:** `SOP-11` blind multi-architecture external council (8 CLIs / 13+ families, 0 self-verification alone) | **STRUCTURAL ADVANTAGE (Keep SOP-11):** Enforce non-Gemini external council review whenever evaluating any Aletheia literature-audit module. |
| **Compute & cost envelope** | Cloud frontier LLM (`$0.22–$1.71/paper`, `0.34M–1.65M` tok/paper) | **Aletheia CRE strictly leaner on local ops:** CPU-only `M1..M6` (`86 KiB`–`23M`, `<2 ms`), `0` GPU contention | **COMPLEMENTARY:** Use deterministic scripts + local `M2`/`M3`/`M4` to pre-filter before any frontier-LLM NLI call. |

---

## 4. `SOP-23` Reciprocal Upstream Contribution Candidates (`google-deepmind/science-skills`)

Per `CONTRIBUTING.md`, `google-deepmind/science-skills` (`isPrivate == false`, `Apache-2.0`) **does not accept external PRs** and explicitly requests **GitHub Issues** for script bugs, API breakages, and doc drift. Auditing all `65` Python scripts and `40` `SKILL.md` files identified **6 verified, distinct defects** beyond existing open issues (`#13`, `#15`, `#16`):

1. **Tarball Symlink/Hardlink Escape (`skills/protein_sequence_similarity_search/scripts/mmseqs2_search.py` L256–260):** Extraction of remote ColabFold `.tar.gz` results checks only `member.name.startswith("/") or ".." in member.name`, omitting `member.issym()`/`member.islnk()` rejection and Python 3.12+ `filter="data"` (TarSlip symlink-traversal hazard).
2. **Silent Exit Code `0` on HTTP 404 Download Failures (`skills/literature_search_arxiv/scripts/download_paper.py` L98–112 & `download_paper_source.py` L85–93):** Both scripts catch `HttpError` `404`, print to `stderr`, and return normally with exit status `0` — breaking automated workflows checking `$?` and contradicting `workflow_skill_creator/SKILL.md` Rule 3 ("Exit with code 1 on errors").
3. **Unfiled `search_arxiv.py` Defects Extending Issue `#13` (`skills/literature_search_arxiv/scripts/search_arxiv.py` L37, L149–158):** Beyond `#13` (emitting `N` concatenated JSON docs inside the `for entry` loop), (a) `0` search hits produce **empty stdout** (invalid JSON) instead of `{"status": "success", "results_count": 0, "papers": []}`, and (b) L37 uses plaintext `http://export.arxiv.org/api/query?` instead of `https://` (unlike sibling `download_paper_source.py` L34).
4. **Broken HTTP `referer` Tree URL (`skills/literature_search_europepmc/scripts/europepmc_api.py` L47, L52):** Sends `https://github.com/google-deepmind/science-skills/tree/main/literature-search-europepmc` (missing `skills/` prefix and hyphenated instead of `skills/literature_search_europepmc` → HTTP 404).
5. **`workflow_skill_creator` Template Drift (`skills/workflow_skill_creator/references/cli_script_template.py` vs `SKILL.md`):** `SKILL.md` mandates `uv run` (L139) and cross-process file-lock rate limiting (L144), yet `cli_script_template.py` lacks a PEP 723 `# /// script` header, implements only in-process `self.last_request_time`, and `write_output` (L151) fails when `--output` sits in a non-existent parent directory.
6. **CWD Portability & License-Table Completeness:** (a) `alphagenome_atlas_website_links` and `alphagenome_variant_impact_score` rely on skill-local `pyproject.toml` without `--project` or PEP 723 `# /// script`, so `uv run <path>/scripts/...` from outside the skill directory fails with `ModuleNotFoundError`; (b) `predictingthepast/scripts/run_inference.py` L335 calls `os.makedirs(dest_dir, exist_ok=True)` without an `if dest_dir:` guard (same empty-dirname class as `#16`); (c) `SKILL_LICENSES.md` omits `predictingthepast`, `alphagenome_atlas_website_links`, and `alphagenome_variant_impact_score`.

*(No upstream issue has been filed yet; all 6 are clean, reproducible, and ready for PI-approved `SOP-23` filing.)*

---

## 5. `SOP-18` Link DAG Summary & `SOP-19` Turn-0 Interposition Table

### 5.1 `SOP-18` Recursive Nested-Link DAG Summary (`23` Nodes / `27` Edges)

- **Depth 0 (`2` roots):** GDM Dec 1 blog (`HTTP 200`, `176,622 B`) + `google-deepmind/science-skills` (`v1.4.0`, `370f8f33e5bb...`, `240` files, `40` skills, `65` `.py`).
- **Depth 1 (`13` nodes):** 3 GDM Science whitepapers (`dataset_curation.pdf` 23 pp., `citation_checking.pdf` 14 pp., `science_skills.pdf` 25 pp.); 4 web pages (`antigravity.google/use-cases/science`, `antigravity.google/blog/teamwork-when-ai-becomes-a-research-partner`, `research.google/blog/analyzing-technical-documents-with-deep-review/`, `gptzero.me/news/iclr-2026`, all `HTTP 200`); demo paper `PMC5814411` (`CC BY 4.0`); `4` adjacent `google-deepmind` public `Apache-2.0` repos (`predictingthepast`, `robotics-antigravity-plugin`, `datadiver`, `habitats`); symmetric HF `google-deepmind` datasets check (`0` datasets).
- **Depth 2 (`8` nodes):** `doug/polite-http` (`Apache-2.0`, `main` `11a8e3e7f478...`, PyPI `v0.1.4`); `arXiv:2606.28277` (Google Paper Assistant / Deep Review, verified live metadata); cited citation-auditing & benchmark arXivs (`2601.16993` BibAgent, `2602.23452` CiteAudit, `2604.03159`, `2605.07723`, `2505.23579` BioReason); `agentskills.io`.

### 5.2 `SOP-19` Turn-0 Domain-Stripped Interposition Table (`portal_ingest_interpose.py`)

Automated CLI output (`$HOME/Projects/expedition/scratch/PORTAL348_DEEPMIND_CURATION_INTERPOSE.json`): **`1/7` pillars hit** via lexical rules + **`8` `EXACT_OPERATOR_VERIFIED` RAG archive hits** (`Foundation-0/cave-expedition`, `T6`, `T7`, `track-s138`, `track-s122`, `track-s156b`, `track-s89-islamic-heritage-corpus-atlas`, `Foundation-0/fractals`). Manual Law-5 audit across all 7 pillars (catching two lexical misses in the automated script):

| Pillar | Automated `portal_ingest_interpose.py` | Manual Law-5 Audit Verdict & Exact Operator / Obstruction |
|---|---|---|
| **Verification, Governance & Swarm (`Aletheia`)** | **HIT (`score=1`, `benchmark`)** → `S160`, `S168`, `S201`, `Foundation-0/aletheia` | **DIRECT EXACT TRANSFER:** Hierarchical `[sec,para,sent]` coordinate indexing → `P_CTW` (`claim_witness.py`); 2-flag attribution split → `M4`; 3-way abstention & non-autorater F1 → `M2`; `polite-http` file-lock + `credentials` + required `--limit` → `aletheia-research` & `hygiene_core`. |
| **Historical & Foundational Corpora (`Bayt al-Ḥikma` / `SOP-16`)** | *Lexical miss (`0`), but RAG surfaced `track-s89` + `T6`/`T7` + `S138`* | **PARTIAL TEMPLATE + LAW-5 OBSTRUCTION:** `predictingthepast` (Aeneas/Ithaca) transfers 4-task lacuna-markup & parallel-retrieval schema to `S89` manuscripts; script/language/window-length obstruction bars model weight reuse. |
| **Biological & Connectome (`S102` / `S20c`)** | *Lexical miss (`0`)* | **WORKFLOW ADJACENT (Tooling Only):** `science-skills` bundles 31 life-science API wrappers + Bambara genomics pipeline; no direct connectome/MaleCNS operator equivalence (`N/A` for `S102` graph math, usable only if bio-literature curation is ever needed). |
| **Optimization & Quantization (`SiliQuant` / `Weft`)** | `0` (confirmed `N/A`) | **OBSTRUCTION / N/A:** No quantization/bit-packing operator overlap (`ag_teamwork` mentions provable LLM quantization in passing, outside Portal 348 curation/citation core). |
| **Architecture & Silicon (`HoloSphere` / `SiliKernels`)** | `0` (confirmed `N/A`) | **OBSTRUCTION / N/A:** Pure agentic software/NLP verification pipeline; no hardware kernel/roofline transfer. |
| **Physical & Manufacturing (`OptiFab`)** | `0` (confirmed `N/A`) | **OBSTRUCTION / N/A:** No physical/optical fabrication operator overlap (except `Crystallography COD` / `Superconductor Tc` as tabular extraction test domains). |
| **Pure Math & Formal Proofs (`math0` / `quotient-lp`)** | `0` (confirmed `N/A`) | **STRUCTURAL OBSTRUCTION:** Portal 348 relies on natural-language NLI and exact-match CSV F1 without formal proof kernels (`Lean 4`); our `math0`/`M5` stack strictly dominates formal verification. |
