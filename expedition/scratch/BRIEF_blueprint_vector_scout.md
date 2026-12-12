# Brief: `blueprint-vector-scout`

You are a frontier scientific & systems architect (`SOP-19`, `SOP-20`, `K-06`). You are executing Stage-0/Stage-1 forensic data analysis and exact-operator architecture design for **`LPI-28`**: automated, fast, cost-effective, repeatable, **100%-accurate** construction blueprint reading → measurements → quote extraction using the **smallest, fastest, most efficient possible model** built on a **vector/character PDF representation**.

## IRONCLAD CLIENT CONFIDENTIALITY RULES (NON-NEGOTIABLE)
The Dropbox account connected via `[REDACTED_SECRET:unix_home_path]/.local/bin/dbxcli` belongs to the PI's father and business partner and contains LIVE commercial construction blueprints, client/builder/subdivision names, signed documents, and proprietary pricing!
1. **PRIVATE STAGING ONLY (`chmod 700`):** Create `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/` (`chmod 700`). ALL downloaded Dropbox files, raw inventories, raw extracted text, and unredacted inspection reports MUST live STRICTLY inside `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/` (`chmod 700` dirs, `chmod 600` files). NEVER copy raw Dropbox files or unredacted names/prices into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`, `/tmp/`, or any git repo!
2. **ZERO EXTERNAL TRANSMISSION OF RAW CLIENT DATA:** Do ALL PDF inspection, parsing, and vector analysis **100% locally in Python** (`$0` API calls, `0` cloud uploads of unredacted client files).
3. **STRICT ANONYMIZATION IN `expedition/`:** Your `FINDINGS` file in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` and your swarm board `[done]` message MUST contain **ZERO** real project/builder/subdivision/street/person names, contact info, or raw dollar unit prices! Use only anonymized identifiers (`Project-01`, `Doc-A`, aggregate counts, percentages, error metrics in mm/inches/relative %).

## Mission (5 Concrete Deliverables)

### 1. Full Private Dropbox Inventory & Smart Bounded Sync
- Recursively list all folders and files in Dropbox using `[REDACTED_SECRET:unix_home_path]/.local/bin/dbxcli` (write a small Python driver script under `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/src/inventory_dbx.py` so output is structured JSON with path, size, extension, modified timestamp — NEVER dump giant listings to stdout!).
- Save full inventory to `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/inventory_private.json` (`chmod 600`).
- Report total file count, total size (MiB), breakdown by extension (`.pdf`, `.xlsx`, `.xls`, `.csv`, `.docx`, `.dwg`, `.dxf`, `.png`/`.jpg`, etc.), and how blueprints pair with measurement/quote files.
- Download a complete set (if total <= 400 MiB) or a rich representative stratified sample (>= 4–6 complete blueprint+quote project pairs covering every distinct file type/trade) into `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/raw/`.

### 2. Deep Forensic PDF & Quote Structure Analysis (Vector vs Raster!)
- Check available Python PDF/office libraries in `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` and system `python3` (`pymupdf`/`fitz`, `pdfplumber`, `pypdf`, `pdfminer`, `pdftotext`, `pdfimages`, `poppler`, `openpyxl`, `pandas`, `tesseract`, `easyocr`). If `pymupdf` or `openpyxl` is missing and needed, install cleanly into a dedicated venv `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/.venv` (`uv venv` / `pip`, never pollute system python).
- For every downloaded PDF page, measure:
  - **Vector path count** (`page.get_drawings()` / PDF drawing operators: lines, rects, curves, polylines, strokes, fills, stroke colors, dash patterns, stroke widths),
  - **Optional Content Groups / CAD Layers** (OCGs),
  - **Embedded searchable text span count** (vs `0` text = scanned raster!),
  - **Embedded raster image count & coverage %**,
  - **Page dimensions (points / inches) & detected architectural scale strings** (e.g., `1/4" = 1'-0"`, `3/16" = 1'-0"`, `1:50`, `1:100`, etc.).
- Analyze ALL paired measurement / quote / pricing files (`.xlsx`, signed `.pdf`, `.csv`, etc.) to determine:
  - Exact trade(s) & bill-of-materials schema (e.g., exterior railings, lineal footage, stairs, gates, posts, glass/picket styles, sq-ft, elevations, options, upgrades, tax/markup rules),
  - Exact ground-truth mapping: **which visual/text features on the blueprint determine which exact quantities & prices in the quote**,
  - Whether pricing is a **deterministic lookup table / formula** once quantities & specs are extracted (`exact rational arithmetic`!), or has judgment/ambiguity rules!

### 3. Prototype Exact Vector-Character Scene Graph (`pdf_to_vcsg.py`) + PII Redactor + Stage-1 Local Test
- Implement `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/src/pdf_to_vcsg.py`:
  - Extracts canonical typed vector primitives (normalized segments, polylines, closed regions/cycles, arcs, line-style/layer tags) + positioned text tokens (dimension strings parsed via exact rational feet-inches / metric regex, spec callouts, schedules) + spatial graph edges (text-to-nearest-segment/region bindings),
  - Includes a deterministic **PII Redactor** (masks title-block personal/company/address/phone/email/signature zones into canonical tokens `<REDACTED_TITLE>`) so anonymized graphs can safely train compact models on cloud GPUs later,
  - Computes **exact compression ratio**: compare token count of compact VCSG representation vs multi-tile 4K vision-language tokens (demonstrating why PI's vector/character hypothesis destroys pixel VLMs on cost, speed, and precision!).
- Run a **Stage-1 local accuracy probe** on 2–4 real paired blueprint+quote examples:
  - Measure exact dimension/text extraction recall, scale calibration agreement (vector length × scale vs explicit dimension callout), and exact-`Fraction` quote reconstruction error (`0.00%` target),
  - Catalog EVERY real failure mode (e.g., rasterized scans, rotated/callout leader lines, unscaled "NTS" details, cross-sheet references between Elevation + Plan + Spec notes, hand-marked revisions, ambiguous legends) that would break naive automation!

### 4. Turn-0 Domain-Stripped Interposition (`SOP-19`) & Compact Model Architecture Plan
- Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py` on the **strictly anonymized** mathematical operator description of `LPI-28` (planar vector-segment arrangement, scale-equivariant vector-text graph alignment, exact-$\mathbb{Q}$ arithmetic separation, conformal fail-closed abstention gate, compact micro-model distillation).
- Produce a concrete **Model-Size × Accuracy × Latency × Cost Pareto Design** ready for immediate execution using our unused grants (`Brev $85.53`, `HF Jobs $121.14`, `Nebius $25+$117.98`, `Daytona $300`) + **free Meta `Ember 1.1` (until Dec 15)**:
  - Specify the exact smallest viable architecture family (`GNN / Graph-Transformer < 10M params` OR compact `0.5B–3B` structured-token SLM like `Qwen3.5-0.8B/2B` / `Gemma-4-E2B` / `Hone`-style custom micro-model) paired with the deterministic vector-geometry + exact-`Fraction` solver + **fail-closed 100%-precision verification/abstention gate** (guaranteeing zero silent misquotes!).
  - Include a concrete **synthetic CAD-PDF generator** plan (generating thousands of exact-ground-truth annotated vector blueprints matching the observed schema so we don't overfit on a small number of real jobs, holding out real jobs strictly for out-of-sample evaluation!).

### 5. Dual Receipts & Clean Finish (`SOP-17`)
- Write full detailed private engineering dossier (with exact local file mappings & real-job diagnostics) to `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/PRIVATE_AUDIT_DEC11.md` (`chmod 600`).
- Write strictly **anonymized** (`0` real project/client/builder/person/street names or raw unit prices — double-check with grep before finishing!) `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_BLUEPRINT_VECTOR_SCOUT_DEC11.md` with SHA-256s, modality stats, compression ratio, Stage-1 exact-vs-gap numbers, Turn-0 hits, and recommended Stage-2 build plan.
- Call `post_message` (`<=8L`/`<=1,500 B` `[done] @coordinator ...` with `FINDINGS` path + SHA-256 + anonymized verdict) AND `swarm_wait(since=7473)` in your final turn.
