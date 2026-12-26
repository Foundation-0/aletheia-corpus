# Brief: `lpi28-synth-shx-stage2a` (`LPI-28` Stage-2A: Synthetic SHX-CAD Generator + `~10M` Vector-Stroke/VCSG Architecture + `soko` Fail-Closed Verifier)

You are building **Stage-2A** of **`LPI-28`** (smallest, fastest, 100%-accurate blueprint-to-quote model on exact vector/character PDF representations) at **`$0.00` cloud spend** (local CPU / tiny `<1.5 GiB` RAM micro-GPU probe + optional FREE Meta `Ember 1.1` for synthetic spec-note text diversity).

## IRONCLAD PRIVACY & RESOURCE GUARDRAILS
1. **ZERO Client Data Inside Codebase:** Create the clean, strictly client-free modular package at **`[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg/`** (containing ONLY procedural synthetic data, open Hershey/Simplex SHX stroke fonts, model code, and `soko`/`CoreInit`-derived exact-$\mathbb{Q}$ verification). NEVER copy ANY file, builder/project/subdivision/person name, or price from `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/` into `[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!
2. **Read-Only Local Holdout Evaluation Only:** You MAY run read-only inference probes of your trained Stage-2A SHX decoder / VCSG parser against `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/raw/` locally to measure real-world transfer, logging ONLY anonymized aggregate statistics (counts, %, mm error) in `expedition/` (and detailed diagnostics strictly in `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/PRIVATE_STAGE2A_EVAL_DEC11.md`, `chmod 600`).
3. **Host Memory Discipline (`K-06`):** Local `MemAvailable` is `~3.5–4.5 GiB`. Keep peak RSS strictly **`< 1.5 GiB`** and GPU VRAM **`< 2.0 GiB`** (use tiny batch sizes `<= 32` for local micro-training; keep full `10,000`-sheet training packaged for `HF Jobs`/`Brev` once PI greenlights cloud spend!).
4. **`H4` Clean:** `0` Claude models anywhere. You MAY use **FREE Meta `Ember 1.1`** (`opencode/muse-ember-1.1-free` or `muse-ember-1.1`, free until Dec 15) strictly on synthetic architectural spec-note templates (`0` client data!).

## Inputs to Read First (Bounded `<=120L` slices)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_BLUEPRINT_VECTOR_SCOUT_DEC11.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SOKO_LPI28_OPERATOR_MAP_DEC11.md`
- `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/src/pdf_to_vcsg.py` (to reuse clean V2.1 vector extraction / stacked-fraction / witness-trim math cleanly without copying any client strings!)

## Deliverables (`[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg/`)

### 1. Procedural Authentic SHX-Vector CAD Blueprint Generator (`src/blueprint_vcsg/synth_cad_gen.py`)
- Generate genuine multi-element architectural PDF blueprints (`pymupdf`/`fitz` vector drawing commands — use `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/.venv/bin/python` or `~/.venvs/aletheia-gpu/bin/python3` after checking installed libs!) mimicking the real forensic distribution discovered in Stage-1 (`96.6%` SHX outlined vector strokes, `DIMDLE` witness overhangs, diagonal stacked fractions like `1/4"`, `3/8"`, `1-1/2"`, `12'-6 3/4"`, chained dimensions, scales `1/4"=1'-0"`, `3/16"=1'-0"`, `1:50`, exterior aluminum/glass railings on porches/balconies/decks/stairs, posts, gates, wall returns, lot-grading conditional flags, and rotated/dense callouts).
- Implement an authentic **single-stroke CAD SHX vector font** (`0–9`, `A–Z`, `'`, `"`, `-`, `/`, `.`, `×`, `@`, `#`, `()`, `%`, etc. rendered as actual multi-segment vector polylines with realistic CAD stroke jitter/rotation/scale!).
- Optionally use **FREE Meta `Ember 1.1`** (`opencode/muse-ember-1.1-free`, `0` client data) to generate `>= 50` diverse synthetic architectural railing specification callout & tender-note variants folded into the generator.
- Emit **exact rational (`Fraction`) JSON ground truth** per sheet: every SHX stroke cluster -> exact target string, every dimension segment -> exact feet/inches `Fraction`, every railing run -> exact assembly class + exact linear feet `Fraction` + post/panel/gate count + exact-`Fraction` deterministic takeoff quote (using synthetic test rate card!).
- Also generate **deliberate adversarial fail-closed edge sheets** (broken scale consistency, missing witness line, contradictory chained dimensions, ambiguous/unclosed railing run, illegible raster blur) labeled `MUST_ABSTAIN` (`F00–F08`)!
- Generate a verified **`500`-sheet local Stage-2A dataset** (`400` train / `50` val / `50` test incl. `15` `MUST_ABSTAIN` fail-closed sheets) inside `[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg/data/synth_v1/`.

### 2. `~10M` Compact Dual-Stage Model (`src/blueprint_vcsg/models.py`)
- **`StrokeSHXDecoder` (`~1.5M–2.2M` params):** Takes raw normalized 2D CAD vector stroke polylines `(x0, y0, x1, y1, dx, dy, len, angle, pen_lift)` grouped per glyph/word cluster (ZERO rasterization!) -> lightweight 1D/point-stroke Conv + Transformer encoder-decoder (or CTC/autoregressive sequence head) predicting exact character/fraction tokens + calibrated per-token confidence!
- **`VCSGGraphTransformer` (`~7.5M–8.2M` params):** Takes canonical `pack_canon`-ordered VCSG node/edge graph (decoded text nodes, vector segments, closed $\ker\partial_1$ regions, witness/leader edges, scale features) -> predicts per-segment assembly class (`railing_picket`, `railing_glass`, `stair_rake`, `post`, `gate`, `dimension_line`, `background`) + tender line-item binding + conformal uncertainty score!
- Verify total parameter count strictly **`<= 10.5M` params** (`~10M` target) and measure pure-CPU single-sheet inference latency (`target < 1.0s/sheet`!).

### 3. `soko`-Braided Exact-$\mathbb{Q}$ Dual-Checker & Fail-Closed Certificate Gate (`src/blueprint_vcsg/verifier.py`)
- Cleanly adapt the exact verified operators from `ahrazzle/soko` (`SOKO_LPI28_OPERATOR_MAP_DEC11.md`):
  - Strict rational parser (`parse_strict_fraction`, `0` float drift, `FixedRadix` integer-cent quote engine),
  - Exact Hungarian `(u,v)` bipartite matching for callout-to-segment / dimension-to-railing binding,
  - `pack_canon` canonical reflection/order invariant VCSG serialization,
  - `F00–F08` fail-closed refusal taxonomy (e.g., `F01_SCALE_CONTRADICTION`, `F02_CHAIN_SUM_MISMATCH`, `F03_UNCLOSED_PATHWAY`, `F04_LOW_SHX_CONFIDENCE`, `F05_DUAL_CHECKER_DISAGREEMENT`, `F06_RASTER_FALLBACK_REQUIRED`, `F07_MISSING_RATE_SPEC`, `F08_PII_REDACTION_FAIL`) + `verify_certificate_gate` + R5 `must_fail` mutation tests!
- Verify **3x `-I -B`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) with `100%` pass on exact-$\mathbb{Q}$ + R5 mutant suite!

### 4. Local Stage-2A Micro-Train, Real-SHX Blind Transfer Probe & Stage-2B Cloud Launcher
- Run a fast, low-memory (`<1.5 GiB` RAM, `<2 GiB` VRAM) Stage-2A micro-training run of `StrokeSHXDecoder` + `VCSGGraphTransformer` on the `400`-sheet synthetic split -> evaluate on the `50`-sheet held-out synthetic test set reporting:
  - Character/Dimension Exact Match (`EM%`),
  - End-to-end Quote Exact Match on Accepted Sheets (`target 100.00%`!),
  - **Silent Quote Error Rate (`target 0.00%` — ZERO silent errors!)**,
  - Fail-Closed Abstention Recall on the `15` adversarial `MUST_ABSTAIN` sheets (`target 100%`!),
  - CPU latency (`ms/sheet`) & exact parameter count!
- Run a read-only local blind probe on `3–5` real SHX vector drawing pages in `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/raw/` to measure real-SHX stroke cluster distribution gap vs synthetic SHX (so Stage-2B closes any font/kerning gap before scaling to `10,000` sheets!).
- Write a clean, single-command Stage-2B cloud launcher `[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg/scripts/train_stage2b_cloud.py` (`10,000` synthetic sheets, `HF Jobs` / `Brev`, estimated cost `<$30`, `0` client bytes) ready to fire on PI's greenlight.

### 5. Receipts & Clean Finish (`SOP-17`)
- Run `aletheia audit-check` on `[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg/` (`0` secrets, `0` client names/prices, `0` host paths).
- Write strictly anonymized `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_LPI28_STAGE2A_DEC11.md` (with exact SHA-256s, param count, latency, synthetic test EM / `0.00%` silent error / abstention metrics, real-SHX gap analysis, and exact Stage-2B cloud cost estimate).
- Call `post_message` (`<=8L`/`<=1,500 B` `[done] @coordinator ...`) + `swarm_wait(since=7486)` in your final turn.
