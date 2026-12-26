# Brief: `lpi28-stage2a5-tt-bezier` (`LPI-28` Stage-2A.5 Pre-Cloud Domain-Gap Closure — Hybrid TT-Bezier + SHX + 768-Stroke Resampling + Dense Clutter Subgraph Pruning)

Stage-2A (`FINDINGS_LPI28_STAGE2A_DEC11.md`) achieved **`9.83M` params**, **`274.87 ms/sheet` CPU**, **`30/30` (`100.00%`) Accepted Quote EM**, **`0/50` (`0.00%`) Silent Quote Errors**, and **`15/15` (`100.00%`) `MUST_ABSTAIN` Recall**, AND our read-only blind probe on `5` real CAD drawing pages (`732` clusters) caught the exact real-world domain shift before spending a single cloud dollar:
- Real CAD PDFs emit **`62.24%` filled TrueType-outlined glyph contours** (`13.67%` cubic Beziers, `3.05x` strokes/cluster: `253.5` med / `601` p90 vs synth `83` / `169`), **`8.59x`** clusters/page (`146` vs `17`), **`1.46x`** font height (`7.66pt` vs `5.26pt`), and `665–1,152` structural segments (`~20x` denser).
- Zero-shot Stage-2A single-stroke decoder abstained `87.84%` (`median_min_conf = 0.5274`) cleanly without hallucinating.

## IRONCLAD PRIVACY & RESOURCE GUARDRAILS (`$0.00` Cloud Spend)
1. **ZERO Client Data in `[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg/` or `expedition/`:** Use ONLY open system fonts (e.g. DejaVu Sans / Liberation Sans / Noto Sans / Open Sans outline paths via `fontTools` / `matplotlib.textpath` / `pymupdf` `get_drawings` on rendered open-font glyphs!) + procedural single-stroke SHX + synthetic floorplan clutter!
2. **Read-Only Local Holdout Verification Only:** Test blind zero-shot transfer against the same `5` real CAD pages in `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/raw/` strictly locally (`chmod 600` detailed log in `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/PRIVATE_STAGE2A5_EVAL_DEC11.md`, strictly anonymized aggregate metrics in `expedition/`!).
3. **Host Memory Discipline (`K-06`):** Local `MemAvailable ~3.5–4.5 GiB` — keep peak CPU RSS `< 1.5 GiB` and GPU VRAM `< 2.0 GiB` (small batch size, `0` multi-GB loads).
4. **Preserve Exact Verifier Parity & `<= 10.5M` Param Budget:** Total model params MUST stay **`<= 10.5M`**, pure-CPU latency **`< 1.0 s/sheet`**, `3x -I -B` verifier parity **`19/19` PASS**, and `aletheia audit-check PASS` (`0` leaks, `0` bare `assert`s).

## Deliverables (`[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg/`)

### 1. Implement All 3 Pre-Cloud Domain-Gap Upgrades (`SOP-25` Closure)
- **Upgrade (a) — Hybrid `60%` Filled TrueType-Outlined Bézier Contours + `40%` Single-Stroke SHX (`synth_cad_gen.py` + `tt_outline_font.py`):**
  - Extract authentic closed/filled cubic+quadratic Bézier glyph outlines from open-license local TrueType fonts (e.g. `DejaVuSans`, `LiberationSans`, `DejaVuSansMono` — check `/usr/share/fonts/` cleanly, `0` proprietary fonts!) and emit them as real PDF filled vector paths (`m`/`l`/`c`/`h`/`f` operators) alongside single-stroke SHX (`40%`), matching real CAD font height (`5pt–10pt`, median `~7.7pt`) and realistic `13–15%` Bézier segment density!
- **Upgrade (b) — `max_strokes = 768` + Arc-Length / Curvature-Preserving Contour Resampling + `is_filled` / `is_bezier` / `contour_closed` Stroke Features (`vcsg_extract.py` + `models.py`):**
  - Upgrade stroke feature extraction to capture `is_filled`, `is_bezier_subdiv`, `contour_id`/closure, stroke width, and deterministic curvature-preserving resampling up to `max_strokes = 768` (covering `> p95` of real CAD `601`-stroke clusters without truncation!).
  - Keep `StrokeSHXDecoder` + `VCSGGraphTransformer` combined params strictly **`<= 10.5M`**!
- **Upgrade (c) — Dense `500–1,200`-Segment Floorplan Clutter + Exterior-Boundary Subgraph Pruning (`synth_cad_gen.py` + `vcsg_extract.py`):**
  - Add realistic `500–1,200`-segment architectural interior walls, doors, windows, hatching, grid lines, and dense multi-callout sheets (`60–180` text clusters/page) into `synth_v2`, AND implement deterministic **exterior-boundary / railing-zone subgraph pruning** (`vcsg_extract.py`) before `VCSGGraphTransformer` so dense real-world sheets stay `< 1.0 s/sheet` CPU and keep `100%` recall on exterior railings!

### 2. Local Stage-2A.5 Micro-Train (`synth_v2`, `600` Hybrid Dense Sheets) & Before/After Real-CAD Blind Transfer Proof
- Generate `synth_v2` (`480` train / `60` val / `60` test incl. `15` `MUST_ABSTAIN` `F01–F08`, hybrid `60%` TT-outlined Bézier + `40%` SHX + dense `500–1,200`-segment clutter).
- Micro-train upgraded `<= 10.5M` `StrokeSHXDecoder` + `VCSGGraphTransformer` locally (`<2 GiB` VRAM, `$0.00` cloud spend).
- Measure on the **`60`-sheet dense hybrid held-out test set** (pure CPU):
  - SHX+TT char acc / cluster EM / dimension EM (broken down by **single-stroke SHX** vs **filled TT-Bezier**!),
  - Dense-clutter exterior-boundary pruning recall & `7`-class segment accuracy,
  - Accepted Quote Exact Match (`target 100.00%`), **Silent Quote Error Rate (`target 0.00%`)**, `MUST_ABSTAIN` Recall (`15/15 = 100.00%`), pure-CPU latency (`ms/sheet`).
- **CRITICAL BEFORE/AFTER BLIND PROBE ON `RealSheet-01..05` (`732` real CAD clusters, read-only local):**
  - Compare **Stage-2A** (`med_min_conf = 0.5274`, `87.84%` rejected `<0.80`) vs **Stage-2A.5** on the EXACT SAME `5` real CAD sheets!
  - Report: new `median_min_conf`, new acceptance rate `>=0.80`, real decoded-dimension sanity/calibration agreement (`%` valid architectural feet-inches dimensions parsed & cross-checked against vector geometry without ground-truth cheating!), and whether any remaining real-CAD glyph/font gap exists before `Stage-2B` (`10,000` sheets on `HF Jobs`!).

### 3. Update Stage-2B Cloud Launcher (`scripts/train_stage2b_cloud.py`), Audit & Receipt (`SOP-17`)
- Update `scripts/train_stage2b_cloud.py` to use `synth_v2` hybrid TT-Bezier + SHX + dense-clutter generator + `max_strokes=768`, re-run `--dry-run` and verify updated `HF Jobs l4x1` / `a10g-small` cost estimate (`0` client bytes).
- Run `3x -I -B` verifier test (`19/19` R5 controls) + `aletheia audit-check` (`0` leaks, `0` bare `assert`s, `0` client strings).
- Write strictly anonymized `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_LPI28_STAGE2A5_DEC11.md` with before/after real-CAD transfer metrics, SHA-256s, and Stage-2B readiness verdict.
- Call `post_message` (`<=8L`/`<=1,500 B` `[done] @coordinator ...`) + `swarm_wait(since=7488)` in your final turn.
