VALUE_GATE_CATEGORY: COMMERCIAL_PRODUCT
TANGIBLE_DELIVERABLE: High-speed (<200ms/page), deterministic, formally-verified CAD PDF vector-geometry + SHX vector-stroke glyph + soko-inspired planar room/wall cycle & architectural scale-dimension extraction engine in [REDACTED_SECRET:unix_home_path]/Projects/cad-vector-takeoff (zero client data!), directly unblocking 100%-accuracy commercial blueprint quote extraction.
WHY_FRONTIER_ULTRA: Real CAD blueprints render text as 260-stroke SHX polylines mixed with 10,000+ structural/hatch/leader vectors; solving exact planar face/cycle extraction, witness-line-to-wall association, scale-bar cross-verification, and zero-false-positive abstention under strict deterministic guarantees requires deep geometric algorithms and formal verification.
ANTI_ROTE_CONFIRMATION: Zero standalone textbook cert repos and zero rote Lean codification; 100% real practical software engineered to solve a concrete commercial failure mode (current real-CAD acceptance 17.05%, 0 scales parsed, 22.1s/page).

# Frontier Mission 3: Zero-Client-Data Deterministic CAD Vector-SHX & Planar Blueprint Takeoff Engine (`cad-vector-takeoff`)

**STRICT PRIVACY BOUNDARY (`LPI-28`):**
- **NEVER touch, read, list, or access `[REDACTED_SECRET:unix_home_path]/private-data/`!** You work EXCLUSIVELY with synthetic CAD-PDF generators + `[REDACTED_SECRET:unix_home_path]/Projects/soko-excavate` (public repo `ahrazzle/soko`). Your engine will be plugged privately into real blueprints downstream by an isolated local worker.

## The Real Commercial Bottleneck You Must Solve
On real architectural CAD PDFs (`7,300–13,500` vector drawings/page, `~200` text clusters/page, `~262` strokes/cluster), our prototype neural micro-model achieved ONLY:
- `17.05%` cluster acceptance (`min_conf >= 0.80`)
- `1` parsed architectural dimension across `5` pages (`0` at `>= 0.80` conf)
- `0` architectural scales parsed
- `22.1 seconds/page` decode latency!

**Why?** Real AutoCAD/Revit PDFs do NOT use embedded font glyphs — they draw architectural characters (`0-9`, `'`, `"`, `-`, `/`, `A-Z`, `FT`, `IN`, `SQ`, `SCALE`, `1/4" = 1'-0"`) as **stroked vector polylines (SHX simplex/romans/archtxt fonts)** surrounded by dense hatch lines, furniture blocks, grid bubbles, and dimension witness/tick/arrow marks!

## Concrete Engineering Objectives (Build Real Working Library in `[REDACTED_SECRET:unix_home_path]/Projects/cad-vector-takeoff`)
1. **Inspect `[REDACTED_SECRET:unix_home_path]/Projects/soko-excavate`** first to extract reusable formally verified planar-graph / corridor / cycle / boundary-decomposition primitives (check all branches/open PRs per `SOP-9`).
2. **Build a Realistic Synthetic AutoCAD/Revit Vector-PDF Benchmark Generator (`10,000+` primitives/page):**
   - Generate realistic multi-room floor plans with exact ground-truth BOM/takeoff (wall lengths, room areas/perimeters, door/window counts, exact architectural scale `1/4"=1'-0"`, `1/8"=1'-0"`, `3/16"=1'-0"`, rotated 90°/270° dimensions, dense diagonal hatch clutter, furniture/fixture clutter, tick-mark & arrow dimension chains, AND true **SHX vector-stroke polyline fonts** with realistic stroke jitter, slight gaps, and multi-line callouts!).
3. **Build the Fast (`<200ms/page`), Deterministic, Zero-Silent-Error Extraction Engine (`Python + C11`):**
   - **Stage 1 — Fast Spatial-Index Geometry & Layer/Clutter Filtering (`C11` or vectorized `Python`):** separate hatch/fill clutter, thin dimension/witness lines, thick wall double-lines, and compact glyph-stroke clusters (`O(N log N)` sweep-line / grid spatial hash — NOT `22s/page`!).
   - **Stage 2 — Geometric SHX Vector-Stroke Glyph & Architectural Dimension/Scale Parser:** combine topological stroke-graph invariants (Euler characteristic, junction degrees, closed loops, aspect ratio, directional histogram, chamfer distance against canonical SHX/Romans/Archtxt stroke templates across `0°/90°/180°/270°` orientations!) + exact architectural grammar (`12'-6 1/2"`, `1/4" = 1'-0"`, `SCALE: 1:50`) using exact rational (`fractions.Fraction`) imperial/metric units!
   - **Stage 3 — `soko`-Inspired Exact Planar Wall-Cycle & Dimension-Chain Cross-Verification (Zero-False-Positive Guarantee!):**
     - Decompose wall segments into an exact planar graph (`DCEL` / half-edge faces / `ker(d_1)` closed room cycles), compute exact polygon areas/perimeters, associate every parsed dimension chain with its witness ticks and wall span, AND enforce **exact geometric closure invariants**:
       (i) sum of interior sub-dimensions MUST equal overall exterior dimension (`exact rational equality` within CAD snap tolerance!),
       (ii) scale implied by `parsed_dimension / pdf_point_length` MUST agree consistently across all orthogonal dimension chains AND match the parsed title-block scale!
     - Any sheet or dimension failing cross-verification MUST be flagged as `ABSTAIN_NEEDS_REVIEW` with exact coordinate bounding boxes — **0 silent quote errors!**
4. **Rigorous Verification & Benchmarks:**
   - Achieve **`>=99.5%` exact dimension/scale/area/BOM extraction with `0.00%` silent quote errors** on hard synthetic 10,000-primitive cluttered sheets (including rotated dimensions, fractional inches, broken snaps, and deliberate corruption tests that MUST trigger `ABSTAIN`!).
   - Benchmark real single-thread extraction + takeoff latency (target `<200ms/page`, `>100x` faster than the `22.1s/page` prototype!).
   - Pass `python3 -I -B` / `-I -O -B` / `-I -B -W error`, `0` bare `assert`s, `aletheia audit-check PASS`, and write a clean `<=25`-line handoff receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_CAD_VECTOR_TAKEOFF_DEC12.md` detailing exact CLI/API integration instructions for our private local evaluator!
