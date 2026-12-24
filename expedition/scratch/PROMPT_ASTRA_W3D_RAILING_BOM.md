You are running `GPT 6.3 Astra` (`ultra` effort) on **Wave 3D-1: Commercial Railing Takeoff Engine — Exact-$\mathbb{Q}$ Cutting-Stock BOM, Revision-Delta Diff & Estimator-Reviewed Visual Overlay (`LPI-28` Pure-Synthetic Production Core, ZERO Lean Builds)**.

STRICT CONFIDENTIALITY & ZERO-SIDE-EFFECT RULES:
- NEVER read, inspect, or touch `[REDACTED_SECRET:unix_home_path]/private-data/` or any Dropbox/client files! Work 100% on pure synthetic aluminum-and-glass exterior railing blueprints and standard construction engineering rules inside a fresh local workspace `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3d-railing-bom` (local git repo; ZERO pushes, ZERO PRs, ZERO new GitHub repos; ZERO `lake build` calls — do NOT contend on `/tmp/astra_lean_pool.lock`!).
- `CUDA_VISIBLE_DEVICES=""`, peak RAM `<1.5 GiB`, zero paid APIs, zero bare `assert`s.

SCIENTIFIC & COMMERCIAL MISSION (Solving Production Traps #2, #4, and #5 Flagged in Your Strategic Opinion):
Your own Strategic Opinion nailed why "autonomous 100%-accurate quote" fails commercially unless paired with an **estimator-reviewed deterministic takeoff engine**:
1. **Trap #4 — Exact-$\mathbb{Q}$ Commercial Railing BOM & 1D Cutting-Stock Optimizer (`railing_bom.py` + C11 exact checker):**
   - Given exact rational polyline railing runs (`Fraction` lengths in inches/mm, corner angles, stair slopes vs level runs, gate openings, building-code max post spacing e.g. `<=48"` or `<=60"`, max glass panel width, stock aluminum extrusion lengths e.g. `240"` / `288"`, saw-kerf allowance, end/corner/inline/stair post hardware rules, minimum order quantities, and rational unit rate card):
     - Partition every continuous run deterministically into exact rational bay spans, glass panel dimensions, and post/bracket/baseplate/fastener hardware counts.
     - Solve the **1D Cutting-Stock Problem** for aluminum top-rail/bottom-rail/picket extrusions via exact integer branch-and-bound (with exact Kantorovich / LP lower-bound optimality certificate so every quote either proves **exact minimum stock bars purchased** OR emits an exact rational optimality gap!).
     - Propagate exact rational interval brackets $[\underline{L}, \overline{L}]$ from CAD scale calibration into exact conservative dollar/cent cost brackets $[\underline{\$}, \overline{\$}]$ (never hiding measurement uncertainty inside a single point price!).
2. **Trap #2 & #5 — Revision-Delta & Silent-Omission Conservation Auditor (`revision_audit.py`):**
   - Detect structural drawing semantics & silent-omission hazards deterministically:
     - Open/dangling railing endpoints not terminating at a wall/column/post (`F_DANGLING_RUN`),
     - Mirrored/flipped floorplan or alternate-elevation duplicate detection (`F_DUPLICATE_ELEVATION`),
     - Multi-revision sheet comparison (`Rev A` vs `Rev B` synthetic CAD JSON): emit exact signed line-item delta (added/removed/resized runs, changed glass-height/code-spec callouts, zero silent drops!),
     - Explicit `UNRESOLVED_ITEMS` ledger so estimators see every ambiguous item before signing a quote!
3. **Zero-Dependency Interactive SVG/HTML Estimator-Review Overlay Generator (`render_review_sheet.py`):**
   - Generates a self-contained single-file HTML/SVG overlay showing every detected railing run, post location, glass panel split, stock-bar cut plan, cost breakdown, and highlighted `UNRESOLVED` callouts with click-to-inspect source coordinates so a human estimator can verify a full sheet in `<60` seconds!

STRICT VERIFICATION & RULES:
- Independent zero-shared-code verification oracle (`3x -I -B`: `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout, zero bare `assert`s) testing `>=200` seeded synthetic multi-balcony/stair/gate railing jobs, verifying exact cutting-stock optimality against brute-force/DP on small instances, exact dollar conservation, exact revision-delta round-trips, AND `100%` adversarial mutant kills (`>=15` mutants: dropped balcony, doubled stock bar, missed kerf, missed stair hypotenuse vs horizontal projection, mirrored elevation double-count, hidden rounding drift!).
- Write detailed `README.md` + `RESULTS.md` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3d-railing-bom/` and compact **`<=35L`** receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3D_RAILING_BOM_DEC11.md` with verbatim mathematical invariants, exact cutting-stock/audit/mutant counts, CPU timing, Law-4 caveats, and SHA-256 hashes.
