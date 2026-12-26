# Build Interactive Browser Explorer v2: Quadrilateral Deformation + Vertex-Ray Sliding (`incentre_quad_ray_explorer.html`)

**Scope & Hard Rules (Strictly Public Workspace Only):**
- Do NOT read `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` or `[REDACTED_SECRET:private_org_ref]/`.
- Read ONLY `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/incentre_fractal_explorer.html` (existing v1 explorer), `REPORT_LPI245_ITERATED_INCENTRE_FRACTAL.md`, `SOP27_WHY_PEEL_LPI245_ITERATED_INCENTRE_FRACTAL.md`, and the public metadata-only Stage-A summary `FINDINGS_LPI246_DEFROOT_STATUS.md`.
- Build a clean, fast, 100% standalone offline single-file HTML5 Canvas explorer (ZERO external CDNs, ZERO remote scripts/fonts, ZERO em dashes `—`) at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/incentre_quad_ray_explorer.html`
- Do NOT overwrite `incentre_fractal_explorer.html` (keep v1 intact!).

## Interactive Features to Implement (Clean Dark Research Aesthetic)
1. **Draggable Outer Quadrilateral `Q = (V_0, V_1, V_2, V_3)` (Experiment A):**
   - Users can directly **click and drag all 4 vertices** of the outer quadrilateral on the main canvas!
   - Quick preset buttons: `Square (90 deg)`, `Rectangle (a=2)`, `Cyclic Heptagon {0,1,2,4}` (attains the 2/4 heptagonal ceiling!), `Rhombus / Kite`, `Trapezoid`, `Non-Convex Dart` (visually flags when diagonal crossing `C` exits the quad!).
   - Optional toggle: **Periodic Half-Turn Tessellation (`3x3` tiles)** showing that EVERY simple quadrilateral (even non-convex!) tiles `R^2` by `180 deg` half-turns around edge midpoints!
2. **Vertex-Ray Sliding Interior Meeting Point `P(t)` (Experiment B):**
   - **Mode 1 — Single-Spoke & Depth-`k` Ray-Shifted Subdivision (`B1` / `B3`):**
     - Slider for ray-shift fraction `tau in [-0.99, +0.85]` (`tau = 0` is pure incentre `I`; `tau -> -1` slides `P` along the chosen vertex bisector toward the exact opposite-edge contact foot `D_j` at `t = -a/(b+c)`; `tau > 0` slides toward the vertex!).
     - Spoke selection rule: `Max-Angle Bisector` (default — visually demonstrating the `2.36 deg -> 43.55 deg` area-starvation cure and `4.8x` vertex-hole reduction!), `Min-Angle Bisector`, `Shared Diagonal Spoke (toward C)`, or `Cyclic Spoke (0->1->2)`.
     - Optional visual overlay showing the **3-spoke Tripod `K_{1,3}`** (`I -> V_0, V_1, V_2`) and opposite-edge contact point `D_j` inside each Gen-0 triangle!
   - **Mode 2 — Iterative Ray-Walk Barycentric IFS (`B2`, `T_{j, lam}(w) = (1 - lam) w + lam e_j`):**
     - Slider for `lambda in [0.05, 0.90]` with snap markers at the exact phase transitions:
       - `lam = 1/3` (`1/(d+1)` zero-hole full covering boundary for `d = 2`!)
       - `lam = 0.4226` (`1 - 3^{-1/2}` area-balance)
       - `lam = 0.50` (exact Sierpinski gasket!)
       - `lam = 0.65` (disjoint Cantor dust!)
     - Live Chaos Game / deterministic points drawn inside each of the 4 quad triangles so the user immediately sees the central barycentre hole open at `lam > 1/3` and disconnect at `lam > 1/2`!
   - **Mode 3 — Multidimensional Slice Panel (`d = 2, 3, 4, 7, 8, 15, 63`):**
     - Clean compact live telemetry / chart tab or side panel displaying the exact all-`d` phase diagram (`lambda_cover = 1/(d+1)`, `lambda_vol = 1 - (d+1)^{-1/d}`, `lambda_gasket = 1/2`, `dim_H(1/2) = log_2(d+1)` highlighting exact integer binary resonances `d = 3, 7, 15, 63`!) + Kleetope conductance `b(d, k)`!
3. **Live Exact Metrics HUD (Recomputed Live as You Drag `Q` or Slide `tau` / `lambda`):**
   - Depth selector `k = 1..6` (auto-capped smoothly for 60 FPS interaction).
   - Live readout: triangle count (`4 * 3^k`), **Count-weighted `E[min]` & `E[max]`**, **Area-weighted `E_area[min]` & `E_area[max]`** (watching area starvation vanish as `tau -> -0.95`!), **Origin / max vertex-hole gap**, **Conformal cotangent 4-point excess** (showing `0` for square/orthodiagonal quads and `> 0` as soon as you drag to a rectangle/general quad!), and **Angle-Simplex Sierpinski Gasket plot** (`Delta_2` ternary inset showing all leaf triangles' angle triples `(alpha, beta, gamma)/pi` + heptagon fixed point `(4/7, 2/7, 1/7)`!).
4. **Verification:**
   - Check JS syntax cleanly (e.g., via `node --check` on extracted script or Python check that HTML parses cleanly, zero external `http://`/`https://` asset URLs, zero em dashes `—`).
   - Write a compact 5-line receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/RECEIPT_EXPLORER_V2.md` with SHA-256 hash.
