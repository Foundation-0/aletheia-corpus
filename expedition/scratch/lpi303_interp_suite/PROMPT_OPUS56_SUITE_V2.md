# LPI-303B — Unified Interp-Suite v2 Frontend (`Interp-Interface` Touch-First Geometric Steering + Preserved `Interp-Insight`)

You are building the **frontend UI** (`app/`) and headless Playwright touch/pointer/UI verification suite for **Interp-Suite v2** in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/PROTOCOL_V2.md` FIRST and follow EVERY endpoint, schema, and touch-ergonomics requirement to the letter.

## HARD CONSTRAINTS (ZERO EXCEPTIONS)
1. **PURE FRONTEND / UI SCOPE ONLY (`--scope ui`):** NEVER import `torch`/`transformers` or load/touch any model checkpoints or GPU. You only build HTML/CSS/JS in `app/`, offline fixture/simulator logic in `app/js/`, and Python/Node headless UI verification (`verify_suite_v2.py`, `smoke_suite_headless.mjs`).
2. **NEVER open any interactive browser/GUI window, and NEVER leave any background server or Chromium process running** when you exit!
3. **100% offline self-contained:** ZERO external CDN links, fonts, or network fetches outside `127.0.0.1`.
4. **DO NOT modify anything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/`** (it is currently being used live by the user!). Copy its proven v1 `app/` assets cleanly into `lpi303_interp_suite/app/insight/` (or modularize cleanly) so Tab 2 (`Interp-Insight`) preserves **100% of v1's functionality, 5 synchronized views, 6 models, and 5 guided stories (18 steps)** WITHOUT any regression!
5. **ZERO bare `assert`s** in `verify_suite_v2.py` (must pass R4 `-I -B`, `-I -O -B`, `-I -B -W error`).

## WHAT YOU ARE BUILDING (TWO FOCUSED TABS IN ONE UNIFIED APP)

### Top Navigation Bar (Minimal, Touch-Friendly `>=48px` height)
- **Tab 1: `Interp-Interface`** (default active tab — clean, uncluttered geometric steering studio!)
- **Tab 2: `Interp-Insight`** (preserved v1 `Transformer flow scope` + live experiment capture selector!)
- Connection pill (`LIVE GPU` green when `/api/health` responds live vs `SIM / OFFLINE` amber when opened statically, with zero broken UX either way!), VRAM readout, and lazy-pause switching (when Tab 1 is active, Tab 2 pauses its `requestAnimationFrame`/WebGL; when Tab 2 is active, Tab 1 pauses!).

### Tab 1: `Interp-Interface` — ONLY Weights & Geometry + Feedback Loop
Keep this screen **laser-focused and visually uncluttered** — NO tangential charts, NO dense tables, NO research-report walls of text! Only two clean zones:

1. **Zone A — Hero 3D Weights & Geometry Canvas (~72–76% of viewport, full WebGL2 + crisp 2D HUD overlay):**
   - Renders real weight-space objects from `/api/geometry` (with rich deterministic built-in fallback fixture if `/api/geometry` isn't up yet or while testing offline):
     - **Attention Heads** (distinct geometric diamond/octahedral glow, color-coded by layer band),
     - **MLP SwiGLU Neurons** (crisp luminous points/spheres in 3D weight space),
     - **Scratchpad / Massive Channels** (ringed beacons),
     - **`Base→Instruct` $\Delta W$ Modes** (when present).
   - **Geometry View Toggle pill** (on-canvas, touch-sized `>=48px`):
     - `3D Weight Cloud` (`xyz` pure SVD geometry) vs `Layered Flow` (`layer_xyz` with depth along Z) + a compact **Layer Slice Range** dual-slider (`L0..LN`) + **Kind Filter pills** (`All`, `Heads`, `MLP`, `Scratchpad`) so touching/lassoing a specific layer band or weight family is effortless!
   - **Live Activation + Causal Overlay right inside the 3D Cloud:**
     - Real-time glowing wave lighting up weight nodes by `node_energies` as each layer executes.
     - **Ghost Baseline Trajectory** (cool translucent silver/cyan ribbon) vs **Live Steered Trajectory** (warm amber/coral ribbon) diverging visually the instant your weights steer the flow!
     - **Selected Weight Cluster** highlighted with crisp halo + active hook badge (`POKE`, `0× KO`, `2.2×`, `SOLO`, `PATCH`).
   - **FIRST-CLASS MULTI-TOUCH + STYLUS INTERACTION (`PointerEvent`, `touch-action: none; user-select: none;`):**
     - On-canvas floating Touch Mode Pill (`>=48px` buttons):
       - **Orbit:** 1-finger drag orbits smoothly; 2-finger pinch zooms + 2-finger drag pans.
       - **Lasso:** 1-finger freehand loop draws glowing selection ribbon on an overlay 2D canvas; on `pointerup`, projects all visible weight nodes to 2D screen space and runs exact point-in-polygon selection! (**Stylus `pointerType === 'pen'` automatically lassos even while in Orbit mode!**)
       - **Brush:** 1-finger drag paints with an adjustable-radius sphere-brush circle selecting all visible weight nodes swept under the finger!
       - **Tap:** tapping any node selects/toggles it (generous `28px` touch radius hit-test).
     - Selection modifier toggle: `Replace` / `+ Add` / `- Sub` + 1-tap `Clear Selection` + `Reset Camera`.

2. **Zone B — Live Feedback Loop & Steering Dock (~24–28% right drawer, collapsible for max canvas space, all controls `>=48px` touch targets):**
   - **1. Model & Prompt Execution:**
     - Model selector (`SmolLM2-360M`, `Qwen2.5-0.5B`, `Qwen3-0.6B-diffusion`, `me5-small`, `Qwen2.5-1.5B Base/Instruct`) + Load button.
     - Prompt input + **Run**, **Pause/Resume**, **Step Token**, **Step Layer**, **Stop**.
   - **2. Token/s Speed Limiter (Pacing Control):**
     - Prominent tactile touch slider + preset chips: **`0.2`, `0.5`, `1`, `2`, `5`, `10`, `MAX` tok/s** + optional **Layer Slow-Mo (`0..250 ms/layer`)**, sending `POST /api/pace` immediately (even mid-generation!) and displaying live `actual tok/s` vs `target tok/s`.
   - **3. Selected Weights Surgical Controls (acts on your Lasso / Brush / Tap selection):**
     - Clear badge: `N nodes selected (layers Lx..Ly · H heads · M neurons)`.
     - **Electrode Poke (`clamp` / `add_vec`)** thick tactile slider (`-3.0 .. +3.0`) + Apply button.
     - **Gain (`scale`)** thick tactile slider (`0.0× .. 3.0×`) + instant 1-tap **`Knockout 0×`** and **`Solo / Isolate`** buttons!
     - **Cross-Patch (`A → B`):** 1-tap `Snapshot Selection (A)` + `Inject Patch (→ B)` button!
     - **Active Hooks List:** compact toggle chips (`on/off`, `×` delete, `Reset All Hooks`) — every change immediately fires `POST /api/hooks` (live mid-generation or instant diff re-eval!).
   - **4. Live Causal Feedback Loop Readout:**
     - **Baseline vs Steered Output Stream:** side-by-side or stacked compact token pills where diverged tokens glow amber/coral so you immediately see the exact moment your intervention bent the output!
     - **Top-5 Next-Token Probability Diff Bars** (`Baseline` ghost bar vs `Steered` live bar + numeric `KL` readout).
     - **Per-Layer Downstream Causal Ripple Strip:** crisp mini horizontal bar/sparkline across layers `0..N-1` showing `|h_steered - h_baseline|` propagating downstream from the exact layer(s) you touched!
     - **One-Tap Handoff Button:** **`Save & Open in Interp-Insight →`** (calls `POST /api/capture/save`, switches cleanly to Tab 2, and opens that saved experiment inside `Interp-Insight`!).

### Tab 2: `Interp-Insight` — Preserved v1 + Direct Capture Ingestion
- Mounts the complete v1 `Transformer flow scope` (copy v1 `app/data/panel_bundle.json` and v1 JS/CSS cleanly so zero v1 files are edited, and wrap v1 cleanly inside Tab 2 with a shared `data` / `capture` bridge!).
- Adds a compact top **"Experiment Source"** bar inside Tab 2:
  - `Pre-Captured Reference Suite (6 Models · 5 Stories)` (default v1 experience, 100% preserved!)
  - **`Conducted Interface Experiments (<count>)`** dropdown populated from `GET /api/captures` (plus local session captures in offline/sim mode).
  - When a conducted experiment is selected, displays a crisp **Experiment Comparison View** seamlessly integrated into `Interp-Insight`: exact `hook_program_v1` interventions applied, Baseline vs Steered 3D trajectory overlay, per-layer KL & causal ripple profile, head/SwiGLU/scratchpad metrics, logit-lens comparison, AND a 1-tap **"Reload Hooks into Interp-Interface ←"** round-trip button!

## Built-In Offline Interactive Simulator (`app/js/sim_backend.js`)
If `/api/health` is unavailable (e.g. static preview or standalone headless smoke test), `sim_backend.js` seamlessly runs a **deterministic, mathematically faithful local simulation** of the exact `PROTOCOL_V2.md` contract (loading real `demo_geometry_smollm2.json` if present, otherwise deterministic synthetic weight geometry matching SmolLM2 dimensions, honoring real `tok_per_sec` pacing, responding to real Lasso/Brush/Tap hook edits with real geometric ripple propagation & logit-KL shifts, saving captures in memory, and handing them straight into Tab 2 `Interp-Insight`!). When the live Python server on `127.0.0.1:8766` IS running, the frontend automatically talks to real `/api/*` + `/api/events` SSE!

## Verification & Deliverables (ALL STRICTLY HEADLESS!)
1. **`verify_suite_v2.py`** (ZERO bare `assert`s; passes `-I -B`, `-I -O -B`, `-I -B -W error` identically):
   - Verifies all app files exist, zero external CDN/URLs, v1 `lpi302_interp_panel_v1` directory untouched, `PROTOCOL_V2.md` API endpoint strings present in frontend client, runs `smoke_suite_headless.mjs`, checks `0` stray processes & port cleanup.
2. **`smoke_suite_headless.mjs`** (Playwright headless Chromium, ephemeral localhost port, clean teardown):
   - Tests **Tab 1 (`Interp-Interface`)**:
     - WebGL2 3D weight cloud renders with non-zero canvas size,
     - Synthetic **PointerEvent 1-finger orbit**, **2-finger pinch zoom**, **freehand Lasso polygon selection** (verifying `selectedCount > 0`), **Stylus (`pointerType='pen'`) auto-lasso**, **Brush selection**, and **Tap selection**,
     - Touch target check (verifying primary steering buttons `>=44px`),
     - **Speed Limiter (`tok_per_sec` slider & preset chips)**, **Pause / Step Token / Step Layer**,
     - **Poke / Gain / Knockout / Solo / Cross-Patch** hooks add to active hook stack and visibly shift live KL & downstream ripple,
     - **Save & Open in Interp-Insight →** switches to Tab 2 and loads the newly saved capture!
   - Tests **Tab 2 (`Interp-Insight`)**:
     - Verifies v1 regression check: all 5 views, 6 models, 5 guided stories (18 steps) still render with `0` empty canvases/charts,
     - Verifies switching back and forth between Tab 1 and Tab 2 cleanly pauses/resumes without errors,
     - `0` console errors, `0` uncaught page errors, `0` failed/404/external requests, `0` stray processes!
3. **`SUITE_V2_GUIDE.md`** (plain, concise human guide covering both tabs, touch/stylus gestures, speed limiter, surgical controls, and future training-interface compatibility).
4. **`RECEIPT_SUITE_V2_UI.md`** (`<=45L` with exact SHA-256 table, 3-mode R4 results, headless touch+UI smoke test counts, and explicit `GUI_OPENED=FALSE`, `STRAY_SERVER=FALSE`, `WEIGHTS_TOUCHED=FALSE`, `EXTERNAL_CDN=0`).
