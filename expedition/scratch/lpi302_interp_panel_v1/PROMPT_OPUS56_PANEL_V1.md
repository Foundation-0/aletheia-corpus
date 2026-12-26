ALETHEIA-SCOPE: ui

# LPI-302A: Build & Headless-Verify Interactive Interpretability Panel v1 (Claude Opus 5.6 · Pure Frontend UI)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/`

## CRITICAL PI CONSTRAINT — DO NOT OPEN ANY WINDOW OR BROWSER!
The user is temporarily away and explicitly instructed:
> *"create a first version of the interpretability panel. we need a starting point to iterate from. i will be gone for a bit so dont open it waiting for my review, i will tell you when to open it on my return."*

- **NEVER** run `xdg-open`, `google-chrome`, `chromium`, `firefox`, `open`, or any desktop/GUI window launcher.
- **NEVER** leave a background HTTP server daemon running when you finish.
- Instead, build a complete, self-contained, offline-ready web application in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/app/` + a clean one-command `./launch_panel.sh` (which starts a local Python HTTP server on `127.0.0.1:8765` and prints the URL ONLY when the user later runs it), and verify everything **strictly headlessly**!

## Pre-Captured Static JSON Data Packs to Visualize (Read-Only Pure Data — ZERO Python ML/Torch Code!)
Inspect the exact JSON schemas of these ALREADY-CAPTURED files first (read cleanly via tiny bounded `jq`/Python schema inspection so every single chart & 3D coordinate binds 100% faithfully to REAL captured numbers — ZERO fabricated/mock data!):
1. **7-Lens Live Flow & 3D Weight-Cloud Geometry (`LPI-299`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi299_live_flow_viz/TELEMETRY_SCHEMA_V1.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi299_live_flow_viz/weight_cloud_geometry.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi299_live_flow_viz/sample_capture_3prompts.json`
2. **4 Novel Instruments & Joint Ablation Telemetry (`LPI-300`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/showcase_gui_stream.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/EMPIRICAL_FINDINGS_AND_ARCH_OPTIMIZATIONS.md` (Section C: GUI Co-Design Palette!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/joint_smollm2-360m.json` & `joint_qwen2.5-0.5b.json`
3. **Deep Fundamental-Layer Gap Telemetry (`LPI-301B` — 6 Checkpoints!):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_neon_interp_gaps/neon_deep_gui_stream.json` (`201 KB`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_neon_interp_gaps/deep_gap_findings.json` (`1.1 MB` — extract a compact, lossless UI data bundle `app/data/panel_bundle.json` containing the exact real multi-model metrics!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_neon_interp_gaps/FINDINGS.md`

## Design Philosophy & Aesthetic Excellence
You are designing a **high-craft scientific instrument** (think aerospace telemetry deck meets precision physical-optics microscope — dark slate/obsidian glass canvas, razor-sharp typography, colorblind-safe perceptual colormaps [Viridis / Cividis / diverging Ice-Amber], crisp hairline grids, responsive spatial layout, zero neon-cyberpunk clutter, zero broken external CDN dependencies — 100% offline self-contained HTML5 + CSS + ES6 Modules + native WebGL2/Canvas3D & Canvas2D!).

Design for **human intuition and iterative co-design**:
- Every view must answer a concrete plain-language question in 1 line at the top (so a human immediately grasps *what* they are looking at without memorizing jargon!).
- Include a compact **Guided Story Presets** bar at the top that jumps the entire cockpit straight to the 5 most dramatic real phenomena captured in our data:
  1. **"Backup Circuit Recovery (`Paris` L26 H10 Knockout)"** — Watch `"Paris"` surge at L28, get knocked out to `"the"` when L26 H10 is ablated, then recover at L31 via backup pathways.
  2. **"SwiGLU Gate Resonance & Hidden Scratchpad"** — Watch attention writes concentrate into a low-rank cone driving nonlinear MLP resonance while `42–59%` of massive residual channels hide in the bottom-10% unembedding scratchpad.
  3. **"BOS Attention-Sink Shield (`8.25×` KL Rescue)"** — Toggle position-0 protection on `Qwen2.5-0.5B` L1 and see KL collapse `2.941 -> 0.356` while safe parallel blocks sweep `80/80` depth-matched controls.
  4. **"Causal vs Diffusion vs Encoder Light Cones & Curvature"** — Click any token to compare `me5-small` (`6.65×` content spread, `3.22×` Interaction Plaquette curvature, `77.5%` QK routing) vs causal decoders vs `Qwen3-0.6B-diffusion` (drag the **Denoising Unmasking Slider** + toggle **RoPE `α=1 -> 0` Chirality Flip** `+0.54 -> -0.43`!).
  5. **"Base vs Instruct Ignition (`Qwen2.5-1.5B` L15–L20)"** — Flip between **Prose (dormant: `-2.8%`)** and **Instruct (L15–L20 ignition: `+18.4%` lateral, `+13.5%` plaquette, `+0.580` attn survival)** over high-rank orthogonal-complement weight deltas (`eRank 911–1,094`, rank-`2.66` embed key).

## Five Synchronized Interactive Perspectives (Linked Cross-Filtering!)
1. **3D Weight-Cloud & Live Data-Flow Chamber (Interactive WebGL2 / 3D Canvas — 60 FPS):**
   - Orbit (drag), zoom (wheel), pan (right-drag), reset camera, camera presets (`Isometric`, `Top-Down`, `Layer Axis`).
   - Renders the real 3D projected weight-cloud geometry (`weight_cloud_geometry.json` + `neon_deep_gui_stream.json` 3D basis `var3=0.7473`) as a translucent depth-cued point cloud, with **live luminous token-state filaments** flowing through layers `0 -> L-1`, pulsing nodes sized by write magnitude / SwiGLU gate activity, color-mapped by chosen channel (Layer Depth, Reactive Gain, Order-Exchange Error `|R_M|/|Δh|`, Plaquette Curvature, or Unembedding Scratchpad vs Logit-Active Band!).
   - Playback transport bar: **Play / Pause / Step Layer / Scrub Layer (`0..L-1`) / Scrub Token (`0..T-1`) / Speed (`0.25x..4x`) / Zoom Level (`Macro 0` -> `Forensic 3`)** showing exact live wire-rate budget (`1.12 -> 32.88 KB/tok ΔINT8`).
2. **Order-Exchange & Interaction Plaquette Atlas (`[Layer × Token]` Linked 2D Matrix):**
   - Toggle smoothly between **Order-Exchange Error (`FM(FA h) - FA(FM h)`)**, **MLP Sensitivity vs Random / Cross-Token Null**, and **Concept 5 Interaction Plaquette 3-Body Curvature**.
   - Hovering or clicking any `(layer, token)` cell highlights the exact node & filament in the 3D Chamber and opens a crisp numeric readout (exact value, matched-null baseline, ratio, parallelizability tag, and BOS-sink protection impact).
3. **Tangent Light Cone, Leibniz 3-Way JVP & RoPE Flow-Arrow Scope:**
   - Click any source token `s` to inspect exact forward-mode JVP spread `F[t, s]` across targets `t`, decomposed cleanly into **`J_res` + `J_V` + `J_QK`** bars + V–QK cosine coherence!
   - Dedicated **Model Switcher** (`SmolLM2-360M`, `Qwen2.5-0.5B`, `Qwen3-0.6B-diffusion`, `me5-small`, `Qwen2.5-1.5B Base`, `Qwen2.5-1.5B Instruct`) + **Diffusion Denoising Mask Slider (`p = 0.0 -> 0.75` & iterative unmasking)** + **RoPE `α=1` vs `α=0` Toggle** showing Flow Arrow reversal live!
4. **Write-Erase Ledger, Unembedding Scratchpad & Causal Knockout Inspector:**
   - Interactive `(2L+1) × (2L+1)` Write-Erase survival Gram matrix (highlighting `me5-small`'s 4-way LN1 shrinkage decomposition so the user sees raw `-0.40` split cleanly into `-0.519` LN1 shrink vs `+1.269` true post-LN attention!).
   - Interactive **Logit-Lens Top-5 Trajectory & L26 H10 Knockout vs Normal Diff** (`France` `"Paris"` recovery, `Algebra` negative reactive damping, `Horse` L20 damping).
   - **Unembedding Singular Spectrum Strip** showing the bottom-10% scratchpad energy (`35.9–51.8%`) vs top logit-band survival.
5. **Base-vs-Instruct Delta & Architecture Optimization Sandbox:**
   - Layer-by-layer chart of `Qwen2.5-1.5B` Base vs Instruct weight-delta energy (`88.9%` MLP, `0.01%` RMSNorm, `2.82%` rank-2.66 embed key), Haar anti-alignment (`0.06–0.60×`), and Prose-vs-Instruct activation jump at L15–L20.
   - Interactive **Ablation Evidence Ledger** showing real measured results (NOT fake predictions!) for Selective Parallel Blocks (`80/80` depth-matched wins with BOS protection vs `L1` collapse without) and BD3LM Directional Cuts (`39/40` wins at `k=7`, honest kill at `k=21`).

## Build Architecture & Strict Headless Verification
1. Write a clean build/bundle script `build_panel_bundle.py` (deterministic, offline, read-only on source JSONs) that packs only the exact needed real measurements from `lpi299`, `lpi300`, and `lpi301` into `app/data/panel_bundle.json` (target compact size ~300–900 KB so initial page load is instant <100ms, 100% real verified numbers, ZERO synthetic filler!).
2. Build `app/index.html`, `app/styles.css`, and modular ES6 JS files (`app/js/main.js`, `app/js/cloud3d.js`, `app/js/charts.js`, `app/js/state.js`, `app/js/presets.js`) with zero external network dependencies (100% offline!).
3. Write `launch_panel.sh` (`chmod +x`) that serves `app/` on `http://127.0.0.1:8765` ONLY when invoked later by the user (and NEVER invoke it as a lingering daemon now!).
4. Write & run **`verify_panel_v1.py`** (R4-clean: `0` bare `assert`s, passes `-I -B`, `-I -O -B`, `-I -B -W error`):
   - Validates `panel_bundle.json` schema, zero `NaN`/`Infinity`, exact round-trip checksum checks against source JSONs (`lpi299`, `lpi300`, `lpi301`) proving 100% real data fidelity,
   - Runs `node --check` on every JS file (if `node` is installed),
   - Checks `index.html` & CSS/JS for zero external CDN URLs (`https://cdn`, `unpkg`, `fonts.googleapis`, etc. — 100% offline-clean!), zero broken relative paths, zero internal Aletheia jargon IDs (`LPI-*`/`SOP-*`/`CS-*`) in visible user-facing UI labels,
   - Starts a brief in-process ephemeral `http.server` on port `0` inside `verify_panel_v1.py`, fetches `index.html`, `styles.css`, all JS modules, and `data/panel_bundle.json` over localhost HTTP 200, verifies MIME types & byte integrity, and shuts the ephemeral server down cleanly before exiting!
   - If headless Playwright/Chromium is available in the environment, optionally run a 5-second headless console-error check (strictly `--headless`, ZERO visible window, clean exit!) — if not installed, verify JS/HTML/DOM structure cleanly with `node` / Python HTML parser and report honestly!
5. Write **`PANEL_V1_GUIDE.md`** (plain-language `apros` guide for the user explaining what each view shows, how the 5 guided story presets work, how to launch `./launch_panel.sh` when ready, and concrete iteration knobs for Phase 2 co-design) and **`RECEIPT_PANEL_V1.md`** (strictly <= 25 lines with SHA-256 of all deliverables, `panel_bundle.json` size & fidelity check count, R4 3-mode verifier SHA-256, confirmation that ZERO browser/window/daemon was opened or left running, and launch command).
