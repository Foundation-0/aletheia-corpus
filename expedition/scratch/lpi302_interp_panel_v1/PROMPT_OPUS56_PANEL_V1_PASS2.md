ALETHEIA-SCOPE: ui

# LPI-302A Pass 2: Complete & Headless-Verify Interpretability Panel v1 (Claude Opus 5.6)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/`

## CRITICAL PI CONSTRAINT — DO NOT OPEN ANY WINDOW OR BROWSER!
- **NEVER** launch any visible browser window (`xdg-open`, `google-chrome`, `chromium`, `firefox`, etc.).
- **NEVER** leave any background HTTP server running when you exit.

## Already Completed in Pass 1 (DO NOT Rebuild From Scratch — Inspect & Wire Cleanly!)
- `build_panel_bundle.py` (15 KB)
- `panel_provenance.json` (133 KB)
- `app/data/panel_bundle.json` (869 KB)
- `app/js/state.js` (2.3 KB)
- `app/js/data.js` (8.2 KB)
- `app/js/charts.js` (12 KB)
- `app/js/cloud3d.js` (33 KB — check end of file in case it was mid-write at timeout and complete cleanly if needed!)

## Remaining Deliverables (Complete in <= 360 seconds!)
1. Inspect `app/js/state.js`, `app/js/data.js`, `app/js/charts.js`, and `app/js/cloud3d.js` (verify `cloud3d.js` is syntactically complete with `node --check`).
2. Complete the remaining offline-ready, zero-CDN frontend files:
   - `app/js/presets.js` (the 5 Guided Story Presets jumping straight to the 5 real captured phenomena: Backup Circuit Recovery `Paris` L26 H10, SwiGLU Gate Resonance & Hidden Scratchpad, BOS Attention-Sink Shield `8.25×`, Causal vs Diffusion vs Encoder Light Cones/Curvature/RoPE Chirality Flip, and Base-vs-Instruct L15–L20 Ignition!)
   - `app/js/main.js` (wires all 5 synchronized linked perspectives, 3D orbit/zoom/pan + playback transport + Zoom 0–3 wire-rate meter + linked hover/click selection across 3D Chamber, Order-Exchange/Plaquette Atlas, Tangent Light Cone/Leibniz JVP/RoPE Scope, Write-Erase Ledger/Unembedding/Knockout Inspector, and Base-vs-Instruct/Ablation Sandbox!)
   - `app/index.html` & `app/styles.css` (high-craft dark-slate precision scientific instrument aesthetic, responsive, colorblind-safe Viridis/Cividis/Ice-Amber palette, plain-language 1-line orientation headers, ZERO external CDN links, ZERO internal Aletheia jargon IDs like `LPI-*`/`SOP-*`/`CS-*` in visible UI labels!)
3. Write `launch_panel.sh` (`chmod +x`) serving `app/` cleanly on `http://127.0.0.1:8765` ONLY when the user later runs it (do NOT leave it running!).
4. Write & run **`verify_panel_v1.py`** (0 bare `assert`s; explicit `raise AssertionError(...)`; deterministic identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`):
   - Verifies `panel_bundle.json` round-trip fidelity against `panel_provenance.json` / source JSONs (`0` `NaN`/`Infinity`, `0` missing keys),
   - Runs `node --check` on EVERY `app/js/*.js` module (zero syntax errors!),
   - Checks `app/index.html`, `app/styles.css`, and `app/js/*.js` for ZERO external CDN URLs (`https://cdn`, `unpkg`, `fonts.googleapis`, etc.), ZERO broken relative asset links, and ZERO internal Aletheia IDs (`LPI-`, `SOP-`, `CS-`, `EXP-`, `AUDIT-`, `KG-`) in visible UI text,
   - Spins up an ephemeral in-process `http.server` on port `0`, verifies HTTP `200` + valid MIME types + exact byte lengths for `index.html`, `styles.css`, every `js/*.js`, and `data/panel_bundle.json`, and shuts the ephemeral server down before exiting!
   - If headless browser tooling (Playwright/Chromium `--headless`) is already installed, run a quick strictly `--headless` DOM/console-error smoke check (NEVER opening a visible window!) and record `0` console errors; otherwise report `js_syntax + dom_refs + http200` verification cleanly!
5. Write **`PANEL_V1_GUIDE.md`** (concise plain-language guide for the user: what each of the 5 views shows, the 5 guided presets, exact launch command `./launch_panel.sh`, and top 4 iteration levers for Phase 2 co-design) and **`RECEIPT_PANEL_V1.md`** (strictly <= 25 lines: SHA-256 of all deliverables, `panel_bundle.json` size & fidelity check count, JS syntax/HTTP200/headless check verdict, R4 3-mode verifier stdout SHA-256, confirmation that ZERO visible window/browser/daemon was opened or left running, and launch path).
