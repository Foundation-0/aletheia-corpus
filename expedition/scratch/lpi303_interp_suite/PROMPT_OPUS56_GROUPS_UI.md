# LPI-303C-UI — Touch-First Saved Weight Groups, 3D Landmark Pins & Experiment Lab Notebook

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/PROTOCOL_V2_GROUPS.md` FIRST and inspect your existing files (`app/index.html`, `app/styles.css`, `app/js/*.js`, `smoke_suite_headless.mjs`, `verify_suite_v2.py`).

## HARD CONSTRAINTS (ZERO EXCEPTIONS)
1. **PURE FRONTEND / UI SCOPE ONLY (`--scope ui`):** NEVER run `live_interp_server.py`, NEVER import `torch`/`transformers`, NEVER touch any checkpoint or GPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. **DO NOT edit** any backend Python file (`geometry_extractor.py`, `hook_engine.py`, `live_interp_server.py`, `weight_groups.py`, `verify_backend_v2.py`) or anything in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/` or `app/insight/` (keep v1 byte-identical!).
3. **NEVER open any visible browser/GUI window, and NEVER leave any background server or Chromium process running.**
4. **ZERO bare `assert`s** in `verify_suite_v2.py`. ZERO external CDN/network links.

## EXACT FEATURES TO BUILD (TOUCH-FIRST, UNCLUTTERED, EXPERIMENTALLY RIGOROUS)

1. **API Client + Offline `localStorage` Persistence (`app/js/api_client.js`, `app/js/sim_backend.js`, `app/js/groups.js`):**
   - Implement clean clients for all 9 `PROTOCOL_V2_GROUPS.md` endpoints (`GET/POST /api/groups`, `GET/PATCH/DELETE /api/groups/<id>`, `POST/PATCH/DELETE /api/groups/<id>/notes[ /<note_id>]`, `GET /api/groups/export?format=json|md`).
   - In offline/sim mode (when `/api/groups` is not backed by the live server), implement the EXACT SAME `weight_group_v1` schema (including real deterministic SHA-256 fingerprint via `SubtleCrypto` or clean JS SHA-256, `targets`, `summary`, `notes[]`, Markdown/JSON export) persisted in `localStorage` so it works identically offline AND live!
   - When saving a capture (`POST /api/capture/save`), automatically include any active saved `group_ids` & `group_names` touched by current hooks; preserve `group_id` on hook ops!

2. **Tab 1 (`Interp-Interface`) — Clean Touch-First Weight Group & Notebook UX (`>=48px` targets):**
   - Keep the **Weights & Geometry 3D viewport (~72–76% of screen)** crisp and uncluttered!
   - **Save Group Action:** In the Selected Weights section of the dock, add a prominent touch-sized **`Save Group`** button (enabled when `selected.size > 0`). Tapping opens a compact popover/sheet with Name input, optional short Description, 6 high-contrast color swatches (`#f59e0b`, `#22d3ee`, `#a78bfa`, `#34d399`, `#fb7185`, `#60a5fa`), and **`Save`** button.
   - **Saved Weight Groups Section (in the dock, collapsible, scoped to active model):**
     - Each saved group row shows: color dot, **Name**, node count + layer span (`e.g. 24n · L16-L18`), short 8-char SHA-256 fingerprint, **`N notes`** pill, and compact touch buttons:
       - **Tap group name/row:** immediately re-selects the group's **exact** `node_ids` on the 3D cloud (`Replace` or `+ Add` respecting the current selection mode!), highlights them, and tags the active selection with that `group_id` so subsequent hooks & notes know which group is being tested!
       - **Pin/Eye toggle (`pinned_overlay`):** toggles persistent color-coded 3D landmark halos/rings for that saved group right inside `cloud_view.js` so named weight regions stay visibly mapped in 3D space even when deselected!
       - **`Notes` button:** opens a sleek, touch-friendly **Group Lab Notebook Drawer** (slides cleanly over the dock without covering the 3D cloud if possible, or full-height overlay drawer on narrow widths, with big `>=48px` Close button):
         - Header: editable group name & description, exact `node_count`, layer/module breakdown, full/copyable SHA-256 fingerprint, **`Re-select in 3D`**, **`Delete Group`**, and **`Export Atlas (.md / .json)`** buttons.
         - **Log Observation Form:**
           - Toggle checkbox (default ON when a run/hook exists): **`Attach current live run`** — displays a live preview pill of what will auto-attach (`op + value`, `prompt`, `baseline -> steered`, `mean_kl`, `max_ripple_layer`, `capture_id`).
           - Big touch-friendly textarea for observations + 1-tap quick tag chips (`gain-sweep`, `knockout`, `poke`, `solo`, `factual`, `style`, `anomaly`).
           - **`Save Note`** button.
         - **Trial Comparison Timeline (`notes[]`, newest first or filterable by tag):**
           - Each note card shows: timestamp, structured intervention badge (`scale 2.5×`, `scale 0.0×`, `clamp +3.0`, etc.), `KL` & `ripple` badges, compact `Baseline → Steered` token diff snippet, Raz's note text + tags, editable/deletable actions, **1-tap `Re-apply Op`** button (re-selects that exact group's `node_ids` and applies that note's exact `op` & `value` live!), and **`Open Capture`** link if `capture_id` is present!

3. **3D Landmark Rendering (`app/js/cloud_view.js`):**
   - Render subtle, unmistakable color-coded landmark halos/markers for all saved groups with `pinned_overlay: true` (using each group's chosen `color`) without cluttering the weight cloud or hurting frame rate!

4. **Tab 2 (`Interp-Insight`) — Weight-Cloud Atlas & Lab Notes Integration (`app/js/insight_tab.js`):**
   - Add a clean **`Weight Groups & Lab Notes (N)`** toggle/panel right inside Tab 2's top Experiment Source bar so Raz can browse every saved weight group, compare all its logged trials (`gain 2.5×` vs `gain 0.0×` vs `poke`, etc.), export the Markdown/JSON atlas, jump from a note's linked capture into the analytical comparison view, OR click **`Revisit in Interp-Interface ←`** to jump right back to Tab 1 with that exact group selected!
   - **CRITICAL:** Keep `app/insight/` (`lpi302_interp_panel_v1` copy) 100% byte-identical and all `746/746` v1 Insight regression checks PASS!

5. **Verification (`smoke_suite_headless.mjs` + `verify_suite_v2.py` — ALL 3 R4 MODES PASS!):**
   - Extend `smoke_suite_headless.mjs` (both offline AND `--live-url` mode!) to test the full Weight Groups + Lab Notebook workflow:
     - Lasso a weight cluster -> tap **Save Group** (`"Test L16 Cluster"`, color `#22d3ee`) -> verify group appears with SHA-256 fingerprint & exact `node_count` -> clear selection -> **re-select saved group** -> verify exact same `node_count` restored!
     - Apply `Gain 2.5×` -> open **Notes** -> save Note #1 with attached live run context -> apply `Knockout 0×` -> save Note #2 -> verify BOTH contrasting notes render cleanly in the group's timeline with distinct `op`/`value` badges!
     - Test **`Re-apply Op`** on Note #1 -> verify hook updates cleanly to `scale 2.5×`!
     - Toggle 3D landmark pin (`pinned_overlay`) -> test Export Atlas -> switch to Tab 2 (`Interp-Insight`) -> open **Weight Groups & Lab Notes** -> verify `"Test L16 Cluster"` and its 2 notes are visible in Tab 2!
     - Clean up test group in `--live-url` mode (via `DELETE`) so live E2E leaves zero junk groups!
   - Update `verify_suite_v2.py` (keep `0` bare asserts, check all new group API routes in static checks, run all 3 R4 modes sequentially `-I -B`, `-I -O -B`, `-I -B -W error` confirming `RC=0` and byte-identical stdout!).
   - Update `SUITE_V2_GUIDE.md` & `RECEIPT_SUITE_V2_UI.md` (`Verdict: PASS`, updated SHA-256 table, `GUI_OPENED=FALSE`, `STRAY_SERVER=FALSE`, `WEIGHTS_TOUCHED=FALSE`, `EXTERNAL_CDN=0`).
