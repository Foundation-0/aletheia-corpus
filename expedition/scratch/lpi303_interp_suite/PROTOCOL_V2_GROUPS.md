# LPI-303C — Persistent Saved Weight Groups & Experiment Lab Notebook (`weight_group_v1`)

Extension to `PROTOCOL_V2.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`.
Storage directory on disk: `groups/` (one atomic JSON file per group `groups/<group_id>.json`, persisted cleanly across restarts, zero checkpoint mutation).

## 1. Schema: `weight_group_v1`
```json
{
  "schema": "weight_group_v1",
  "id": "grp_20261223_054500_a1b2c3",
  "model_id": "smollm2-360m",
  "name": "L16-L18 Capital Gate Cluster",
  "description": "High-norm SwiGLU cluster on upper-right cone",
  "color": "#f59e0b",
  "pinned_overlay": true,
  "created_utc": "2026-12-23T05:45:00Z",
  "updated_utc": "2026-12-23T05:48:12Z",
  "node_ids": ["L16:mlp:42", "L16:mlp:108", "L17:head:4"],
  "targets": [
    {"layer": 16, "module": "mlp_neuron", "indices": [42, 108]},
    {"layer": 17, "module": "attn_head", "indices": [4]}
  ],
  "fingerprint_sha256": "<sha256 of canonical model_id + sorted unique node_ids>",
  "summary": {
    "node_count": 3,
    "layers": [16, 17],
    "counts_by_module": {"attn_head": 1, "mlp_neuron": 2},
    "centroid_xyz": [0.31, -0.14, 0.22],
    "centroid_layer_xyz": [0.31, -0.14, 0.03]
  },
  "notes": [
    {
      "id": "note_20261223_054812_9f8e7d",
      "ts_utc": "2026-12-23T05:48:12Z",
      "text": "Gain 2.5x strengthened France/Paris certainty; Gain 0.0x shifted output toward generic article 'the'.",
      "tags": ["gain-sweep", "factual-recall"],
      "context": {
        "op": "scale",
        "value": 2.5,
        "hooks_snapshot": [],
        "prompt": "The capital of France is",
        "baseline_text": " Paris.",
        "steered_text": " Paris, the largest city",
        "mean_kl": 0.1423,
        "max_ripple_layer": 31,
        "tok_per_sec": 1.0,
        "capture_id": null
      }
    }
  ]
}
```
- **Experimental Integrity Invariant:** `node_ids` are deduplicated and deterministically sorted before hashing `fingerprint_sha256 = sha256(f"{model_id}|" + ",".join(sorted(set(node_ids))))`. Any group's exact weight subset is 100% reproducible across sessions, models, and future training-interface sculpting.
- **Note Integrity:** Notes are append-oriented (`POST /api/groups/<id>/notes`), editable/deletable if typo'd (`PATCH` / `DELETE /api/groups/<id>/notes/<note_id>`), and preserve an optional structured `context` snapshot (`op`, `value`, `prompt`, `baseline_text`, `steered_text`, `mean_kl`, `max_ripple_layer`, `capture_id`, `hooks_snapshot`) auto-populated from the current live experiment state!

## 2. REST API Endpoints on `live_interp_server.py` (`127.0.0.1:8766`)
All routes return JSON `{ok: true, ...}` (or `{ok: false, error: "..."}`), reject path-traversal IDs (`^[A-Za-z0-9_-]+$`), and write atomically (`tmp -> os.replace`).
- `GET /api/groups` (optional `?model_id=<id>` query filter) -> `{ok: true, groups: [ ...sorted newest-updated first... ]}`
- `POST /api/groups` -> body `{model_id, name, node_ids, description?, color?, pinned_overlay?}` -> validates `node_ids` non-empty, computes canonical `targets`, `fingerprint_sha256`, `summary` (using loaded/cached geometry if available), saves `groups/<id>.json`, returns `{ok: true, group}`.
- `GET /api/groups/<id>` -> returns `{ok: true, group}` (full record including all `notes[]`).
- `PATCH /api/groups/<id>` -> updates mutable metadata (`name`, `description`, `color`, `pinned_overlay`), updates `updated_utc`, keeps `node_ids` & `fingerprint_sha256` immutable by default unless `node_ids` explicitly passed (in which case recomputes `targets`, `summary`, `fingerprint_sha256`).
- `DELETE /api/groups/<id>` -> deletes `groups/<id>.json`, returns `{ok: true, deleted: id}`.
- `POST /api/groups/<id>/notes` -> body `{text, tags?, context?}` -> appends structured note, updates `updated_utc`, saves atomically, returns `{ok: true, note, group}`.
- `PATCH /api/groups/<id>/notes/<note_id>` -> updates `text`/`tags`, returns `{ok: true, note}`.
- `DELETE /api/groups/<id>/notes/<note_id>` -> deletes note, returns `{ok: true, deleted_note: note_id}`.
- `GET /api/groups/export` (optional `?model_id=<id>&format=json|md`) -> exports the entire Weight Cloud Atlas + Lab Notebook as a clean downloadable JSON bundle or readable Markdown lab report!
- Also extend `POST /api/capture/save` to accept optional `group_ids: [...]` & `group_names: [...]` so saved captures link back to the named Weight Groups tested, and `POST /api/hooks` preserves optional `group_id` on each hook op!

## 3. Touch-First UI Requirements (`Interp-Interface` + `Interp-Insight`)
- **In `Interp-Interface` (Tab 1 — kept crisp & uncluttered, `>=48px` touch targets):**
  1. **Save Current Selection:** When `>=1` weight node is selected (via Lasso, Brush, or Tap), show a prominent **`Save Group`** button right in the selection bar. Tapping opens a compact inline/modal name+color+description form and saves immediately via `POST /api/groups` (and falls back cleanly to `localStorage` when in offline/sim mode).
  2. **Saved Weight Groups Panel (inside the right dock, collapsible):**
     - Lists saved groups for the active model (showing color dot, group name, node count + layer span, short 8-char fingerprint badge, and `N notes` pill).
     - **1-Tap Re-Select:** tapping a saved group selects its **exact** `node_ids` in the 3D cloud (`Replace` or `+ Add`), making it trivial to revisit the exact same weights and compare `0×` vs `1.5×` vs `2.5×` vs `Poke` vs `Solo`!
     - **3D Landmark Pin Toggle (eye/pin icon):** toggles persistent color-coded halo markers for that group right inside the 3D WebGL weight cloud so saved anatomical regions stay visually identifiable even when not currently selected!
     - **Lab Notebook Drawer (`Notes` button):** opens a clean, touch-friendly side/sheet drawer for that saved group showing:
       - Exact group identity (name, editable description, `node_count`, layer/module breakdown, SHA-256 fingerprint, **Re-select in 3D** button, **Export Atlas (.md / .json)** button),
       - **Quick Log Note Form** with an **"Attach Current Live Run"** toggle (pre-fills active `op`/`value`, prompt, baseline→steered text diff, `mean_kl`, `max_ripple_layer`, `tok/s`, and latest `capture_id` automatically!) + big touch text area + quick tag chips (`gain-sweep`, `knockout`, `poke`, `solo`, `factual`, `style`, `anomaly`) + **`Save Note`** button!
       - **Chronological Trial Comparison List:** every saved note rendered as a crisp card showing timestamp, the exact intervention pill (`scale 2.5×` vs `scale 0.0×` vs `clamp +3.0`), `KL` & `ripple` badges, baseline → steered snippet, Raz's note text, and a 1-tap **"Re-apply Op"** button (re-selects that exact group and re-applies that note's exact `op`/`value`!) + **"Inspect Capture"** link if `capture_id` is attached!
- **In `Interp-Insight` (Tab 2):**
  - Adds a clean **"Weight Groups & Lab Notes"** view/drawer inside Tab 2's Experiment Source bar so all saved weight groups and accumulated notes can be browsed, filtered, exported, and cross-referenced right alongside conducted captures and all 5 v1 Insight analytical views!
