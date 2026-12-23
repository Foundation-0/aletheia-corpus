# LPI-303C-BE — Persistent Saved Weight Groups & Experiment Lab Notebook Backend

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/PROTOCOL_V2_GROUPS.md` FIRST and implement EVERY schema field, validation invariant, and REST endpoint exactly.

## HARD CONSTRAINTS
1. **DO NOT edit** anything inside `app/` (owned by UI track) or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/`.
2. **Pure Python stdlib only** (`json`, `hashlib`, `os`, `re`, `pathlib`, `datetime`, `threading`, `tempfile`) inside `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Zero `pip install`, zero external network calls.
3. **ZERO bare `assert`s** anywhere in new or modified Python files (must pass R4 `-I -B`, `-I -O -B`, `-I -B -W error`).
4. **NEVER leave any background server running** after tests finish; NEVER touch model weights on disk.

## EXACT DELIVERABLES
1. **`weight_groups.py`** (clean, thread-safe, atomic disk store for `groups/<group_id>.json`):
   - `WeightGroupStore(groups_dir: Path)`:
     - Strict ID validation `^[A-Za-z0-9_-]{1,80}$` (reject path traversal with HTTP 400).
     - Canonical `compute_fingerprint(model_id, node_ids)` = `sha256(f"{model_id}|" + ",".join(sorted(set(node_ids))))`.
     - Canonical `build_targets(node_ids)` parsing `"L<layer>:<kind>:<idx>"` (`head` -> `attn_head`, `mlp` -> `mlp_neuron`, `resid`/`channel` -> `resid_channel`, `delta` -> `delta_mode`) into deterministic sorted `[{"layer", "module", "indices"}]`.
     - Computes `summary` (`node_count`, `layers`, `counts_by_module`, `centroid_xyz`, `centroid_layer_xyz`) using the loaded or cached geometry JSON (`cache/geom_<model_id>.json`) if available (gracefully defaulting centroids to `[0,0,0]` if geometry absent).
     - Full atomic CRUD (`tmp -> os.replace`):
       - `list_groups(model_id=None)` (sorted newest `updated_utc` first),
       - `create_group(model_id, name, node_ids, description="", color="#f59e0b", pinned_overlay=True, geometry=None)`,
       - `get_group(group_id)`,
       - `update_group(group_id, patch, geometry=None)` (preserves `node_ids` + `fingerprint_sha256` unless `node_ids` explicitly updated),
       - `delete_group(group_id)`,
       - `add_note(group_id, text, tags=None, context=None)`,
       - `update_note(group_id, note_id, text=None, tags=None)`,
       - `delete_note(group_id, note_id)`,
       - `export_atlas(model_id=None, fmt="json"|"md")` (returns clean JSON bundle OR crisp human-readable Markdown Weight-Cloud Atlas report grouping every named region, its fingerprint, layer/module summary, and chronological experiment notes!).
2. **Integrate into `live_interp_server.py`**:
   - Add `--groups-dir` CLI arg (default `<suite_root>/groups`), initialize `WeightGroupStore`.
   - Wire ALL endpoints from `PROTOCOL_V2_GROUPS.md`:
     - `GET /api/groups` (supports `?model_id=...`),
     - `GET /api/groups/export` (supports `?model_id=...&format=json|md`; `format=md` returns `text/markdown; charset=utf-8` with `Content-Disposition: attachment; filename="weight_cloud_atlas.md"`),
     - `POST /api/groups`,
     - `GET /api/groups/<id>`,
     - `PATCH /api/groups/<id>`,
     - `DELETE /api/groups/<id>`,
     - `POST /api/groups/<id>/notes`,
     - `PATCH /api/groups/<id>/notes/<note_id>`,
     - `DELETE /api/groups/<id>/notes/<note_id>`.
   - Extend `POST /api/capture/save` to persist optional `group_ids` & `group_names` on saved captures, and preserve optional `group_id` on hook ops inside `hook_engine.py` / `live_interp_server.py` (without breaking any existing behavior!).
   - Make sure `do_PATCH` and `do_DELETE` HTTP methods are cleanly handled in the `BaseHTTPRequestHandler` subclass (alongside `do_GET`, `do_POST`, `do_OPTIONS` with clean `Access-Control-Allow-Methods: GET, POST, PATCH, DELETE, OPTIONS`!).
3. **Extend `verify_backend_v2.py`** (or add `verify_groups_backend.py` called by `verify_backend_v2.py --offline-unit`):
   - Test full CRUD + persistence across store re-instantiation + deterministic SHA-256 fingerprint invariant (order-independent & deduplicated!) + path-traversal rejection + multi-note chronological comparison (`scale 2.5x` vs `scale 0.0x` with structured `context`) + Markdown & JSON atlas export + live ephemeral HTTP round-trip on all 9 `/api/groups*` routes (`GET`, `POST`, `PATCH`, `DELETE`, `export?format=md`) with zero stray server left behind!
   - Run ALL 3 R4 modes of `verify_backend_v2.py --offline-unit` (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm `RC=0` PASS with `0` bare asserts.
4. **Write `RECEIPT_GROUPS_BE.md`** (`<=30L`) with exact SHA-256s of `weight_groups.py`, `live_interp_server.py`, `verify_backend_v2.py`, and exact 3-mode R4 + HTTP route test verdicts.
