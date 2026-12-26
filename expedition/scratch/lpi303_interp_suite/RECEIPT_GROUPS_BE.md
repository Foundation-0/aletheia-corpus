# RECEIPT_GROUPS_BE — LPI-303C Backend

**Verdict: PASS** | **Date:** 2026-12-23 | **Python:** 3.12.16 (`$HOME/.venvs/aletheia-gpu`)

## SHA-256
| File | SHA-256 |
|------|---------|
| `weight_groups.py` | `b00d29795efe9b8116064071235ac0e6852cfb99b13e0db553c3b0148ac1c8d1` |
| `live_interp_server.py` | `c177830d9b2603e9b8a4dcc543945f0c4508efae878adffc4c8e75d2437e116e` |
| `verify_backend_v2.py` | `13135e925e013058c107e85c0c98960479454bb7fdaf1547a1aab243eba3bde4` |
| `hook_engine.py` | `988fe0fe53fdbc3e92995b31e1031ed566aaef69c307a64558cc940b07fb7d11` |

## R4 3-Mode (`verify_backend_v2.py --offline-unit`)
| Mode | RC | Bare Asserts |
|------|-----|-------------|
| `-I -B` | 0 PASS | 0 (all 5 files) |
| `-I -O -B` | 0 PASS | 0 |
| `-I -B -W error` | 0 PASS | 0 |

## HTTP Route Tests (ephemeral port, cleanly stopped)
All 9 `/api/groups*` routes PASS: `GET /api/groups` (+`?model_id`), `POST /api/groups`, `GET/PATCH/DELETE /api/groups/<id>`, `POST /api/groups/<id>/notes`, `PATCH/DELETE /api/groups/<id>/notes/<note_id>`, `GET /api/groups/export?format=json|md` (MD returns `text/markdown` + `Content-Disposition: attachment; filename="weight_cloud_atlas.md"`). CORS: `Access-Control-Allow-Methods: GET, POST, PATCH, DELETE, OPTIONS`. Path traversal → HTTP 400.

## Unit Test Coverage
Fingerprint invariant (order-independent + dedup) PASS · `build_targets` kind aliases (head/mlp/resid/channel/delta) PASS · CRUD + persistence across re-instantiation PASS · geometry-aware centroid summary PASS · 8 path-traversal IDs rejected PASS · multi-note chronological (scale 2.5x KL=0.1423 vs scale 0.0x KL=0.3891) PASS · note update/delete PASS · JSON + Markdown atlas export PASS · `group_id` preserved on hook ops PASS · `group_ids`/`group_names` on `POST /api/capture/save` PASS.

**STRAY_SERVER=FALSE** (test servers on ephemeral ports, all cleanly stopped) · **WEIGHTS_TOUCHED=FALSE** · **EXTERNAL_NETWORK=0** · **APP_DIR_UNTOUCHED=TRUE**
