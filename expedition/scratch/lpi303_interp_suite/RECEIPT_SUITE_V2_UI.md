# Interp-Suite v2 + Saved Weight Groups & Lab Notebook — UI Verification Receipt

- **Date (UTC):** 2026-12-23
- **Verdict:** `PASS`
- **UI Author Model:** `claude-opus-5-6` (`--scope ui --fail-on-fallback`, pure Opus 5.6 across initial build, `LPI-303C` groups/notebook pass, and live-parity `isolate` + HTTP keep-alive fix)
- **Backend Author Models:** `@neon-interp-engine` (`gemini-4-neon-xhigh`, core engine) + `vibe/mistral-5-0-flash` (`RECEIPT_GROUPS_BE.md` `bbedb116cb3f`, 9 `/api/groups*` REST routes + atomic persistence)
- **Strict H4 Separation:** `TRUE` (zero Claude edits to PyTorch/backend Python; UI-only JS/HTML/CSS/guide/headless test)
- **GUI Opened:** `FALSE` (left closed per user pre-reboot request)
- **Stray Server / Browser Processes:** `0` (`STRAY_SERVER=FALSE`)
- **Pycache:** `0` (`PYCACHE=0`)
- **Disk Weights Unmodified:** `TRUE`

## Verification Summary
1. **Offline R4 3-Mode Parity (`verify_suite_v2.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **Stdout SHA-256:** `b9980ea284b8877f16878683dd48ec6ee734369ace8c4024e83f3b3606aa1ad7` (`MATCH=YES`, 3/3 identical)
   - **Checks:** `98/98 PASS`
     - `v1`: 16/16 original `lpi302_interp_panel_v1` files untouched; `app/insight/` byte-identical
     - `static`: 10 suite files + 9 v1 files, `0` remote addresses, `0` bare asserts, `13` core API routes + `9` weight-group routes
     - `data`: `2,576` real SmolLM2 weight nodes + real live capture (`mean_kl=0.2524`)
     - `groups`: browser SHA-256 fingerprint matches Python `hashlib` across arbitrary node orders
     - `suite`: `63/63` headless Playwright checks PASS (`0` console/page errors, `0` failed/outside requests), including both `isolate_all_heads_is_noop` and `isolate_strict_subset`
     - `Interp-Insight`: `5` stories, `18` steps, `113` control presses, `746` graphics checked (`0` empty, `0` errors)
     - `cleanup`: `0` processes left, port closed
2. **Live PyTorch End-to-End (`run_live_e2e_test.sh` vs real `SmolLM2-360M` on `127.0.0.1:8779`):**
   - **Exit Code:** `LIVE_E2E_RC=0` (duration `1m17s` on CPU float32)
   - **Live E2E JSON Log SHA-256:** `501cc50f3d0eba132acbec003b79be96e8d2e16188d908b3a5b553ac6d9b6695`
   - **Checks:** `60/60 PASS`, `failed_checks=[]`, `errors=[]`, `failed_req=[]`, `outside=[]`
   - **Verified Live-Parity Fixes Caught by E2E:**
     - `app/js/sim_backend.js`: scoped `isolate` per `(layer, module)` to match real `hook_engine.py` (isolating 100% of a slice's `attn_head` nodes is an exact no-op on both sim and live; strict subset isolates properly).
     - `app/js/api_client.js`: drain `/api/groups` probe body + omit body on `DELETE` requests to prevent HTTP/1.1 keep-alive connection corruption.
     - `smoke_suite_headless.mjs`: explicitly tests both `isolate_all_heads_is_noop` (75/75 heads) and `isolate_strict_subset` (layer-splitting head subset), plus full Saved Weight Groups + Lab Notebook + 3D Landmark Pin + Tab 2 Atlas + Reload Persistence + Clean Delete round-trip.

## Final Artifact SHA-256 Digests
| File | SHA-256 |
|---|---|
| `app/index.html` | `128356cc383d8ac7711b915c457303f8faed9e138147a6f8ef07143023d57445` |
| `app/styles.css` | `b1bb07e20e9cc228fb684f7b4b9ea982a5916d9068b01f6129dbc083a35c9f96` |
| `app/js/api_client.js` | `d37594d184574dee39661cdfcd19bcab47ccc57d12d5c8f00994d7b8ce5b0862` |
| `app/js/charts.js` | `d823734115a6ae26ab868215c4f608d69bf6739c4de6b8b3ab513674be61252a` |
| `app/js/cloud_view.js` | `526a0c82787e3a4ad569e3d8281a8dced8bfe26df982f4f2425cd8fadff6ca01` |
| `app/js/groups.js` | `3efcbcd9129c734995a77ccf02f293e6de4e125582cc3d4b9c3b4947a7dc2cbe` |
| `app/js/insight_tab.js` | `1fcc013254b8de5fd6019016cf2f25f695cc79849e430a5809b0593252ac51a9` |
| `app/js/main.js` | `15bb2ca5f5c2cf9e8dc2fbacffe0d1f433eeb078080f6db36aa724299cac4292` |
| `app/js/notebook.js` | `8ba3aa1d453eb2f08f61e1ebe00f057f8557bc2f1ee5023598a600a267f4dc6c` |
| `app/js/sim_backend.js` | `74b77eee506ce7474a36fde3058a44b53968e92694972714a05c0eb1814e15c1` |
| `smoke_suite_headless.mjs` | `91d5a58b9a53b041f126031c9c34253b29cd87f508fd126b9c213c80039a1bff` |
| `verify_suite_v2.py` | `ef7e51fbe3833f13117433a5a7e66f55adb1984937ed7be5fddb55d6606dab72` |
| `run_live_e2e_test.sh` | `68e0fda14b97a820175199de8cca84abc9a3076218f65dc8c095bff8f258c643` |
| `SUITE_V2_GUIDE.md` | `8231a33de48e0d7f66c4dd2fe96cde52109f448e20b8bfee6338b249ea166dc7` |
| `PROTOCOL_V2.md` | `77496f86dfca74d58d82bfe71183c045c3d4945526a1a2278e78cec3ece856e8` |
| `PROTOCOL_V2_GROUPS.md` | `d748fac5abf33710b6d2f9281f9a2c05e7ff13a55aa47a60d28aea9474d4bb76` |
| `weight_groups.py` | `b00d29795efe9b8116064071235ac0e6852cfb99b13e0db553c3b0148ac1c8d1` |
| `live_interp_server.py` | `c177830d9b2603e9b8a4dcc543945f0c4508efae878adffc4c8e75d2437e116e` |
| `hook_engine.py` | `988fe0fe53fdbc3e92995b31e1031ed566aaef69c307a64558cc940b07fb7d11` |
| `geometry_extractor.py` | `a2e60591f0476f28600e544b5ba510840872436fbe460888d7e725146a21257d` |
| `launch_suite.sh` | `b58209b2223cfb8a6f3fdb6f6c7f7d19a8b4fd416270cdc0f331076b045e3e4b` |
| `verify_backend_v2.py` | `13135e925e013058c107e85c0c98960479454bb7fdaf1547a1aab243eba3bde4` |
