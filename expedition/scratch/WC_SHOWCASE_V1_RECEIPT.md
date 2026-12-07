# Receipt: `WC-SHOWCASE-V1` — `Foundation-0/wc-showcase` (`isPrivate=true`, Pure UI/UX via `claude-opus-5-5`)

- **Date (UTC):** `2026-12-03`
- **Execution Mode:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` local GPU)
- **Target Repo:** `https://github.com/Foundation-0/wc-showcase` (`isPrivate == true`), branch `main`
- **Commit SHA:** `192e9f7e92e96c4f5ef6ae1fb99129034d28c8bf`
- **Signposts:**
  - `wc-opti#1`: `https://github.com/Foundation-0/wc-opti/issues/1#issuecomment-7374432645`
  - `wc-spec#1`: `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7374433480`
- **Pinned Upstream HALO:** `whitecircle/halo@competition` (`v1.3.0`, `2e91de0e3aab1387d608845ecc3ec119c7924775`)
- **Pinned Source Repositories:**
  - `Foundation-0/wc-opti`: `6000a0313885c1a7f2d9c9df104ea81c6be6ce63`
  - `Foundation-0/wc-spec`: `9395c1f13a44918236ea4fa68b4e70380d667231`

---

## 1. Strict `H4` Separation & Claude Code Provenance

| Component | Authoring Boundary & Provenance |
|---|---|
| **Data Extraction (`scripts/sync_metrics.py` → `data/metrics.json`)** | Authored cleanly outside `claude`; reads only committed verified JSONs & `OptiEquiv.lean` / `VerifyAxioms.lean` from sibling `wc-opti` and `wc-spec`. Deterministic `3x` parity verified (`-I -B`, `-I -O -B`, `-I -B -W error`). |
| **Pure Static Frontend (`index.html`, `assets/css/style.css`, `assets/js/{app,charts,matrices}.js`)** | Authored strictly inside `wc-showcase/` via native `claude -p --model claude-opus-5-5 --effort high --tools Read,Write,Edit,Glob,Grep --allowedTools Read,Write,Edit,Glob,Grep --permission-mode acceptEdits/bypassPermissions` (`Claude Code 2.1.335`), reading `./data/metrics.json` ONLY (`0` Bash tool, `0` sibling repo access, `0` ML/Python/Triton files). |
| **Claude CLI Telemetry** | `model`: `claude-opus-5-5` (`effort=high`), `num_turns`: `30`, `duration_ms`: `1,705,271`, `outputTokens`: `222,028` (`thinkingTokens`: `119,835`), `cacheReadInputTokens`: `4,213,595`, `total_cost_usd`: `$7.8476`. |

---

## 2. File Inventory & `sha256sum` Manifest (`192e9f7e92e9`)

| File | Bytes | `sha256sum` |
|---|---:|---|
| `.gitignore` | `59` | `ca1c9deff8034498bb9d579526ded34604d6794f03a79d9690b4af13bbe80345` |
| `README.md` | `2,953` | `95b1711499db317b724801a0defb561f5d25623db2b8ec37a81ffdd77126009f` |
| `index.html` | `15,180` | `2824236917ccd5c68ac4ddaece34254633035afc5ac938d3ef2e2780d6d2f2e5` |
| `assets/css/style.css` | `54,487` | `e94cfae461ee282a22e4614efb44d556b3d7194290ed680d153ea6d878f39365` |
| `assets/js/app.js` | `79,264` | `62902a0a5f8d22e54294ab95ad74f0ec29ce1061078f2286360ef656c030fb55` |
| `assets/js/charts.js` | `32,280` | `c2a819a63475416323821af5a1ba8b1da5b45cdf90eb3f92919cb1a0658c9748` |
| `assets/js/matrices.js` | `17,251` | `16139bcd9c624251a7803e6b55b06fbd240b02067604d86e6e79be90fbd3d969` |
| `data/metrics.json` | `86,660` | `e61d27405639a8d22aa69645161971f0a0e6c45f71807ae7f923248cbd99a927` |
| `scripts/sync_metrics.py` | `30,006` | `6d9f67942b4061f04f43248c92bc88133b218e1ee0624072a000482be4ba20c2` |

- `data/metrics.json` internal canonical digest: `payload_sha256 = 29a3065a1cbd2aba4c8ab1cc2260eaeed889218e8c41a9bbd1dca893e1dfb98f`

---

## 3. Verification Gates (All Passed Post-Final-Edit)

1. **Deterministic Data Pipeline (`3x` Parity):**
   - `python3 -I -B scripts/sync_metrics.py --check` -> **PASS** (`payload_sha256=29a3065a...`, `file_sha256=e61d2740...`)
   - `python3 -I -O -B scripts/sync_metrics.py --check` -> **PASS** (byte-identical)
   - `python3 -I -B -W error scripts/sync_metrics.py --check` -> **PASS** (zero warnings, byte-identical)
2. **JS & HTML Structural Validation:**
   - `node --check` (`Node v26.13.1`) on `assets/js/charts.js`, `assets/js/matrices.js`, `assets/js/app.js` -> **PASS**
   - HTML5 parser check (`index.html`): `82` unique IDs, `0` broken local asset refs, `0` external CDN dependencies -> **PASS**
3. **Live HTTP + Headless Chromium CDP End-to-End Smoke (`CUDA_VISIBLE_DEVICES=""`):**
   - Ephemeral `http.server` returned `200 OK` on all `6` served assets (`/index.html`, `style.css`, `app.js`, `charts.js`, `matrices.js`, `data/metrics.json`).
   - Headless Chromium (`--headless=new --disable-gpu`) verified:
     - All `8` Hero KPIs rendered live from `metrics.json` (`+30.04%`, `-25.00 GiB`, `-21.96%`, `6.01x`, `4.0x`, `14/14`, `0.0%`, `$4.50`), `9` SVG charts rendered cleanly, `0` standalone `null`/`undefined`/`NaN` text nodes.
     - Interactive clicks verified across all `6` topology nodes (`P1..P5`), Provenance `Trace SHA` drawer, `Judge View <-> Team Live View` toggle, `16` interactive tabs/filters (`8192x1`, `1024x1`, `geomean`, `P2a`, `P2b`, `P3/P1`, `R1-R5` gates, `OptiEquiv` categories), `14/14` theorems, and `4/4` rounds.
     - Desktop (`1440x1080`) topbar unclipped (`01 Overview..06 Team` + `halo@competition v1.3.0`); mobile (`390x844`) `overflowPx=0`; `0` uncaught exceptions, `0` console errors, `0` failed requests.
4. **Safety & Host Hygiene Audit (`aletheia`):**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-showcase" --safety-scan --include-host-hygiene`: **`status=PASS`** (`files_scanned: 9`, `crlf_count: 0`, `pycache_count: 0`, `leak_count: 0`, `safety_findings_count: 0`, `path_findings_count: 0`).
5. **Repo Visibility & Preview:**
   - `gh repo view Foundation-0/wc-showcase --json isPrivate` confirmed **`isPrivate: true`** prior to `git push -u origin main`.
   - Local preview command: `python3 -m http.server 8000` inside `wc-showcase/` (and `?view=team` for Team Live View).
