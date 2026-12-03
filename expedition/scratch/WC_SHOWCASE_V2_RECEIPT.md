# Receipt: `showcase-v2` — `Foundation-0/wc-showcase` v2 Upgrade (Round-03 Big Runs, 14B–31B Scale-Up & Exact-Math Breakthroughs)

- **Timestamp (UTC):** `2026-12-03T14:27Z`
- **Repository:** `Foundation-0/wc-showcase` (`isPrivate=true` verified via `gh repo view`, default branch `main`)
- **Commit:** `6075050b4ff7b1d8b88b1885b476a0b32c02f181` (parent `192e9f7`, pushed fast-forward `192e9f7..6075050 main -> main`)
- **Execution Policy:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` local GPU usage, `$0.00` cloud spend), read-only across all sibling repos (`0` mutations outside `$HOME/Projects/wc-showcase`).

---

## 1. Strict `H4` Boundary Enforcement
- **Gemini (`showcase-v2`):** Owned 100% of data extraction, metric aggregation, Lean theorem parsing (`283` Pure-`Init` theorems across `4` suites), schema design (`wc_showcase.metrics.v2`), `scripts/sync_metrics.py`, `data/metrics.json`, `README.md`, `3x -I` parity checks, headless Chromium CDP verification, `aletheia audit-check`, git push, and GitHub issue signposting.
- **`claude-opus-5-5` (`claude -p --model claude-opus-5-5 --effort high`):** Invoked strictly inside `$HOME/Projects/wc-showcase` under `--restricted --strict-mcp-config --permission-mode acceptEdits --tools "Read,Edit,Write,Glob,Grep" --no-session-persistence --disable-slash-commands` with OS-enforced `chmod 000 scripts/sync_metrics.py` and `chmod 444 data/metrics.json README.md` during execution. Modified ONLY the `5` pure static frontend files (`index.html`, `assets/css/style.css`, `assets/js/app.js`, `assets/js/charts.js`, `assets/js/matrices.js`), reading ONLY sanitized `data/metrics.json` and existing frontend files (`0` ML/RL/quant/interp/HALO code passed).

---

## 2. Deterministic Data & Provenance (`wc_showcase.metrics.v2`)
- **Canonical Payload:** `$HOME/Projects/wc-showcase/data/metrics.json` (`351,698` bytes, `25` SHA-pinned sources, `0` host paths, `0` internal study IDs)
  - `payload_sha256`: `6240ed42f8e176a52e02366201297b03adc4ec752ef213c4db11d6ed6b5f314f`
  - `file_sha256`: `dabadabb42520c4638521a694f7943d9e3f6c2715ee9f3a882cb4789ef26195c`
- **Pinned Sibling Commits (Pathspec-Isolated):**
  - `Foundation-0/wc-opti`: `76fdabce26e2e5b017b5006e325fcc115b220d97` (Round 03 Blinded R2 PASS `0|0|3`, `72/72` mutate, `33/33` Lean `4.36.0`)
  - `Foundation-0/wc-spec`: `dfaac9edc93d18b868ab5117331f155936912acd` (Round 03 Blinded R2 PASS `0|0|5`, `61/61` mutate, `153/153` zero-escape; G2 corpus manifest `sha256:938ba7a16eb4a838...` cross-checked)
  - `Moissanite-Labs/transverse-interp`: `e8dc896e54bd8022aba812b9b4d29d59765db3fa` (`feat/exp-ti-scale-01`, Blinded R2 PASS `0|0|8`)
  - Exact-Math Pure-`Init` Lean `4.36.0` Suite (`250` brand-new theorems + `arXiv:2602.12266v3` exact ceiling): `58/58` `BW16Hadamard.lean` (R3 PASS `0|0|0`), `102/102` `H4Had16Lift.lean` (R2 PASS `0|0|2`), `90/90` `JacobiDoubling.lean` (R2 PASS `0|0|3`), plus `-100.263391 < 104` ceiling audit (`6/6` R5).
- **`3x -I` Bit-Identical Check:**
  - `python3 -I -B scripts/sync_metrics.py --check`: **PASS** (`payload_sha256=6240ed42f8e1...`)
  - `python3 -I -O -B scripts/sync_metrics.py --check`: **PASS** (`payload_sha256=6240ed42f8e1...`)
  - `python3 -I -B -W error scripts/sync_metrics.py --check`: **PASS** (`payload_sha256=6240ed42f8e1...`)

---

## 3. Frontend Verification (Headless Chromium CDP + Hygiene)
- **Headless Chromium CDP (`1440x900` desktop + `390x844` mobile, served over local `http.server`, `0` external CDNs):**
  - `console_errors = 0`, `console_warnings = 0`, `page_errors = 0`, `failed_requests = 0`
  - DOM hygiene: `errEls = 0`, `hasNaN = False`, `hasUndefined = False`, `hasRenderFail = False`
  - Rendered elements: `8/8` Hero KPIs, `7` sections (`overview`, `topology`, `track1`, `track2`, `science`, `ledger`, `team`), `26` SVGs (`25` visible in Judge View, `26` visible in Team Live View), `16/16` interactive tabs exercised (`0` errors), `22` theorem filter buttons + live search exercised (`283` theorems), Trace SHA drawer opened/verified/closed cleanly, Judge ↔ Team toggle verified (`0/106` -> `106/106` `.team-only` elements), `0 px` mobile horizontal overflow.
  - Honest boundaries visibly confirmed: `2`-turn `K=2 REPL` (`53/120`) vs `1`-turn `DeepSeek-V4.1-Flash` (`50/120`) budget qualification (`40/120` matched 1-turn `p@1`, SFT diag `42/120`), `NO_FORCED_BRIDGE` walls (`10` walls), `FALSIFIED_AT_SCALE` badges (`2/3` gates), `G6 HALT_GOODHART` step-3 save, `T2` `6->1` callout, and mandatory energy efficiency disclaimer.
- **Static Hygiene (`aletheia audit-check $HOME/Projects/wc-showcase --safety-scan --include-host-hygiene`):**
  - **`status=PASS`** (`9` files scanned, `0` CRLF, `0` pycache, `0` leaks, `0` syntax errors, `0` bare asserts, `0` JSON errors, `0` safety findings, `0` path findings).

---

## 4. GitHub Signposts & Working Tree Status
- `Foundation-0/wc-opti#1`: https://github.com/Foundation-0/wc-opti/issues/1#issuecomment-7381475705
- `Foundation-0/wc-spec#1`: https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7381476205
- `git -C $HOME/Projects/wc-showcase status --short`: clean (`0` modified/untracked files).
