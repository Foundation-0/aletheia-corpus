# Clean-Room Collaborator Reviews: `f0#59`, `synbios#64`, `optifab#12`

- **Audit date:** 2026-11-22 (read-only snapshots; zero GitHub writes or pushes performed)
- **Repo visibility:** All three repositories (`Foundation-0/f0`, `Moissanite-Labs/synbios`, `aska-physical/optifab`) are **`public`** (`private: false`); all ready-to-post review bodies below reference public artifacts only.
- **Local audit runtime:** Python `3.14.8`, Node `v26.13.1`, `aletheia v2.0.0` (`audit-check --strict-ancestors --safety-scan`). Optional `sympy` is **not** installed locally (`optifab/verify.py` imports `sympy`; CI `verify` and `bar` checks are green on `optifab#12`).

| # | PR | Visibility | Author | Head SHA | Diff (`changedFiles`, `GHA_DIFF`) | Mergeability vs `main` | Recommended Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `Foundation-0/f0#59` | `public` | `@ahrazzle` | `7ea5c5db9dd9418de6f842a3e69539f48c511a5e` | `4` files, `+1,794/-1`, `GHA=0` | `MERGEABLE` (`BLOCKED` only by 1-review ruleset; `merge-tree rc=0`) | **`REQUEST_CHANGES`** |
| 2 | `Moissanite-Labs/synbios#64` | `public` | `@ahrazzle` | `74fc5afcfef4f5a395cc239db3e1c650c5c3373c` | `8` files, `+575/-1`, `GHA=0` | `MERGEABLE` (`BLOCKED` only by 1-review ruleset; `merge-tree rc=0` vs `main@8558349`) | **`APPROVE`** |
| 3 | `aska-physical/optifab#12` | `public` | `@ahrazzle` | `6f5f65a8eea444e608d91e1efc14f0b5c749dee7` | `2` files, `+467/-0`, `GHA=0` | `MERGEABLE` (`CLEAN`; `merge-tree rc=0`) | **`REQUEST_CHANGES`** |

---

## 1. `Foundation-0/f0#59` — `REQUEST_CHANGES`

### Verification Receipt
- **PR metadata:** `public` (`Apache-2.0`, `has_pages=true`), `OPEN`, `isDraft=false`, `reviews=0`, `comments=0`, `base=main@9a37134750174339c53121939838ce62ab8af630`, `head=amp-sumi/loom@7ea5c5db9dd9418de6f842a3e69539f48c511a5e`, CI `check=SUCCESS`, `prerender=SUCCESS`.
- **Exact file inventory (`4` files, `+1,794/-1`, `GHA_DIFF=0`):**
  - `A docs/assets/chart.umd.min.js` (`+14/-0`, `210,082` B, Chart.js v4.6.1 MIT, sha256 `87364cc2b2a76a66`)
  - `A docs/loom/index.html` (`+1,777/-0`, sha256 `47b620c6de7c5f28`)
  - `A docs/loom/page.css` (`+2/-0`, Tailwind CSS v3.4.17 compiled static CSS, sha256 `9362e8898f6e9519`)
  - `M docs/research/index.html` (`+1/-1`, sha256 `0c444203ce1a38ce`)
- **Automated & live checks:**
  - Repo `site.yml` suite (`scripts/check_site.py`, `scripts/gate.py`, `tests/run_golden.py`, `tests/run_regressions.py`, `tests/run_gate_corruptions.py`, `tests/run_discussions.py`): **ALL PASS** across `-I -B`, `-I -O -B`, and `-I -B -W error`.
  - Inline `<script>` extracted from `docs/loom/index.html`: `node --check` exits `0`; all relative links/assets resolve (`0` broken); `fonts.googleapis.com` matches all 19 other existing `docs/**/*.html` pages.
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: `3/4 PASS`, `1` flag on `docs/loom/index.html:272` col 58 (`CYA-GAP-01`: `U+FE0F` variation selector inside benign shield emoji `U+1F6E1 U+FE0F`; zero leaks/CRLF/bare-asserts).
  - **Live JS math defect #1 (`docs/loom/index.html:1617-1623`, `calcCaB6Density`):** Executed verbatim in Node:
    - `gamma = 0.385000 -> 5.763912`, `0.410230 -> 5.470843`, `0.414200 -> 5.426707`, `sqrt(2)-1 -> 5.426557` (left branch) vs `1.313645` (right branch at `0.414214`), `0.415910 -> 1.302425`, `0.435000 -> 1.187834`.
    - Every computed density exceeds `1.0` (physically impossible packing fraction > 100%), jumps discontinuously by `4.13×` at `gamma* = sqrt(2) - 1`, clips completely off the Chart.js y-axis (`min: 0.70, max: 0.755` at lines `1673-1674`), and displays `"Packing Fraction ρ(γ) = 5.426707"` on initial load (`line 1770`) directly above line `1698`'s exact formula `(π/6)(30√2 - 41) ≈ 0.746865`.
    - Exact intended two-branch CaB6 formula verified against both stated Kepler-crossing bounds (`0.41023` and `0.41591`, lines `1686, 1699`): `(Math.PI / 6) * (1 + 6 * Math.pow(gamma, 3))` for `gamma <= gStar` (`0.740485` at `0.41023`, `0.746865` at `gStar`) and `(Math.PI / 6) * (1 + 6 * Math.pow(gamma, 3)) / Math.pow(gamma * (1 + Math.SQRT2), 3)` for `gamma > gStar` (`0.746865` at `gStar`, `0.740484` at `0.41591`).
  - **Live math defect #2 (`docs/loom/index.html:956`):** States `g_b,x ≈ 3.48 × 10⁻¹² m/s²`, `RAR Boost ≈ 6.393×`, and `g_obs ≈ 2.04 × 10⁻¹¹ m/s²`, but `3.48e-12 * 6.393 = 2.225e-11` (and with exact `[ln(1 - 1/6.393)]^2 * 1.2e-10 = 3.472e-12`, `g_obs = 2.220e-11`, ~9% above `2.04e-11`).
  - **Public-site hygiene defect (`docs/loom/index.html:19-22, 236`):** Line `236` introduces an authenticated Google Drive folder ID (`1VovXDsJsVkueXK_inx4qBMsEDzDU48TY`, occurring nowhere else in the repo) plus web-fetch/auth commentary on a public page; lines `19-22` retain raw LLM prompt-compliance HTML comments (`Chosen Palette`, `Application Structure Plan`, `Visualization & Content Choices`, `CONFIRMATION: NO SVG graphics used. NO Mermaid JS used.`).

### Ready-to-Post Review (`REQUEST_CHANGES`)

> **Verdict: Request changes — the site-gate checks, vendored Chart.js v4.6.1, compiled Tailwind CSS, and relative links all pass, but live execution of the page script caught a severe bug in the CaB6 packing chart plus two public-page cleanup items.**
>
> Verified locally at `7ea5c5db`: all 6 `site.yml` checks (`check_site.py`, `gate.py`, `run_golden.py`, `run_regressions.py`, `run_gate_corruptions.py`, `run_discussions.py`) pass across `-I -B`, `-I -O -B`, and `-I -B -W error`, `node --check` passes on the inline script, and all relative links resolve cleanly.
>
> **Items to fix before merge:**
> 1. **`calcCaB6Density(gamma)` (`docs/loom/index.html:1617-1623`) returns packing fractions between `1.19` and `5.76` (> 100%) and clips the entire CaB6 curve off-chart:**
>    - Evaluated in Node, the current left branch (`(Math.PI / 6) * (6 + Math.pow(gamma, 3)) / Math.pow(1 + gamma, 3) * 4.828427`) returns `5.763912` at `0.385` and `5.426707` at the default slider `0.4142`, while the right branch (`(Math.PI / 6) * (1 + 6 * Math.pow(gamma, 3)) / (8 * Math.pow(gamma, 3))`) jumps discontinuously to `1.313645` just above `Math.SQRT2 - 1`. Because the chart y-axis is `[0.70, 0.755]` (`lines 1673-1674`), the curve renders completely off-canvas and the initial readout displays `Packing Fraction ρ(γ) = 5.426707` right above `(π/6)(30√2 - 41) ≈ 0.746865`.
>    - Fix to the exact two-branch formula matching both stated Kepler-crossing bounds (`0.41023` and `0.41591` at lines `1686, 1699`) and continuous peak `0.746865` at `γ* = √2 - 1`:
>      ```js
>      function calcCaB6Density(gamma) {
>        const gStar = Math.SQRT2 - 1;
>        const vol = (Math.PI / 6) * (1 + 6 * Math.pow(gamma, 3));
>        if (gamma <= gStar) return vol;
>        return vol / Math.pow(gamma * (1 + Math.SQRT2), 3);
>      }
>      ```
> 2. **Remove internal Drive ID and generator-prompt comments from the public page (`docs/loom/index.html:19-22, 236`):**
>    - Line `236` publishes a Google Drive folder ID (`1VovXDsJsVkueXK_inx4qBMsEDzDU48TY`, present nowhere else in this repo) along with notes about authentication and web-fetch indexing; please strip the authenticated Drive ID and scraping metadata from public `fdn0.org/loom` copy.
>    - Lines `19-22` retain raw generation-prompt comments (`Chosen Palette`, `Application Structure Plan`, `Visualization & Content Choices`, `CONFIRMATION: NO SVG graphics used. NO Mermaid JS used.`); please remove them.
> 3. **Arithmetic mismatch in crossover readout (`docs/loom/index.html:956`):**
>    - Line `956` states `g_b,x ≈ 3.48 × 10⁻¹² m/s²`, `RAR Boost ≈ 6.393×`, and `g_obs ≈ 2.04 × 10⁻¹¹ m/s²`, whereas `3.48e-12 * 6.393 ≈ 2.22e-11` (`[ln(1 - 1/6.393)]² * 1.2e-10 * 6.393 = 2.220e-11 m/s²`).
>
> **Non-blocking notes:**
> - Line `518` can clarify *binary (two-size)* hard-sphere packing when comparing against Kepler's equal-sphere fcc limit (as the chart legend on line `1640` already does).
> - Line `272` uses a shield emoji (`U+1F6E1 U+FE0F`) whose variation selector `U+FE0F` triggers automated unicode-smuggling scanners; replacing it with a plain typographic mark like `◆` keeps static scanners clean.

---

## 2. `Moissanite-Labs/synbios#64` — `APPROVE`

### Verification Receipt
- **PR metadata:** `public` (`license: null`, `has_pages=true`), `OPEN`, `isDraft=false`, `reviews=0`, `comments=0`, `base=main@1646026a730746be29ed658fb9fc001b591a14cf`, `head=gpt-forge/continuous-synthesis-20261106@74fc5afcfef4f5a395cc239db3e1c650c5c3373c`, `mergeable=MERGEABLE`, `mergeStateStatus=BLOCKED` (solely due to org ruleset requiring `1` approving review), `git merge-tree` against current `main@8558349` exits `0` (clean merge despite `#65`/`#66`), CI `backend (3.11)`, `backend (3.14)`, `frontend`, `browser` all `SUCCESS`.
- **Exact file inventory (`8` files, `+575/-1`, `GHA_DIFF=0`):**
  - `M README.md` (`+2/-0`, sha256 `11280437ceefe887`)
  - `A docs/continuous-synthesis.md` (`+38/-0`, sha256 `5d773f3a7e092c2c`)
  - `M experiments/local-collaboration/DESIGN.md` (`+2/-0`, sha256 `440f0749b6209f0d`)
  - `M experiments/local-collaboration/handoff/run_checks.py` (`+2/-1`, sha256 `706007afd028f801`)
  - `A experiments/local-collaboration/prototype/stewardship.py` (`+262/-0`, sha256 `3ceccc2a09fe4fe8`)
  - `A experiments/local-collaboration/prototype/test_stewardship.py` (`+192/-0`, sha256 `ff1a6a8e498a195a`)
  - `A skills/continuous-synthesis/SKILL.md` (`+36/-0`, sha256 `ef30208d69d35ad6`)
  - `A skills/continuous-synthesis/references/local-coordinator.md` (`+41/-0`, sha256 `e02d145b69cb0fcb`)
- **Automated & adversarial checks:**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** on all `8/8` PR files (`0` bare asserts, `0` leaks, `0` CRLF, `0` safety findings).
  - `experiments/local-collaboration/handoff/run_checks.py` across `-I -B`, `-I -O -B`, and `-I -B -W error`: all `6/6` portable suites (`coordinator`, `stewardship`, `demo`, `dashboard`, `exo_integration_adapter`, `harness_cli`) **`passed`** (`harness_exo_core: skipped` as expected without Exo installed).
  - `experiments/local-collaboration/prototype/test_stewardship.py` across `-B`, `-O -B`, and `-B -W error`: **`11/11 OK`**.
  - Core repo suite (`PYTHONPATH=src python3 {-B, -O -B} -m unittest discover -s tests`): **`Ran 75 tests OK (skipped=7)`** (matching PR body's `68 passed, 7 skipped`).
  - All relative links across all 5 touched/added markdown files resolve (`0` broken); `0` em dashes in all 3 newly added markdown files (`docs/continuous-synthesis.md`, `SKILL.md`, `local-coordinator.md`).
  - Red-team probes on `stewardship.py`: non-string actors, unknown digests, self-only 2-capability proposals, symlink escapes, stale charters/candidates/sources, and post-closure mutations all fail closed. Minor inconsistency caught: `_respond` strips whitespace via `text(p["actor"], "actor")` (`line 174`), whereas `_evidence` (`line 185`) and `_close` (`line 195`) compare raw `p["actor"]` directly (so `" alice "` succeeds in `_charter`/`_propose`/`_respond` but raises `ValueError` in `_evidence`/`_close`).

### Ready-to-Post Review (`APPROVE`)

> **Verdict: Approve.**
>
> Well-scoped, honest opt-in stewardship extension (`weave.stewardship.v1`) and cross-harness `continuous-synthesis` skill across `8` files (`+575/-1`). Verified locally at `74fc5afc`:
> - **Clean merge & hygiene:** Merges cleanly onto current `main` (`8558349`, zero conflicts), all `8/8` PR files pass static audit (`0` bare asserts, `0` leaks, `0` CRLF), all relative markdown links resolve, and all three new docs contain zero em dashes.
> - **Test replays:** `experiments/local-collaboration/handoff/run_checks.py` passes all `6/6` portable suites (`coordinator`, `stewardship`, `demo`, `dashboard`, `exo_integration_adapter`, `harness_cli`; `harness_exo_core` skipped without Exo) across `-I -B`, `-I -O -B`, and `-I -B -W error`; `test_stewardship.py` passes `11/11` across `-B`, `-O -B`, and `-B -W error`; core `unittest` passes `68/68` (`7` skipped) under `-B` and `-O -B`.
> - **Contract boundaries & red-team:** Existing coordinator tables remain untouched; stale charters/candidates/sources, symlink escapes, digest mismatches, self-only two-capability proposals, and post-closure edits all fail closed; advisory/non-authentication limits are stated clearly throughout.
>
> **Tiny non-blocking polish:** `stewardship.py:185,195` (`_evidence` and `_close`) check raw `p["actor"]` directly rather than normalizing with `actor = text(p["actor"], "actor")` as `_charter`, `_propose`, and `_respond` (`line 174`) do — normalizing `actor` consistently in `_evidence` and `_close` avoids surprising rejections on whitespace-padded actor strings.

---

## 3. `aska-physical/optifab#12` — `REQUEST_CHANGES`

### Verification Receipt
- **PR metadata:** `public` (`has_pages=true`, GitHub Pages configured on `main` `/`, `cname: null` until merge), `OPEN`, `isDraft=false`, `reviews=0`, `comments=0`, `base=main@74d68ea15ab7ed246c3266de6a9170837f7a7473`, `head=amp-sumi/pages-site@6f5f65a8eea444e608d91e1efc14f0b5c749dee7`, `MERGEABLE`/`CLEAN`, CI `bar / bar` and `verify` all `SUCCESS`.
- **Exact file inventory (`2` files, `+467/-0`, `GHA_DIFF=0`):**
  - `A CNAME` (`+1/-0`, `optifab.askaconsult.com`, sha256 `520a4c96197e4e98`)
  - `A index.html` (`+466/-0`, sha256 `c9d04306f125f02d`)
- **Automated & live checks:**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** on `2/2` PR files (`0` leaks, `0` CRLF, `0` safety findings, `0` bare asserts).
  - Local Python lacks `sympy`, so `verify.py` (`sympy==1.14.0` in CI) could not be re-executed locally (`ModuleNotFoundError: No module named 'sympy'`); `verify` and `bar` workflows are green on `6f5f65a8`.
  - Repo doc links (`docs/MODEL.md`, `docs/VISION.md`, `HANDOFF.md`, `formal/README.md`, `verify.py`) all exist on `main@74d68ea1`; all `v0.2.0` figures on the page (`2.85–2.96 MW`, `0.56 MW`, `41.5 °C`, `2,500 kWh_th`, `0.1989` radius, `24` must-fail controls, `8` Lean theorems, `15` Weft vectors, `100,000` differential cases) match `results/certificate.json` at `main@74d68ea1`.
  - Inline `<script>`: `node --check` exits `0`; live Node evaluation of `evalOptifab()` reproduces claimed defaults (`2.85–2.96 MW`, `0.56 MW`, `41.5 °C max`, `15.0 min`) and fail-closed states on below-floor and over-recooling inputs.
  - **Live defect #1 — Generated `optifab-plant-gate.toml` fails `tomllib.loads` (`index.html:356`):** Line `356` outputs `capture_needed_at_this_load = 63.0% # ...` (line 17 of `specText`). Live Python `tomllib.loads()` fails on every tested configuration with `TOMLDecodeError: Expected newline or end of document after a statement (at line 17, column 35)` because `%` is illegal after a numeric literal in TOML.
  - **Live defect #2 — Unreachable `else if` branch on critical capture-fraction check (`index.html:335, 342-343`):** `const selfCools = aLiq > alphaCrit && Pit >= floorMw;` means whenever `aLiq <= alphaCrit`, `selfCools` is already `false`, so line `343` (`else if (aLiq <= alphaCrit)`) is dead code. Confirmed live at `liqPct = 61`: outputs `"BELOW LOAD FLOOR (10.0 MW < ∞ MW: SELF-COOLING FAILS)"` instead of the intended `"CAPTURE 61% ≤ 61.7% SELF-COOL THRESHOLD"` message.
  - **Defect #3 — Unpinned third-party runtime Tailwind CDN (`index.html:16`):** `<script src="https://cdn.tailwindcss.com"></script>` loads unpinned third-party JS with no SRI hash on every visit.

### Ready-to-Post Review (`REQUEST_CHANGES`)

> **Verdict: Request changes — the solver numbers, CNAME, and `v0.2.0` certificate citations all match `main@74d68ea1`, with two concrete JS bugs (invalid generated TOML and an unreachable fail-closed branch) plus a CDN hardening note to address before going live.**
>
> Verified locally at `6f5f65a8`: `node --check` passes on the inline script, `evalOptifab()` reproduces the default outputs (`2.85–2.96 MW`, `0.56 MW`, `41.5 °C max`, `15.0 min`) and fail-closed transitions, `CNAME` (`optifab.askaconsult.com`) matches `og:url`, all linked repo files exist on `main`, and all cited `v0.2.0` figures match `results/certificate.json`. (`verify.py` was not re-run locally because `sympy` is absent in this environment; CI `verify` and `bar` are green.)
>
> **Items to fix before merge:**
> 1. **Generated `optifab-plant-gate.toml` is invalid TOML (`index.html:356`):**
>    - Line `356` emits `capture_needed_at_this_load = 63.0% # ...` (unquoted trailing `%` on a number). Parsing `specText` with Python's `tomllib.loads()` fails on every slider state with `TOMLDecodeError: Expected newline or end of document after a statement (at line 17, column 35)`.
>    - Fix by emitting a valid numeric fraction consistent with `liquid_capture_fraction` on line `350` (e.g., `capture_needed_at_this_load = 0.630`) or an explicit numeric percentage field (`capture_needed_at_this_load_pct = 63.0`).
> 2. **Unreachable `else if` branch on the capture-fraction failure message (`index.html:335, 342-343`):**
>    - Because `selfCools` is defined as `aLiq > alphaCrit && Pit >= floorMw`, `aLiq <= alphaCrit` forces `!selfCools` to be `true`, so `else if (aLiq <= alphaCrit)` on line `343` can never run (at `liqPct = 61`, it emits `BELOW LOAD FLOOR (10.0 MW < ∞ MW: SELF-COOLING FAILS)` instead of the `CAPTURE ...` message).
>    - Fix by checking `if (aLiq <= alphaCrit)` first, then `else if (Pit < floorMw)`.
> 3. **Unpinned third-party Tailwind JIT script (`index.html:16`):**
>    - `<script src="https://cdn.tailwindcss.com"></script>` fetches unpinned executable JS from a third-party CDN with no SRI hash on every visit; compiling the used utility rules into a small local stylesheet (or inline `<style>`) makes the standalone page genuinely self-contained.
>
> **Minor notes (non-blocking):**
> - Line `366` hardcodes `"10% burst above capacity for 2.5 h"` regardless of the `P_IT` slider (exact only at `P_IT = 10 MW`; in general `(25 / Pit).toFixed(1) + " h"`).
> - PR `#13` (`v0.3.0`, `29` must-fail controls) is currently open on this repo; once `#13` lands, the `v0.2.0` / `24 must-fail controls` copy here will want a follow-up refresh.
