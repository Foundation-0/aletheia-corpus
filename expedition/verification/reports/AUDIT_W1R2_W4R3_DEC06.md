# Blinded 2-Arch H4 Sign-Off Report — `W1` R2 (`SPRINT-P1-1`) & `W4` R3 (`W4R2-P1-1`)

- **Audit ID:** `AUDIT-W1R2-W4R3-DEC06`
- **Date (UTC):** `2026-12-06T07:51Z`
- **Auditor:** `council-w1r2-w4r3` (`#7037`, `SOP-11` / `SOP-17` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, `<500 MiB` budget, study targets untouched read-only)
- **Audited Targets:**
  1. **`W1` R2 (`$HOME/Projects/expedition/studies/astra_weight_space_dec05/`):** `W1` Pure-`Init` Lean + Python compiler deliverables (`WSCompilerCert.lean` `57,713 B` `sha256:bdef8877f6f7698b3c9559215f96c0aabe5962c7094891ea6242006660db3a9a`, `VerifyAxioms.lean` `4,180 B` `sha256:f94fe1ed3e835607bed55dcdf85cc25526234ddcd63784411a758818b3865696`, `w1_ws_compiler.py`, `test_w1_ws_compiler.py`, `w1_results.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`), `$HOME/Projects/expedition/scratch/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md` (`16,667 B`, `sha256:1753a06ecdbcd427a1e20c83d16d1597e453efca6104ae84b245b1cdf9f27674`), and `$HOME/Projects/expedition/scratch/W1_W4_P1_CLOSURE_RECEIPT.md` (`5,139 B`, `sha256:8383dfecc045548eb4ef5f0641723cf03d6f31a5ce35e25f3890083b82bbb6a9`); `15/15` Sprint SHA-256 verified (`0` mismatches, confirming `W2/W3` untouched since R1 `BLINDED_PASS`; `0` `.lake/`, `PYCACHE=0`). *(Note: mission tag `studies/astra-ws-sprint/w1_ws_compiler/` resolves on disk to `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.)*
  2. **`W4` R3 (`$HOME/Projects/expedition/studies/astra-ws-wave2/w4_cwc_siliquant/`):** `9` W4 package files (`CWCSiliQuantCert.lean` `77,961 B`, `VerifyAxioms.lean` `6,099 B`, `w4_cwc_siliquant.py`, `test_w4_cwc_siliquant.py`, `w4_results.json`, `W4_DEVIN_RECEIPT.md`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`) + `$HOME/Projects/expedition/studies/astra-ws-wave2/STAGE1_REPORT.md` (`13,883 B`, `sha256:2c07e0fc2a46e44a2fb8fdc21a08c0269fc9f597fdb62e71ca757b9abec0132a`), `STAGE1_VERDICT.json` (`9,952 B`, `sha256:6bd022b3451f6f137ed2fb35eba02158fe12ad89f7aab463e031ece06af524f6`), and `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE2_RECEIPT.md` (`13,445 B`, `sha256:f310c1fddfc376fb409f9eee4324cf4269aa9ecdd48e498435934b10ac6dcf1b`); `29/29` Wave-2 SHA-256 verified (`0` mismatches, `0` `.lake/`, `PYCACHE=0`).
- **Council Sign-Off Verdicts:**
  - **`W1` R2 (`SPRINT-P1-1`): `BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 2`)** — `SPRINT-P1-1` is **CLOSED** via `13` newly proved unconditional Pure-`Init` `CSR.WellFormed` theorems (`106 -> 119` literal `[]`, `leanchecker --fresh RC=(0,0)`) in `WSCompilerCert.lean` and synced `ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md`.
  - **`W4` R3 (`W4R2-P1-1`): `BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 6`)** — `W4R2-P1-1` is **CLOSED** cleanly across `STAGE1_REPORT.md:25,30` and `ASTRA_WS_WAVE2_RECEIPT.md:24` (`minimum d_E^2 = 8` across `{8, 10, 12, 14, 16, 24}` vs full-sign `minimum d_E^2 = 4` across `{4, 8, 10, 12, 14, 16, 20, 24}`), matching `CWCSiliQuantCert.lean` (`162/162 []`), `STAGE1_VERDICT.json`, and an exhaustive host check across all `2,956,112` pairs, with zero regressions on the R1 `P1-1` conditional `A(24,8,6) <= 88` (`ext <= 65` at `deg=23`) disclosure.

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Scope & Method | Observed Result |
|---|---|---|
| **Isolated `lake build`** | Temp copies in `/tmp` (`LEAN_NUM_THREADS=1`, `leanprover/lean4:v4.36.0`, `"packages": []`) | **`2/2` `RC=0`**, `1.55s` (`W1`) & `1.47s` (`W4`), **`0` errors, `0` warnings, `0 B` stderr** |
| **Live `VerifyAxioms.lean`** | `lake env lean VerifyAxioms.lean` + comment/string-stripped AST declaration parity | **`281/281` literal `[]` (`0 B` stderr):** `W1` **`119/119`** (`0.31s`, `missing=0, extra=0, order_match=True`); `W4` **`162/162`** (`0.23s`, `missing=0, extra=0, order_match=True`) |
| **Kernel Replay (`leanchecker --fresh`)** | `lake env $HOME/.local/bin/leanchecker --fresh <Mod>` on all `4/4` modules | **`4/4 RC=0`** (`0 B` out/err): `WSCompilerCert` `58.99s`, `W1 VerifyAxioms` `52.37s`, `CWCSiliQuantCert` `52.16s`, `W4 VerifyAxioms` `56.30s` |
| **Pure-`Init` & Banned-Token Scan** | Character-by-character comment/string/char lexer scan + live `lean` `lemma` probe | `lemma` rejected (`RC=1`); `WSCompilerCert.lean` (`1,495`L) **`0` banned tokens** (`1` Prop `def` `CSR.WellFormed`); `CWCSiliQuantCert.lean` (`2,075`L) `1` `set_option maxRecDepth 20000` at `:9` (`6` Prop `def`s), `0` other banned tokens |
| **`3x -I` Python Parity (`W1` & `W4`)** | `-I -B`, `-I -O -B`, `-I -B -W error` in isolated `/tmp` copies (`Python 3.14.8`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) | **`6/6` `--check` `RC=0`**, `0 B` stderr, bit-exact stdout & JSON (`W1`: `645bed3c0a40...`; `W4`: `7af0dbc3721d...`), **`57/57` UT** (`W1` `9/9 x 3 = 27/27`, `0 B` stderr; `W4` `unittest discover` `10/10 x 3 = 30/30`), **`14/14` R5** (`8 + 6`), `0` bare `assert`s; peak RSS `35,600 KiB` (`34.77 MiB`, `W1`) & `22,456 KiB` (`21.93 MiB`, `W4`) |
| **Exhaustive `W4` $d_E^2$ Spectrum Check** | Host verification over all `2,432` even-parity vectors (`2,956,112` pairs) + `4,864` full-sign lift from `w4_results.json` (`76` supports) | **`76` supports** (`overlaps ∈ {0, 1, 2}`, `d_H >= 8`); **even-parity (`2,432`):** same-support `{8, 16, 24}`, cross-support `{8, 10, 12, 14, 16}`, total **`{8, 10, 12, 14, 16, 24}`**, **`min = 8`**; **full-sign (`4,864`):** same `{4, 8, 12, 16, 20, 24}`, cross `{8, 10, 12, 14, 16}`, total **`{4, 8, 10, 12, 14, 16, 20, 24}`**, **`min = 4`** |
| **SHA-256 & Hygiene (`audit-check`)** | Full manifest verification + `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors` (`--lean-audit` on studies) | **`15/15` Sprint + `29/29` Wave-2 + `7/7` closure SHAs match (`0` mismatches)**; `audit-check PASS` on `studies/astra_weight_space_dec05` (`15`), `studies/astra-ws-wave2` (`29`), receipts (`3`), RO snapshot (`22`), report, critiques, & appended `AUDIT_LOG.md` tail (`0` findings); `PYCACHE=0`, `0` `.lake/`, **`SNAP_GONE=1`** |

---

## 2. P1 Closure Verification

### 2.1 `SPRINT-P1-1` (`W1` R2 — `CLOSED`)
- **Formal `CSR.WellFormed` Initialization, Preservation, & Iterated Splice (`WSCompilerCert.lean:1048-1050, 1224-1385`):**
  - `CSR.WellFormed` (`:1048-1050`) requires both `(∀ i j : Fin (n+1), i.val ≤ j.val → c.rowPtr i ≤ c.rowPtr j)` and `(∀ i, c.rowPtr i ≤ c.entries.length)`.
  - **`13` newly added Pure-`Init` theorems (`VerifyAxioms.lean:93-105`, advancing total `106 -> 119`; R1's `:106-107` `csrUpdate_fromRules_insert_hit` and `csrUpdate_fromRules_remove_hit` were already in the `106` baseline):**
    1. `list_replicate_length` (`:1224-1227`), `list_countP_go_succ` (`:1229-1238`), `list_count_cons_bool` (`:1240-1248`), `list_take_nil` (`:1250-1252`), `list_take_count_mono` (`:1254-1262`), `list_take_count_le` (`:1264-1271`).
    2. `csrFromRules_wellFormed` (`:1273-1280`): proves `(csrFromRules rs).WellFormed` unconditionally for all `rs : List Bool`.
    3. `csrUpdate_entries_length` (`:1282-1290`) and `csrUpdate_wellFormed` (`:1292-1340`): proves `(csrUpdate c e v).WellFormed` unconditionally from `(hc : c.WellFormed)` across both `i ≤ e` / `i > e` pointer regimes, enabling arbitrary iterated splices.
    4. `csrRow_update_eq` (`:1342-1368`) and `csrLookup_update_eq` (`:1370-1374`): prove exact hit-row splice contents (`if v then [(0, 1)] else []`) and lookup value (`if v then 1 else 0`).
    5. `csrLookup_fromRules_update_ne` (`:1376-1379`) and `csrLookup_update_two_ne` (`:1381-1385`): prove end-to-end single-step and two-step iterated non-target preservation by discharging `hc` via `csrFromRules_wellFormed` and `csrUpdate_wellFormed`.
- **Lean / Python / Receipt Parity:** Lean `csrUpdate` (`:1039-1044`) matches Python `CSR.update` (`w1_ws_compiler.py:273-278`) on all reachable `from_rules`/`update` states (empty/first/last row, toggle, idempotent `1->1` / `0->0`, iterated edits). `ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md:14,30-33,105-119` accurately reports `119/119 []` and all `15/15` SHA-256s.

### 2.2 `W4R2-P1-1` (`W4` R3 — `CLOSED`)
- **Distance-Spectrum Wording Closure:** Zero surviving `"uniform d_E^2 = 8"` or `"at exact d_E^2 = 8 across all pairs"` claims remain in any live artifact (`W1_W4_P1_CLOSURE_RECEIPT.md:38` mentions them solely as quoted replaced text).
  - `STAGE1_REPORT.md:25,30`: `32`-sign even-parity lift (`2,432` directions) achieves **minimum `d_E^2 = 8`** (same-support `d_E^2 ∈ {8, 16, 24}`, cross-support `d_E^2 ∈ {8, 10, 12, 14, 16}`, pairwise `d_E^2 ∈ {8, 10, 12, 14, 16, 24}`), vs `64`-sign full lift (`4,864` directions) **minimum `d_E^2 = 4`** (`d_E^2 ∈ {4, 8, 10, 12, 14, 16, 20, 24}`).
  - `ASTRA_WS_WAVE2_RECEIPT.md:24` and `STAGE1_VERDICT.json:66-69` match identically (`even_lift_min_d_euclid_sq: 8`, `full_lift_min_d_euclid_sq: 4`), consistent with `CWCSiliQuantCert.lean` (`liftSameDist`, `liftCrossEight`, `signs6OneFlip_distance4`) and `w4_cwc_siliquant.py:82-91,334-335`.
- **Zero Regressions (`R1 P1-1` & `W4` Suite):** `STAGE1_REPORT.md:14,20,26,40`, `STAGE1_VERDICT.json:34,37,92-96`, and `ASTRA_WS_WAVE2_RECEIPT.md:14,23,25-26` preserve the exact `A(24,8,6) <= 92` (`colDegree <= 23`) / conditional `<= 88` (`ext <= 65` premise at `deg=23`) Law-4 boundaries, and `162/162 []` Lean + `10/10 x 3` Python + `6/6` R5 pass identically.

---

## 3. Blinded Multi-Arch Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `70.4s`, `rc=0`, `6` turns / `6` reasoning, `31` completed RO `file_system.read_file` / `0` denied, `384,238 B` log (`98634cb1...`), `5,965 B` extracted (`22abd753...`), `homing=ORBITING p_fail=0.20 score=+0.60` | `W1` R2: **`PASS`** (`0\|0\|1`)<br>`W4` R3: **`PASS`** (`0\|0\|3`) | Confirmed `SPRINT-P1-1` & `W4R2-P1-1` **`CLOSED`** (`0 P0 \| 0 P1`); minor line-number drift in Panel A's write-up (`CSR.WellFormed` `:1024-1027` -> actually `:1048-1050`; `csrFromRules_wellFormed` `:1309-1315` -> actually `:1273-1280`; grouped `15` names when counting `13` new + `2` pre-existing hit witnesses) resolved cleanly against disk source. |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `158.8s`, `rc=0`, `22/22` files read (`w1_results.json` read-window note), `19,345 B` log (`e77ae961...`), `homing=ORBITING p_fail=0.23 score=+0.54` | `W1` R2: **`PASS`** (`0\|0\|2`)<br>`W4` R3: **`PASS`** (`0\|0\|6`) | Confirmed `SPRINT-P1-1` & `W4R2-P1-1` **`CLOSED`** (`0 P0 \| 0 P1`); confirmed R1 `106` baseline included the `2` `rfl` hit witnesses (`106 + 13 = 119`); retained Panel B's new optional `P2` scope note **`SPRINT-R2-P2-2`** (`rowPtr n = entries.length` conjunct in `CSR.WellFormed`) alongside all retained R1/R2 `P2`s (`SPRINT-P2-1` and `W4R2-P2-1..6`). |
| **Host Council** | CPU + Lean `4.36.0` + Py `3.14.8` | Isolated `lake build` (`0`w), live `VerifyAxioms.lean` (`281/281 []`), `4/4 leanchecker --fresh RC=0`, `3x -I` (`57/57` UT, `14/14` R5), `2,956,112`-pair $d_E^2$ check, `44/44` SHA-256, `audit-check PASS`, `SNAP_GONE=1` | `W1` R2: **`BLINDED_PASS`** (`0\|0\|2`)<br>`W4` R3: **`BLINDED_PASS`** (`0\|0\|6`) | **Both `SPRINT-P1-1` and `W4R2-P1-1` are formally and empirically CLOSED (`0 P0 \| 0 P1`).** |

Full verbatim external panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_W1R2_W4R3_CRITIQUES.md` (`sha256:6bc61ca5e6ed89306b9775faf28806858307e97e99e7af39cf056355bf455bfc`).

---

## 4. Non-Blocking `P2` Tracking (`0 P0 | 0 P1`)

### `W1` R2 (`2` Non-Blocking `P2`s; `W2/W3` Retained Untouched)
1. **`SPRINT-P2-1` (retained):** `w1_ws_compiler.py:568` enforces `4 * max(*rand_hits, ptq_hits) < total` (`25%` ceiling), looser than observed `143/1,281` (`11.16%`) PTQ and `1/0/0` random nulls.
2. **`SPRINT-R2-P2-2` (new Panel B `W1-2`, optional hardening):** `CSR.WellFormed` (`WSCompilerCert.lean:1048-1050`) constrains `rowPtr` monotonicity and `rowPtr i ≤ entries.length`, whereas Python `CSR.from_rules`/`CSR.update` (`w1_ws_compiler.py:259-278`) also preserve `rowPtr n = entries.length` (no trailing unreachable entries). Because `csrRow` slices strictly `[rowPtr j.castSucc, rowPtr j.succ)`, all lookup and preservation theorems are sound on all reachable states; adding `c.rowPtr ⟨n, Nat.lt_succ_self n⟩ = c.entries.length` is a clean optional third conjunct.

### `W4` R3 (`6` Non-Blocking `P2`s Carried from R2)
1. **`W4R2-P2-1`:** `CWCSiliQuantCert.lean:9` global `set_option maxRecDepth 20000` undisclosed in `W4_DEVIN_RECEIPT.md:78-81` / `ASTRA_WS_WAVE2_RECEIPT.md:14`.
2. **`W4R2-P2-2`:** `STAGE1_REPORT.md:40` phrasing `"unconditional A(24,8,6) <= 92 (colDegree <= 23)"` (whereas `colDegree <= 23` is a hypothesis of `johnson92_of_degree23`, `:1757-1765`, and `:26` omits `colDegree`/`weight` labels on `A(22,8,4)`/`A(23,8,5)`).
3. **`W4R2-P2-3`:** `STAGE1_REPORT.md:25` summarizes `evenParityPacking32` without citing its `(heven : ∀ x, x ∈ xs → parity6Even x)` premise (`CWCSiliQuantCert.lean:560-570`).
4. **`W4R2-P2-4`:** Peak RSS `22.1 MiB` (`STAGE1_REPORT.md:5,14`, `STAGE1_VERDICT.json:16,60`, `ASTRA_WS_WAVE2_RECEIPT.md:5,14`) vs `W4_DEVIN_RECEIPT.md:58` `22,420 KiB (21.9 MiB)` and host-measured `22,456 KiB` (`21.93 MiB`).
5. **`W4R2-P2-5`:** `w4_cwc_siliquant.py:204` `fast_dot = getattr(math, "sumprod", dot)` depends on Python version (`>=3.12`).
6. **`W4R2-P2-6`:** `w4_cwc_siliquant.py:348-351` `--check` overwrites `w4_results.json` instead of comparing bytes, and `test_w4_cwc_siliquant.py:9` requires `unittest discover` under `-I`.

---

## 5. Final Sign-Off Disposition

- **`W1` R2 (`studies/astra_weight_space_dec05/`): `BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 2`)** — **`SPRINT-P1-1` CLOSED**; clears full `astra-ws-sprint` (`W1 PROMOTED` Stage-1 ABI + `W2/W3 PARTIAL`) for `SOP-14` archival/promotion.
- **`W4` R3 (`studies/astra-ws-wave2/w4_cwc_siliquant/`): `BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 6`)** — **`W4R2-P1-1` CLOSED** with zero regressions; clears `W4` (`PARTIAL / SOP-22b` scoped) for `SOP-14` archival.
