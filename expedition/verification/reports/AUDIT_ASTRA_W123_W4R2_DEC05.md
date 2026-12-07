# Blinded 2-Arch H4 Audit Report — `astra-ws-sprint` (`W1/W2/W3`) & `W4` R2 Re-Audit

- **Audit ID:** `AUDIT-ASTRA-W123-W4R2-DEC05`
- **Date (UTC):** `2026-12-06T04:37Z`
- **Auditor:** `council-w123-w4r2` (`#6992`, `SOP-11` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, `<500 MiB` budget, study targets untouched read-only)
- **Audited Targets:**
  1. **Sprint (`astra-ws-sprint` -> `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`):** `15` study files (`6,978` lines, `15/15` SHA-256 verified, `0` `.lake/`, `PYCACHE=0`) + `$HOME/Projects/expedition/scratch/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md` (`124` lines, `sha256:d37de4b4d6ce89887e6722ea8d9c13eaf3d79bf341571579133a33f4b74b392b`). *(Note: the mission tag `studies/astra-ws-sprint/` resolves on disk to `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.)*
  2. **`W4` R2 Re-Audit (`$HOME/Projects/expedition/studies/astra-ws-wave2/w4_cwc_siliquant/`):** `9` W4 package files (`3,251` lines, `0` `.lake/`, `PYCACHE=0`) + `$HOME/Projects/expedition/studies/astra-ws-wave2/STAGE1_REPORT.md` (`sha256:1577c986042c46b6a2c50ff6a6855ac748682665045f7fbdde4322a355244699`), `STAGE1_VERDICT.json` (`sha256:6bd022b3451f6f137ed2fb35eba02158fe12ad89f7aab463e031ece06af524f6`), and `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE2_RECEIPT.md` (`sha256:641ce9852d192474ff231d5abaca57bbdc79f67839f821a31310549438307c5a`), `29/29` Wave-2 SHA-256 verified.
- **Overall Verdicts (Separate Dispositions):**
  - **`astra-ws-sprint` (`W1/W2/W3`) — `HOLD` (`P0: 0 | P1: 1 | P2: 3`):**
    - **`W2` (`PARTIAL`, LoRA Surgery) & `W3` (`PARTIAL`, `FULL_BRAID`):** **`BLINDED_PASS` (`0 P0 | 0 P1`)**.
    - **`W1` (`PROMOTED` Stage-1 ABI, `WSCompilerCert.lean` `106/106 []`):** **`HOLD` (`0 P0 | 1 P1`)** on `SPRINT-P1-1` (`SPRINT_RECEIPT.md:32` overstates `CSR.WellFormed` coverage; Lean assumes `c.WellFormed` without proving `csrFromRules_wellFormed` or `csrUpdate_wellFormed`).
  - **`W4` R2 (`w4_cwc_siliquant/`) — `R1 P1-1 CLOSED`, `HOLD` (`P0: 0 | P1: 1 | P2: 6`) on NEW `W4R2-P1-1`:**
    - **R1 `P1-1` (`ext <= 65` / `"full dichotomy"` scope):** **`CLOSED`** across `STAGE1_REPORT.md:14,20,26,40`, `STAGE1_VERDICT.json:34,37,92-96`, and `ASTRA_WS_WAVE2_RECEIPT.md:14,23,25-26`.
    - **New `W4R2-P1-1` (`STAGE1_REPORT.md:25` & `ASTRA_WS_WAVE2_RECEIPT.md:24`):** **`HOLD`** on mathematically false `"uniform d_E^2 = 8 across all pairs"` / `"at exact d_E^2 = 8"` prose (`2,432` even-lift directions actually have **minimum** `d_E^2 = 8` with pairwise distances `d_E^2 ∈ {8, 16, 24}` on the same support and `8..16` across supports).
- **Executive Summary & Kernel/Empirical Receipt (`0 P0`):**
  - **Formal Lean `4.36.0` & Kernel Replay:** Isolated `lake build` (`2/2 RC=0`, `0` warnings), live `VerifyAxioms.lean` (**`106/106 []`** for `W1` + **`162/162 []`** for `W4` = **`268/268`** literal `does not depend on any axioms`, `missing=0, extra=0`, `0 B` stderr), **`4/4` `leanchecker --fresh RC=0`** (`48.90s`, `50.46s`, `50.87s`, `49.11s`, `0 B` out/err), Pure-`Init` `lemma` rejection (`RC=1`).
  - **`3x -I` Python Parity & R5 Controls:** `12/12` `--check` invocations (`-I -B`, `-I -O -B`, `-I -B -W error`) `RC=0` with `0 B` stderr and bit-exact JSON (`645bed3c0a40`, `80909026c333`, `cb6ed31b4b69`, `7af0dbc3721d`); **`138/138`** unit-test executions `OK` (`27 + 48 + 33 + 30`); **`37/37`** R5 negative controls (`8 + 11 + 12 + 6`); `0` bare `assert`s; peak host RSS `34,324` / `275,084` / `418,308` / `21,448 KiB` (`33.52` / `268.64` / `408.50` / `20.95 MiB`); `aletheia audit-check PASS` (`0` findings); **`SNAP_GONE=1`**, `PYCACHE=0`, `0` `.lake/`.

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Scope & Method | Observed Result |
|---|---|---|
| **Isolated `lake build`** | Temp copies `/tmp/w123_w4r2_lean2.*` (`LEAN_NUM_THREADS=1`, `leanprover/lean4:v4.36.0`, `"packages": []`) | **`2/2` `RC=0`**, `1.44s` each (`W1`, `W4`), **`0` errors, `0` warnings** |
| **Live `VerifyAxioms.lean`** | `lake env lean VerifyAxioms.lean` + AST declaration parity (`re.findall` vs `#print axioms`) | **`268/268` literal `[]` (`0 B` stderr):** `W1` `106/106` (`missing=0, extra=0, order_match=True`); `W4` `162/162` (`missing=0, extra=0, order_match=True`) |
| **Kernel Replay (`leanchecker --fresh`)** | `lake env $HOME/.local/bin/leanchecker --fresh <Mod>` on all `4/4` modules | **`4/4 RC=0`** (`0 B` out/err): `WSCompilerCert` `48.90s`, `W1 VerifyAxioms` `50.46s`, `CWCSiliQuantCert` `50.87s`, `W4 VerifyAxioms` `49.11s` |
| **Pure-`Init` & Banned-Token Scan** | Comment/string-stripped lexer scan + live `lean` `lemma` test | `lemma` rejected (`RC=1`); `WSCompilerCert.lean` `0` banned tokens (`1` Prop `def` `CSR.WellFormed`); `CWCSiliQuantCert.lean` `1` `set_option maxRecDepth 20000` at `:9` (`6` Prop `def`s), `0` other banned tokens |
| **`3x -I` Python Matrix (`W1..W4`)** | `-I -B`, `-I -O -B`, `-I -B -W error` in `/tmp/w123_w4r2_py.*` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`; `3.14.8` for `W1/W4`, venv `3.12.16` `numpy 2.5.5` + `torch 2.15.0+cpu` for `W2/W3`) | **`12/12` `--check` `RC=0`**, `0 B` stderr, bit-exact JSON (`645bed3c0a40`, `80909026c333`, `cb6ed31b4b69`, `7af0dbc3721d`), **`138/138` UT** (`27+48+33+30`), **`37/37` R5**, `0` bare `assert`s; host RSS `34,324` (`33.52 MiB`), `275,084` (`268.64 MiB`), `418,308` (`408.50 MiB`), `21,448 KiB` (`20.95 MiB`); `W3` cold `UV_CACHE_DIR` `--help` `RC=0`; `W2 --profile` `5.499s`, `--time-core` `0.112–0.283s` (`144,716 KiB`) |
| **SHA-256 & Cross-Artifact Parity** | Full table hash check + numeric reconciliation across receipts/JSONs | **`15/15`** Sprint hashes + **`29/29`** Wave-2 hashes match; all W1/W2/W3/W4 tables match `w*_results.json` (modulo `SPRINT-P1-1`, `SPRINT-P2-3`, `W4R2-P1-1`, `W4R2-P2-2..4`) |
| **Hygiene (`aletheia audit-check`)** | `--lean-audit --allow-project-import ... --safety-scan --include-host-hygiene --strict-ancestors` | **Sprint (`15/15`):** `PASS` (`0` findings); **W4 (`9/9`):** `PASS` (`0` findings); **Wave-2 (`29/29`):** `PASS` (`0` findings); **Snapshot (`16+12`):** `PASS`; **Outputs:** `PASS`; **`SNAP_GONE=1`** |

---

## 2. Track-by-Track Verification Summary

### Part A — `astra-ws-sprint` (`studies/astra_weight_space_dec05/`)
- **W1 (`WSCompilerCert.lean` `106/106 []`, `w1_ws_compiler.py` — `HOLD` on `SPRINT-P1-1`):**
  - Sound reflective ring normalizer (`zNorm`, `zEvalPoly_zNorm`), bilinear MLA contraction (`mla`), `HBRI` kernel invariance (`hbri`), 2b/4b & dyadic roundtrips (`round2`/`round4`, `dyadic_pair_round2/4`), universal `toggleFn` automaton parity (`compiled_parity_universal`), real INT4 flip (`int4_low_bit_depth_witness`), and ties-to-even PTQ drift witnesses (`ptq_ties_even_k2`) are all non-vacuous and kernel-checked.
  - Python container `.slqw v5` (`4` `4,424 B` archives, `family_id=10`, `attn_mask=0x25`) matches `1,281/1,281` oracle cases (`41,600` routed tokens, `1,830,400/1,830,400` causal MLA scores, `0` `10,000x` read-null noise error), separates from `3` random nulls (`1, 0, 0 / 1,281`) and rotated PTQ (`143/1,281`), achieves `0/63` CSR vs `42/63` dense rank-1 edit collateral, and catches `8/8` R5 controls (`9/9 x 3 = 27/27` UT). Held solely on `SPRINT-P1-1` (`CSR.WellFormed` receipt parity).
- **W2 (`w2_lora_surgery.py`, `HALO_WS_SURGERY_MEMO.md` — `BLINDED_PASS`):**
  - `OrthNull-SVD` (`Y = C U^T + J N + [(I - J) N]_{r-t}` via thin QR-core SVD) and `TwoSided-SVD` (`T = D_u + D_s - V V^T D_s P` via transpose anchor) reconcile cleanly against the exact `Fraction` oracle (`0` drift, `16/25` & `9/25` null energies, `32/5` & `12/5` core singular values, `144/25` tail), `40,320` paired synthetic probes (`42 x 5 x 12 x 16` across both target architectures: `OrthNull` `0.0000` / `4.12e-15` drift, `100.00%` retained, `56.52%` suppressed; `TwoSided` `4.99e-15` readout drift, `76.52%` suppressed; `NaiveDARE` `3.2721` algebraically valid via `2 * 0.5 = 1`), `11/11` R5 controls (including `1e200` overflow and mocked `anchored` corruption), `16/16 x 3 = 48/48` UT, and honest `PARTIAL` layer-local boundaries.
- **W3 (`w3_micro_braid.py` — `BLINDED_PASS`):**
  - Exact `Fraction` oracle certifies `0` shift/constant variance vs uncentered Eq.(33) `133722607/694575`, `(2,1)` HBRI `(19/5, -38/5)` `0` drift, `(3/4, 3/2, 3/4)` quadrature mean `1`, and antipodal involution; dense `torch.autograd.grad` matches analytic shadow variance to `1e-13`; `8`-arm `SOP-22b` matrix (`1,676` params, `16,384` MC draws) cuts RMSE `23.6x` vs random init (`0.001752` vs `0.041334`; `49.8x` vs persistence `0.087276`) and MC ratio `69.260 -> 1.00151`, while honestly disclosing `PARTIAL` `3/4` axes (`spread` `matches_or_beats_all: false` vs `P23_eq33_hbri` `1.00030`) and calibrated total-field coverage (`17.51%/34.08%` -> `68.85%/95.55%`), with `12/12` R5 across `7` codes and `11/11 x 3 = 33/33` UT.

### Part B — `W4` R2 Re-Audit (`studies/astra-ws-wave2/w4_cwc_siliquant/` + Stage Artifacts)
- **R1 `P1-1` Closure (`CLOSED`):** `STAGE1_REPORT.md:14,20,26,40`, `STAGE1_VERDICT.json:34,37,92-96`, and `ASTRA_WS_WAVE2_RECEIPT.md:14,23,25-26` now explicitly state that `CWCSiliQuantCert.lean:1027-1034,1982-2005` proves conditional `A(24,8,6) <= 88` (`23 + ext <= 88`) assuming the unproven `ext <= 65 / cliques.length <= 65` premise at `deg=23` (with the `deg=23` reduction and `hammingDist >= 8` composition unformalized), with zero remaining `"full dichotomy"` or unconditional `<= 88` claims.
- **Full Regression (`0 P0`):** `CWCSiliQuantCert.lean` `162/162 []`, `2/2 leanchecker --fresh RC=0`, `M=76` regular packing (`2,850` pairs, `2,432` even `d_E^2 >= 8`, `4,864` full `d_E^2 >= 4`), universal `Int^6` decoder (`0/50` mismatches), `1/4` (`1.2494 dB`) Parseval flat ceiling, `1,024`-block paired `SOP-22b` benchmark (`-0.2398 dB` Paley rotation loss), `6/6` R5 controls, and `10/10 x 3 = 30/30` UT all pass unchanged. Held solely on new `W4R2-P1-1` (`STAGE1_REPORT.md:25` / `ASTRA_WS_WAVE2_RECEIPT.md:24`).

---

## 3. Blinded Multi-Arch Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `69.7s`, `rc=0`, `3` turns / `7` reasoning, `38` completed RO `file_system.read_file` / `0` denied, `551,823 B` log (`4090d071...`), `5,487 B` critique (`27c0c8ad...`) | Sprint: **`PASS`** (`0\|0\|0`)<br>W4 R2: **`PASS`** (`0\|0\|1`) | Confirmed R1 `P1-1` **`CLOSED`**; `W4 P2` (`CWCSiliQuantCert.lean:9` `set_option`, cited `:8` off-by-1) merged into **`W4R2-P2-1`**. |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `367.8s`, `rc=0`, `28/28` files read, `25,704 B` log (`653fa185...`) | Sprint: **`REVISE`** (`0\|1\|4`)<br>W4 R2: **`REVISE`** (`0\|2\|4`) | **Sprint:** Confirmed `A-P1-1` (`SPRINT-P1-1`) and `A-P2-1,3,4`; **refuted** `A-P2-2` (`NaiveDARE` `(2*D*mask)/2 == D*mask` exact).<br>**W4 R2:** Confirmed R1 `P1-1` **`CLOSED`**; confirmed `B-P1-2` (**`W4R2-P1-1`**); downgraded `B-P1-1` (`w4:348` `--check` overwrite) to **`W4R2-P2-6`** matching R1 precedent; retained `B-P2-1..4`. |
| **Host Council** | CPU + Lean `4.36.0` + Py `3.14.8` / `3.12.16` | Isolated `lake build` (`0w`), live `VerifyAxioms.lean` (`268/268 []`), `4/4 leanchecker --fresh RC=0`, `3x -I` (`12/12`, `138/138` UT, `37/37` R5), `44/44` SHA-256, `audit-check PASS`, `SNAP_GONE=1` | Sprint: **`HOLD`** (`0\|1\|3`)<br>W4 R2: **`HOLD`** (`0\|1\|6`) | **`W2` & `W3` PASS (`0\|0`); `W1` HELD on `SPRINT-P1-1` (`CSR.WellFormed` claim); `W4 R2` (`P1-1` CLOSED) HELD on `W4R2-P1-1` (`uniform d_E^2 = 8`).** |

Full verbatim critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_W123_W4R2_CRITIQUES.md` (`sha256:a29fba7ea950d51f5bf3d95321578d6b035a82e1ac3a0cb6d6bebec4a9a80d71`).

---

## 4. Blocking `P1` & Non-Blocking `P2` Findings

### Part A — `astra-ws-sprint` (`P0: 0 | P1: 1 | P2: 3`)
1. **`SPRINT-P1-1` (Panel B `A-P1-1` — Confirmed): `W1` `CSR.WellFormed` initialization/preservation is unformalized, overstating `SPRINT_RECEIPT.md:32`.**
   - **Evidence:** `WSCompilerCert.lean:1048-1050` defines `CSR.WellFormed`, and `:1167-1222` (`csrRow_update_ne`, `csrLookup_update_ne`) consumes `(hc : c.WellFormed)` as a hypothesis. No theorem establishes `(csrFromRules rs).WellFormed` or `(csrUpdate c e v).WellFormed`, and `csrUpdate_fromRules_insert_hit` / `..._remove_hit` (`:1224-1228`) are 2-element `rfl` checks not touching `WellFormed`. Meanwhile `SPRINT_RECEIPT.md:32` claims `"constructive CSR.WellFormed row-pointer splice zero-spillover (csrRow_update_ne, csrLookup_update_ne, csrUpdate_fromRules_*)"` without disclosing the missing initialization/preservation lemmas.
   - **Fix:** Either prove `csrFromRules_wellFormed` + `csrUpdate_wellFormed` in `WSCompilerCert.lean` (enabling iterated splices), or reword `SPRINT_RECEIPT.md:32` to `"conditional single-splice zero-spillover under c.WellFormed (initialization/preservation tested in Python)"`.
2. **`SPRINT-P2-1` (Panel B `A-P2-1`):** `w1_ws_compiler.py:568` enforces `4 * max(*rand_hits, ptq_hits) < total` (`25%` ceiling = `320/1,281`), ~`2.2x` looser than the observed `143/1,281` PTQ and `1/0/0` random nulls cited at `SPRINT_RECEIPT.md:26-27`.
3. **`SPRINT-P2-2` (Panel B `A-P2-3`):** `w2_lora_surgery.py:142` sets `limit = 3e-10 * max(1.0 / scale, target_norm)` (tested at `test_w2_lora_surgery.py:216` with `verify_allow([[2e-10]], [[0.]]) == True`), an absolute `3e-10` floor when `target = 0`.
4. **`SPRINT-P2-3` (Panel B `A-P2-4`):** `SPRINT_RECEIPT.md:73` writes `"Conditional attention spread alone covers 17.51% / 34.08% of total OOD forecast error"`, conflating Gaussian `±1σ/±2σ` probability coverage (`w3_results.json` `field_coverage_1sigma`/`field_coverage_2sigma`, `w3_micro_braid.py:506-507`) with fraction of error magnitude/variance.
- **Refuted Panel Finding (Documented for Precision):** Panel B `A-P2-2` (`w2_lora_surgery.py:490-492` vs `HALO_WS_SURGERY_MEMO.md:35`) claimed `NaiveDARE` omits the `2x` survivor rescale. False positive: line `490` stacks `(2*(b@a), 2*(bs@ass)) = (D_u, D_s)` and line `492` takes `.sum(axis=0)` without dividing by `2`, so `(2 * D * mask) / 2 == D * mask` is algebraically exact (`NaiveDARE` `3.2721` vs `NaiveLinearAvg` `3.2032`).

### Part B — `W4` R2 Re-Audit (`P0: 0 | P1: 1 | P2: 6`)
1. **`W4R2-P1-1` (Panel B `B-P1-2` — Confirmed): `STAGE1_REPORT.md:25` and `ASTRA_WS_WAVE2_RECEIPT.md:24` falsely claim uniform/exact `d_E^2 = 8` across all pairs of the `2,432`-word even-parity lift.**
   - **Evidence:** `STAGE1_REPORT.md:25` asserts `"whereas the 32-sign even-parity lift achieves uniform d_E^2 = 8 across all pairs"`, and `ASTRA_WS_WAVE2_RECEIPT.md:24` asserts `"even-parity sign lift gives 2,432 directions at exact d_E^2 = 8 ... vs full-sign lift 4,864 at d_E^2 = 4"`. By `CWCSiliQuantCert.lean:179-220` (`liftSameDist`), `euclidSq = 4 * signDiffCount`, so same-support even masks have `d_E^2 ∈ {8, 16, 24}` (antipodal pairs have `24`) and distinct-support pairs have `d_E^2 ∈ {8, 10, 12, 14, 16}` (`W4_DEVIN_RECEIPT.md:13-17` accurately calls it `"Exact minimum squared distance"`). In `ℝ^24`, an equidistant code has size `<= 25 << 2,432`.
   - **Fix:** Replace `"achieves uniform d_E^2 = 8 across all pairs"` / `"at exact d_E^2 = 8"` with `"achieves minimum d_E^2 = 8 across all pairs (`4` for full signs)"`.
2. **Non-Blocking `W4` R2 `P2` Observations (`6`):**
   - **`W4R2-P2-1` (Panel A `P2` + Panel B `B-P2-4`):** `CWCSiliQuantCert.lean:9` retains file-global `set_option maxRecDepth 20000` (undisclosed in `W4_DEVIN_RECEIPT.md:78-81` / `ASTRA_WS_WAVE2_RECEIPT.md:14`).
   - **`W4R2-P2-2` (Panel B `B-P2-1`):** `STAGE1_REPORT.md:40` says `"unconditional A(24,8,6) <= 92 (colDegree <= 23)"`, whereas `johnson92_of_degree23` (`:1757-1765`) takes `colDegree <= 23` as a hypothesis (correctly worded `"at colDegree <= 23"` in `STAGE1_VERDICT.json:93` & `ASTRA_WS_WAVE2_RECEIPT.md:25`).
   - **`W4R2-P2-3` (Panel B `B-P2-3`):** `STAGE1_REPORT.md:25` describes `evenParityPacking32` as `"any 6-bit sign code with d_H >= 2 has size <= 32"`, omitting the `(heven : ∀ x, x ∈ xs → parity6Even x)` premise (`CWCSiliQuantCert.lean:561`).
   - **`W4R2-P2-4` (Panel B `B-P2-2`, carried from R1 `P2-4`):** `W4_DEVIN_RECEIPT.md:58` reports `22,420 KiB (21.9 MiB)` (host measured `21,448 KiB` = `20.95 MiB`), whereas `STAGE1_REPORT.md:5,14`, `STAGE1_VERDICT.json:16,60`, and `ASTRA_WS_WAVE2_RECEIPT.md:5,14` still report `22.1 MiB`.
   - **`W4R2-P2-5` (carried from R1 `P2-3`):** `w4_cwc_siliquant.py:204` uses `fast_dot = getattr(math, "sumprod", dot)`, changing float summation on Python `< 3.12`.
   - **`W4R2-P2-6` (Panel B `B-P1-1` downgraded to match R1 `P2-6`):** `w4_cwc_siliquant.py:348-351` `--check` overwrites `w4_results.json` instead of comparing bytes, and `test_w4_cwc_siliquant.py:9` requires `unittest discover` under `-I`.

---

## 5. Sign-Off Disposition

1. **`astra-ws-sprint` (`studies/astra_weight_space_dec05/`): `HOLD` (`P0: 0 | P1: 1 | P2: 3`)** — `W2` and `W3` pass (`0 P0 | 0 P1`); `W1` requires closing `SPRINT-P1-1` (`SPRINT_RECEIPT.md:32` CSR `WellFormed` wording or `csrFromRules_wellFormed` + `csrUpdate_wellFormed` in Lean) prior to `SOP-14` promotion.
2. **`W4` R2 (`studies/astra-ws-wave2/w4_cwc_siliquant/`): R1 `P1-1` `CLOSED`; `HOLD` (`P0: 0 | P1: 1 | P2: 6`)** — R1's `ext <= 65` / `"full dichotomy"` overclaim is completely resolved, and closing `W4R2-P1-1` (`STAGE1_REPORT.md:25` & `ASTRA_WS_WAVE2_RECEIPT.md:24` `"uniform/exact d_E^2 = 8"` -> `"minimum d_E^2 = 8"`) clears `W4` (`PARTIAL / SOP-22b` scoped) for final `SOP-14` archival.
