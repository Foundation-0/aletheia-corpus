# Blinded 2-Arch H4 R2 Sign-Off Report — `W7` P1-1, `W8` P1-2, & `W9` P1-1

- **Audit ID:** `AUDIT-R2-W789-DEC05`
- **Date (UTC):** `2026-12-06T05:48Z`
- **Auditor:** `council-r2-w789` (`#7013`, `SOP-11` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, `<26 MiB` peak Python RSS, study targets untouched read-only)
- **Audited Targets:**
  - `$HOME/Projects/expedition/studies/astra-ws-wave4/` (`22` files, `22/22` SHA-256 verified against `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE4_RECEIPT.md` `sha256:111bc200c804b914aa9e79f380609ddf9ddc07f32f46836256dac815b4fd33e6`, `0` `.lake/`, `PYCACHE=0`)
  - `$HOME/Projects/expedition/studies/astra-dag-aion/` (`22` files, `22/22` SHA-256 verified against `$HOME/Projects/expedition/scratch/ASTRA_DAG_AION_RECEIPT.md` `sha256:e3ff01f2f4030fbc34d235e295aec5f643acfbae308cf2d3df88ebf138aa7a18`, `0` `.lake/`, `PYCACHE=0`; `W10` already `BLINDED_PASS` in R1 `#7003`)
- **Overall R2 Verdict:** **`BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 4`)**
  - **`W7` (`w7_mla_spec_obstruction/`, R1 `P1-1`):** **`CLOSED` -> `BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 2`)** *(Track status: `PARTIAL` `N0`, algebra & ring-recovery oracle verified; `EKA-1` roofline & `tau` gates remain honestly scoped per `Law-4`.)*
  - **`W8` (`w8_pr_collapse_wwhite/`, R1 `P1-2`):** **`CLOSED` -> `BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 2`)** *(Track status: `STAGE1_PROMOTED` `N0`, `SOP-22b` shrinkage-scoped — cleared for `SOP-14` promotion.)*
  - **`W9` (`w9_dag_ownership_guard/`, R1 `W9-P1-1`):** **`CLOSED` -> `BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 0`)** *(Track status: `STAGE1_PROMOTED` `N0+N1`, `AGPL-3.0` clean-room wall intact — cleared for `SOP-14` promotion, joining R1-cleared `W10`.)*

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Scope & Method | Observed Result |
|---|---|---|
| **Lean SHA-256 & Mtime Parity vs R1** | SHA-256 + `--full-time` mtime verification across all `4` `.lean` certificates + `4` `VerifyAxioms.lean` files vs R1 (`#7003`/`#7008`/`#7010`) | **Zero `.lean` edits since R1 (`0` re-builds needed):**<br>- `MLASpecObstructionCert.lean`: `f5e57939bf04a653569b92ce96333bf03df142b201fdfca43fbc1a451066b646` (`22:59:26`, `190/190` Pure-`Init`, R1 `2/2 leanchecker --fresh RC=0`)<br>- `PRCollapseWhiteningCert.lean`: `07775d1339544c6c12d6da3b9ccd543635d4c827e01bbc638b3fd9ddf4b5094c` (`22:42:17`, `59,246 B` prefix `c405a4c3...`, `264/264` Pure-`Init`, R1 `2/2 leanchecker --fresh RC=0`)<br>- `DAGGuardCert.lean`: `603349e6b6861272898ce7282281bac8333e18b4ed16eafd56bc60a4df55a0f5` (`21:58:33`, `118/118 []` Pure-`Init`, R1 `2/2 leanchecker --fresh RC=0`)<br>- `SWAYaRNQKNormCert.lean`: `eea95c1675363f094418e78099ad002b15b497d84b7ea98921cb31ea4c1fc0ba` (`22:17:33`, `180/180` Pure-`Init`, R1 `2/2 leanchecker --fresh RC=0`) |
| **`3x -I` Python Matrix (`W7`, `W8`, `W9`)** | `-I -B`, `-I -O -B`, `-I -B -W error` on `--check` + unit tests in isolated `/tmp/r2_w789_*` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) | **`9/9` `--check` `RC=0`**, **`0 B` oracle stderr**, bit-exact JSON & stdout:<br>- `W7`: `w7_results.json` `74d3e4bacefaf6fd68ee2f4e8ea60ef4e405f8588f31c023ae0bcec846008776`, **`22/22 x 3 = 66/66` UT OK**, **`6/6` R5** (`expected_failure_detected=true`, `clean_pass=true`), `0` bare `assert`s, RSS `24.47` / `25.05 MiB`<br>- `W8`: `w8_results.json` `bfdc03f32a4e9ba80df63a0a1a82b4da7836536d604a4e0fa9e17ef638de452d`, **`14/14 x 3 = 42/42` UT OK**, **`6/6` R5 PASS**, `0` bare `assert`s, RSS `21.14` / `21.10 MiB`<br>- `W9`: `w9_results.json` `e7919ca0550221d0dd203f0a585814b63a6fa5571bb207a6171ab2d20acdca1c`, **`16/16 x 3 = 48/48` UT OK**, **`9/9` R5 rejected**, `0` bare `assert`s, RSS `22.26` / `23.00 MiB`<br>**Total: `156/156` UT, `21/21` R5, `0` bare `assert`s, max RSS `25.05 MiB`** |
| **Manifest & Witness Parity** | `22/22` SHA-256 verification on both receipts + exact rational witness re-derivation | **`44/44` manifest rows match (`mismatches=[]`)**; W7 `evicted_raw_drift` (`168/125`) & `undersized_raw_drift` (`128/125`) exact; W8 Lean `(x8, cpos8, cneg8)` (`+581,769/609,725 -> -327/3,536`) vs Python (`+3/25 -> -1/2 -> +3/25`, `54/85 -> -9,699/1,053,026 -> 54/85`) verified; W9 `PlanNode` boundary clean across all files |
| **`aletheia audit-check`** | `--lean-audit --allow-project-import ... --strict-unseeded --safety-scan --include-host-hygiene --strict-ancestors` + isolated `--scripts` (`4` R4 scripts) + snapshot (`36` files) + outputs | **`PASS` (`0` findings, `0` notices)** on `studies/astra-ws-wave4/` (`22` files, `4` Lean), `studies/astra-dag-aion/` (`22` files, `4` Lean), both receipts (`1+1`), isolated `--scripts` (`2/2 + 2/2` R4 PASS), snapshot (`36` files), report, critiques, and `AUDIT_LOG.md` tail/full; **`PYCACHE=0`**, **`0 .lake/`**, **`SNAP_GONE=1`** |

---

## 2. Round-1 `P1` Closure Verification

1. **`W7 P1-1` (`CLOSED` — Non-Tautological Finite Circular Checkpoint Ring):**
   - `verify_w7_mla_spec.py:886-936` implements `CircularCheckpointRing(capacity)` storing `_slots` and `_slot_steps` indexed by `slot = step % self.capacity` (`:907, :923, :929`), tracking `wrap_overwrites` (`:908-909`), and raising `KeyError` on evicted/overwritten steps in `restore` (`:928-936`).
   - `evaluate_circular_ring_recovery` (`:939-1049`) instantiates `capacity = gamma + 1`, forces `prefix_steps = 4` wrap-around overwrites (`wrap_overwrites == prefix_steps`, `:1028`), checks restored checkpoints, forward resumed rollouts (`:969-972`), and 1-step predecessor replays (`:974-977`) against **independent non-iterative closed-form references**: `singular_gdn_closed_form` (`:1052-1069`), `forget_reset_closed_form` (`:1126-1135`), and `decay_closed_form` (`:1189-1204`).
   - Both negative legs fail closed with positive raw overwrite drift: evicted `step=0` raises `KeyError` (`evicted_raw_drift = 168/125` GDN dim2, `825878111096992287/819200000000000000` decay) and undersized `CircularCheckpointRing(gamma)` raises `KeyError` at `prefix_steps` (`undersized_raw_drift = 128/125` GDN dim2, `225886776593751323639/204800000000000000000` decay). `R5_CTRL_4` (`:1474-1494`) and `R5_CTRL_5` (`:1496-1514`) enforce both failure and clean legs, and `test_w7_mla_spec.py:205-224` (`test_circular_ring_recovery_is_non_tautological_and_falsifiable`) verifies rejection of a deliberately wrong reference (`broken["pass"] == False`, `max_abs_drift > 0`).
2. **`W8 P1-2` (`CLOSED` — Honest Lean vs Python Witness Attribution):**
   - `PRCollapseWhiteningCert.lean:698-770` certifies `(x8, cpos8, cneg8)` with cosine margins `709/725 - 20/841 = +581,769/609,725` -> `13/16 - 200/221 = -327/3,536` -> `+581,769/609,725`.
   - `verify_w8_pr_wwhite.py:100-122` verifies the distinct Python exact-Q witnesses `(1,4,24,4,4,0,0,0)` (`+3/25 -> -1/2 -> +3/25`) and squared-cosine (`54/85 -> -9,699/1,053,026 -> 54/85`).
   - `astra-ws-wave4/STAGE1_VERDICT.json:104`, `STAGE1_REPORT.md:50,56`, and `ASTRA_WS_WAVE4_RECEIPT.md:28-29` now separate and attribute both sets accurately with zero cross-claims.
3. **`W9-P1-1` (`CLOSED` — Clean-Room `PlanNode` Model Boundary & `AGPL-3.0` Wall):**
   - `astra-dag-aion/STAGE1_REPORT.md:28,30,47`, `STAGE1_VERDICT.json:30,96`, and `ASTRA_DAG_AION_RECEIPT.md:23,25` cleanly relabel all former `"plan.ts P1 Defect Certification"` wording to state that `DAGGuardCert.lean:766-867` certifies the bespoke clean-room `PlanNode` / `naiveValid` / `guardedValid` / `witnessPlan` model matching the dossier-reported `plan.ts` P1 acyclic-only validator defect — NOT upstream `AGPL-3.0` `novaspivack/eos` `plan.ts` source, with no TypeScript-to-Lean semantic equivalence theorem claimed and `0` upstream lines copied (`W9_DEVIN_RECEIPT.md` also verified clean).

---

## 3. Blinded 2-Arch Panel Provenance & R2 Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `82.3s`, `rc=0`, `7` assistant turns, `51/51` RO `file_system.read_file` / `0` denied across `36/36` files, `489,675 B` log (`5b91f4cc...`), `7,217 B` critique (`7ce96b95...`), `homing=ORBITING p_fail=0.20 score=+0.60` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 1`; `W7 0\|0\|0`, `W8 0\|0\|1`, `W9 0\|0\|0`) | **Confirmed `0 P0`, `0 P1`, all 3 P1s `CLOSED`.** *(Host note: `vibe` cited chunk-offset line numbers inside `verify_w7_mla_spec.py` shifted by ~54-65 lines; exact 1-indexed lines `:886-1514` confirmed on host.)* |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `153.1s`, `rc=0`, `36/36` snapshot files read per manifest, `12,586 B` log (`e20ee88e...`), `homing=ORBITING p_fail=0.20 score=+0.59` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 4`; `W7 0\|0\|2`, `W8 0\|0\|2`, `W9 0\|0\|0`) | **Confirmed `0 P0`, `0 P1`, all 3 P1s `CLOSED`.** Independently hand-derived `168/125`, `128/125`, `+581,769/609,725`, `-327/3,536`, `+3/25`, `-1/2`, and `-9,699/1,053,026`. Retained all `4` non-blocking `P2` items. |
| **Host Council** | CPU + Python `3.14.8` | Lean SHA/mtime parity (`0` edits), `3x -I` (`9/9` bit-exact, `156/156` UT, `21/21` R5), `44/44` manifest match, `audit-check PASS`, `SNAP_GONE=1` | **`BLINDED_PASS`** (`P0: 0 \| P1: 0 \| P2: 4`) | **All 3 R1 P1s (`W7 P1-1`, `W8 P1-2`, `W9-P1-1`) verified CLOSED with zero regressions.** |

### Non-Blocking `P2` Observations Retained (`4` R2 Items)
1. **`R2-P2-1` (`W7` — Panel B `P2-1`):** `w7_mla_spec_obstruction/` does not commit a raw `axioms.log` snapshot alongside `VerifyAxioms.lean` (unlike `w9_dag_ownership_guard/axioms.log`; closed on host via R1's live `lake env lean VerifyAxioms.lean` `190/190` check + `2/2 leanchecker --fresh RC=0`).
2. **`R2-P2-2` (`W7` — Panel B `P2-2`):** `evaluate_circular_ring_recovery` sets `prev_replay_drift = ZERO` at `rollback_units == 0` (`verify_w7_mla_spec.py:978-979`) since the lower window edge has no in-window predecessor; all `k >= 1` rows compute genuine 1-step replays (`w7_results.json:2166-2192, 2539-2590`).
3. **`R2-P2-3` (`W8` — Panel A `P2` + Panel B `P2-3`):** `W8_PY_RECEIPT.md:31` retains the prior `30.31 MiB` RSS figure while `STAGE1_VERDICT.json:139` reports `20.89 MiB` (explicitly disclosed as `"W8_PY_RECEIPT.md prior run 30.31 MiB"` in `STAGE1_REPORT.md:5` and `ASTRA_WS_WAVE4_RECEIPT.md:5`).
4. **`R2-P2-4` (`W8` — Panel B `P2-4`):** Same evidence asymmetry as `R2-P2-1`: `w8_pr_collapse_wwhite/` does not commit a raw `axioms.log` alongside `VerifyAxioms.lean` (closed on host via R1's live `264/264` check + `2/2 leanchecker --fresh RC=0`).
*(R1's existing cosmetic `P2`s such as global `set_option` in `PRCollapseWhiteningCert.lean:1,1066` and `"factor k"` phrasing at `STAGE1_REPORT.md:48` remain non-blocking.)*

Full verbatim critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_R2_W789_CRITIQUES.md`.

---

## 4. Sign-Off Disposition

**`BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 4`) — `W7` (`PARTIAL` `N0`, `190/190`), `W8` (`STAGE1_PROMOTED` `N0`, `264/264`, `SOP-22b` shrinkage-scoped), and `W9` (`STAGE1_PROMOTED` `N0+N1`, `118/118 []`, `AGPL-3.0` clean-room `PlanNode` boundary) all pass blinded 2-architecture H4 R2 verification with zero `P0`/`P1` defects.** All four Pure-`Init` Lean `4.36.0` certificates (`752/752` total theorems across `W7+W8+W9+W10`) are unchanged since R1 `leanchecker --fresh RC=0`, all `3x -I` Python gates (`9/9` `--check` bit-exact, `156/156` UT, `21/21` R5) and `aletheia audit-check` scans pass (`PYCACHE=0`, `0 .lake/`, `SNAP_GONE=1`).
