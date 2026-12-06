# Blinded External Panel Verbatim Critiques — `W1` R2 (`SPRINT-P1-1`) & `W4` R3 (`W4R2-P1-1`)

- **Audit Round:** `AUDIT-W1R2-W4R3-DEC06` (`2026-12-06T07:51Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/w1r2_w4r3_audit/PROMPT_BLIND_W1R2_W4R3.md` (`56` lines, `7,027 B`, `sha256:7d466d9387be7ea7053bae8c845249e4373aa1ca78cd3bb19ff233cb36862e27`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/w1r2_w4r3_audit/snap/` (`22` read-only `0444` files / `0555` dirs across `w1_r2/` [`9` files: `8` W1 files in `$HOME/Projects/expedition/studies/astra_weight_space_dec05/` + `$HOME/Projects/expedition/scratch/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md`], `w4_r3/` [`12` files: `9` in `$HOME/Projects/expedition/studies/astra-ws-wave2/w4_cwc_siliquant/` + `STAGE1_REPORT.md` + `STAGE1_VERDICT.json` + `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE2_RECEIPT.md`], and `$HOME/Projects/expedition/scratch/W1_W4_P1_CLOSURE_RECEIPT.md`; `aletheia audit-check PASS`, deleted post-verdict -> `SNAP_GONE=1`, `PYCACHE=0`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `70.4s`, `6` assistant turns / `6` reasoning entries, `31` completed `file_system.read_file` calls / `0` denied calls, `384,238 B` / `2,056` lines JSON log `sha256:98634cb1f93c64560bd50d86318644bb13517c696620fbc4759eb1025798bb90`, extracted `5,965 B` / `55` lines critique `sha256:22abd7538e9e083e783f9710c656b890bbf482746ebb8b10682ef1f350340594`, `homing=ORBITING p_fail=0.20 score=+0.60 (0.4ms)` -> `W1` R2 **`PASS`** `0|0|1`, `W4` R3 **`PASS`** `0|0|3`)
  2. **Panel B (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `route=PASS`, `h4=PASS`, `rc=0`, `158.8s`, `19,345 B` / `133` lines log `sha256:e77ae9618239d4e1c58157d0eaeeaf9f59a5a5fd9ff3a155f3e504e9def6fbc8`, `homing=ORBITING p_fail=0.23 score=+0.54 (0.3ms)` -> `W1` R2 **`PASS`** `0|0|2`, `W4` R3 **`PASS`** `0|0|6`)

---

## Panel A — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 22 files read. Report below.

# Adversarial Re-Audit Report — W1 (R2) & W4 (R3)

**Methodology:** This inspection is strictly **static and read-only**. Every artifact below was read exclusively via `read_file` with explicit paths and line ranges. No shell execution, build, kernel replay, test run, or Python execution was performed; all "RC=0 / 119-119 / []" claims are reported as *documented claims*, not re-verified facts.

## 1. Files & Exact Line Ranges Read

| File | Lines read |
|---|---|
| `W1_W4_P1_CLOSURE_RECEIPT.md` | 1–53 |
| `w1_r2/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md` | 1–124 |
| `w1_r2/lakefile.toml` | 1–8 |
| `w1_r2/lake-manifest.json` | 1–4 (`"packages": []`) |
| `w1_r2/lean-toolchain` | 1 (`leanprover/lean4:v4.36.0`) |
| `w1_r2/VerifyAxioms.lean` | 1–121 (119 `#print axioms` at lines 3–121) |
| `w1_r2/WSCompilerCert.lean` | 1–400, 401–800, 801–1150, 1151–1495 (1495 total) |
| `w1_r2/w1_ws_compiler.py` | 1–350, 351–605 |
| `w1_r2/test_w1_ws_compiler.py` | 1–131 |
| `w1_r2/w1_results.json` | 1 |
| `w4_r3/STAGE1_REPORT.md` | 1–92 |
| `w4_r3/STAGE1_VERDICT.json` | 1–302 |
| `w4_r3/ASTRA_WS_WAVE2_RECEIPT.md` | 1–100 |
| `w4_r3/w4_cwc_siliquant/lakefile.toml` | 1–8 |
| `w4_r3/w4_cwc_siliquant/lake-manifest.json` | 1–6 (`"packages": []`) |
| `w4_r3/w4_cwc_siliquant/lean-toolchain` | 1 |
| `w4_r3/w4_cwc_siliquant/W4_DEVIN_RECEIPT.md` | 1–81 |
| `w4_r3/w4_cwc_siliquant/VerifyAxioms.lean` | 1–165 (162 `#print axioms`) |
| `w4_r3/w4_cwc_siliquant/CWCSiliQuantCert.lean` | 1–450, 451–900, 901–1350, 1351–1750, 1751–2075 (2075 total) |
| `w4_r3/w4_cwc_siliquant/w4_cwc_siliquant.py` | 1–356 |
| `w4_r3/w4_cwc_siliquant/test_w4_cwc_siliquant.py` | 1–123 |
| `w4_r3/w4_cwc_siliquant/w4_results.json` | 1–100, 101–436 |

## 2. W1 R2 Verdict: **PASS** — `P0: 0 | P1: 0 | P2: 1 (retained, non-blocking)`

`SPRINT-P1-1` is closed in source:
- `WSCompilerCert.lean:1024–1027` defines `CSR.WellFormed` as the conjunction of rowPtr monotonicity AND `rowPtr i ≤ entries.length`. `csrFromRules_wellFormed` (`:1309–1315`) proves both components **unconditionally** for all `rs : List Bool` (via `list_take_count_mono`/`list_take_count_le`/`list_replicate_length`). `csrUpdate_wellFormed` (`:1332–1365`) proves both components of preservation from `hc : c.WellFormed`, with `csrUpdate_entries_length` (`:1317–1325`) — no vacuous hypotheses, no hidden axioms. All 13 added declarations (`csrFromRules_wellFormed`, `csrUpdate_wellFormed`, `csrRow_update_eq`, `csrLookup_update_eq`, `csrLookup_fromRules_update_ne`, `csrLookup_update_two_ne`, `csrUpdate_fromRules_insert_hit`, `csrUpdate_fromRules_remove_hit`, plus helpers `list_replicate_length`, `list_countP_go_succ`, `list_count_cons_bool`, `list_take_nil`, `list_take_count_mono`, `list_take_count_le`, `csrUpdate_entries_length`) are present at `:1224–1391`.
- Purity: no `import`, `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `set_option`, or `native_decide` anywhere in the 1495 lines (only `by decide`/`rfl`, which are permitted). `VerifyAxioms.lean` lists exactly 119 declarations 1-to-1 (106+13). `lake-manifest.json:3` has `"packages": []`.
- Lean/Python parity: Lean `csrUpdate` (`:1018–1022`, suffix pointer `a + ins.length + (rowPtr i - b)`) matches Python `CSR.update` (`w1_ws_compiler.py:289–295`, `p+v-old`); hit-row splice `if v then [(0,1)] else []` matches `(0,)*v`. Tests cover insert/remove round-trip and immutability (`test_w1_ws_compiler.py:100–110`), 8 negative control codes (`:119–124`), no bare `assert`s.
- Receipts (`ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md:14, 22–33, 105–119`, `W1_W4_P1_CLOSURE_RECEIPT.md:12–31`) are consistent with the source.

## 3. W4 R3 Verdict: **PASS** — `P0: 0 | P1: 0 | P2: 3 (retained, non-blocking)`

`W4R2-P1-1` is closed in every file:
- No `"uniform d_E^2 = 8"` / `"exact d_E^2 = 8"` claim remains. Current wording is minimum-based and spectrum-correct: `STAGE1_REPORT.md:25` ("minimum `d_E^2 = 8`", same-support `{8,16,24}`, cross-support `{8,10,12,14,16}`), `:30` (`{8,10,12,14,16,24}`; full lift min `4`), `ASTRA_WS_WAVE2_RECEIPT.md:24`, `STAGE1_VERDICT.json:66–70` (`even_lift_min_d_euclid_sq: 8`, `full_lift_min_d_euclid_sq: 4`), `W1_W4_P1_CLOSURE_RECEIPT.md:36–40`. This matches the Lean source (`liftSameDist` = `4 * signDiffCount`, `liftCrossEight` ≥ 8, `signs6OneFlip_distance4`, `evenParityPacking32`) and Python (`w4_cwc_siliquant.py:81–88` requires `(even_min, full_min) == (8, 4)`; `w4_results.json` `even_min_sq: 8`, `full_min_sq: 4`; literal witness test `test_w4_cwc_siliquant.py:28–44`).
- Zero regressions: conditional `A(24,8,6) <= 88` (`ext <= 65` premise) disclosure intact at `STAGE1_REPORT.md:14, 20, 26, 40`, `STAGE1_VERDICT.json:92–96`, `ASTRA_WS_WAVE2_RECEIPT.md:14, 23, 25–26`; `johnson92_of_degree23` (`:1757+`) and `johnson88_conditional_extension` (`:1982+`) carry the conditional premise explicitly. `VerifyAxioms.lean` lists exactly 162 theorems. No new P0/P1 introduced.

## 4. Findings List

- **P0:** none.
- **P1:** none.
- **P2 (retained, non-blocking):**
  1. `w1_r2/w1_ws_compiler.py:568` — KG-W1-2 separation threshold `4 * max(*rand_hits, ptq_hits) < total` still present (previously flagged; a margin heuristic, not a correctness defect).
  2. `w4_r3/w4_cwc_siliquant/CWCSiliQuantCert.lean:9` — `set_option maxRecDepth 20000` still present (previously flagged; does not affect axiom purity since `#print axioms` output is claimed `[]`).
  3. `w4_r3/STAGE1_REPORT.md:7` / `STAGE1_VERDICT.json:15` (22.1 MiB) vs `w4_r3/w4_cwc_siliquant/W4_DEVIN_RECEIPT.md:57` (22,420 KiB = 21.9 MiB) — minor RSS rounding inconsistency, previously flagged. Also previously flagged and still present: `math.sumprod` fallback (`w4_cwc_siliquant.py:186`), `--check` overwrite behavior (`w4_cwc_siliquant.py:344–352`) and `unittest discover` under `-I` caveat (`W4_DEVIN_RECEIPT.md:59–66`).
~~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
1. FILES & EXACT LINE RANGES READ

Method: static, read-only inspection using read_file only. No shell/bash, no build, no lake/leanchecker run, no Python execution, no writes were performed. All statements below are about the text actually returned by read_file; kernel results, RSS, and runtime claims are reported only as what the artifacts assert.

Batch A — w1_r2/ and closure receipt
  W1_W4_P1_CLOSURE_RECEIPT.md                        1–53 (complete)
  w1_r2/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md         1–124 (complete)
  w1_r2/lakefile.toml                                1–8
  w1_r2/lake-manifest.json                           1–4
  w1_r2/lean-toolchain                               1
  w1_r2/VerifyAxioms.lean                            1–121 (complete)
  w1_r2/WSCompilerCert.lean                          1–400, 401–800, 801–1150, 1151–1495 (complete, 1,495 lines)
  w1_r2/w1_ws_compiler.py                            1–350, 351–605 (complete)
  w1_r2/test_w1_ws_compiler.py                       1–131 (complete)
  w1_r2/w1_results.json                              line 1 (single-line JSON, 2,710 B; read window truncated at ~2.0 KB — see limitation below)

Batch B — w4_r3/
  w4_r3/STAGE1_REPORT.md                             1–92 (complete)
  w4_r3/STAGE1_VERDICT.json                          1–302 (complete)
  w4_r3/ASTRA_WS_WAVE2_RECEIPT.md                    1–100 (complete)
  w4_r3/w4_cwc_siliquant/lakefile.toml               1–8
  w4_r3/w4_cwc_siliquant/lake-manifest.json          1–6
  w4_r3/w4_cwc_siliquant/lean-toolchain              1
  w4_r3/w4_cwc_siliquant/W4_DEVIN_RECEIPT.md         §4 track receipt, 1–81 (complete)
  w4_r3/w4_cwc_siliquant/VerifyAxioms.lean           1–165 (complete)
  w4_r3/w4_cwc_siliquant/CWCSiliQuantCert.lean       1–450, 451–900, 901–1350, 1351–1750, 1751–2075 (complete, 2,075 lines)
  w4_r3/w4_cwc_siliquant/w4_cwc_siliquant.py         1–356 (complete)
  w4_r3/w4_cwc_siliquant/test_w4_cwc_siliquant.py    1–123 (complete)
  w4_r3/w4_cwc_siliquant/w4_results.json             1–240, 241–436 (complete)

Limitation: w1_results.json is one physical line of 2,710 B; read_file returned only its first ~2.0 KB. The tail (kg_w1_4 body and the packets array) was not directly observed. Everything visible there reconciles with the receipt; the tail is unverified by me.

File-size cross-check against the receipts (read_file file_size): WSCompilerCert.lean 57,713 B; VerifyAxioms.lean 4,180 B; sprint receipt 16,667 B; CWCSiliQuantCert.lean 77,961 B; w4 VerifyAxioms 6,099 B; w4_cwc_siliquant.py 15,476 B; test 5,818 B; w4_results.json 13,872 B; STAGE1_REPORT.md 13,883 B; STAGE1_VERDICT.json 9,952 B; closure receipt 5,139 B. All match the declared byte counts except where noted in findings (RSS, not bytes).

2. W1 R2 VERDICT — PASS (P0: 0 | P1: 0 | P2: 2)

SPRINT-P1-1 is closed.

Unconditional initialization. WSCompilerCert.lean:1273–1280, `csrFromRules_wellFormed (rs) : (csrFromRules rs).WellFormed`, has no hypotheses. Component 1 (rowPtr monotonicity, :1275–1276) is discharged by `list_take_count_mono` (:1254–1262); component 2 (rowPtr i ≤ entries.length, :1277–1280) by `list_take_count_le` (:1264–1271) plus `list_replicate_length` (:1224–1227). `csrFromRules` (:1028–1029) sets rowPtr i = (rs.take i.val).count true and entries = replicate (rs.count true) (0,1); at i = n the pointer equals the entry count exactly.

Unconditional preservation. `csrUpdate_wellFormed` (:1292–1340) proves both conjuncts of `CSR.WellFormed` (:1048–1050) for `csrUpdate c e v` from `hc : c.WellFormed`. The monotonicity proof splits on `i ≤ e` and `j ≤ e`; the crossing case uses `hc.1 i e.castSucc` plus the pointer formula `a + ins.length + (rowPtr i − b)` (:1043), and the both-above case uses subtraction monotonicity. The length conjunct (:1322–1340) rewrites with `csrUpdate_entries_length` (:1282–1290), which is itself proved from `list_take_length_of_le` and `list_drop_length`. No branch assumes the conclusion; the only hypothesis is the induction invariant, and it is supplied at the base by :1273, so arbitrary iteration is covered.

Prior P1 gap is genuinely discharged. `csrRow_update_ne` / `csrLookup_update_ne` (:1167–1222) still carry `hc : c.WellFormed`, which is mathematically necessary and not vacuous. The end-to-end versions no longer assume it: `csrLookup_fromRules_update_ne` (:1376–1379) explicitly passes `csrFromRules_wellFormed rs`; `csrLookup_update_two_ne` (:1381–1385) passes `csrUpdate_wellFormed c e1 v1 hc`. Hit semantics are exact: `csrRow_update_eq` (:1342–1368) gives `if v then [(0,1)] else []`; `csrLookup_update_eq` (:1370–1374) gives `if v then 1 else 0`.

Lean vs Python semantics. Lean `csrUpdate` (:1039–1044) and Python `CSR.update` (w1_ws_compiler.py:273–278) agree on every reachable state:
  - pointer prefix: Lean keeps i ≤ e, shifts i > e; Python keeps ptr[:j+1], shifts the suffix;
  - shift value: Lean `a + ins + (rowPtr i − b)` equals Python `p + v − old` when b − a = old (true for all states generated by `from_rules`/`update`, where each row holds 0 or 1 column-0 entries);
  - entries splice: `(take a ++ ins) ++ drop b` matches `col[:a] + (0,)*v + col[b:]` / `data[:a] + (1,)*v + data[b:]`;
  - empty table (n = 0): no `Fin 0` index exists in Lean; Python rejects out-of-range with W1_ENTITY;
  - first row (e = 0, a = 0), last row (e = n−1, b = rowPtr n), set-1-on-1 (idempotent: one col-0 entry remains, pointers unchanged), set-0-on-0 (no-op), and chained updates all agree. Python’s test :94–101 exercises toggle/idempotence directly.
  - Caveat (finding W1-2): the equivalence is only claimed for reachable, column-0-only tables; Python’s `old` counts column-0 entries while Lean’s shift uses b − a, so the two formulas diverge on a hypothetical multi-column row. No such row is constructible from `from_rules`/`update`.

Purity / parity. WSCompilerCert.lean line 1 is `namespace W1` — literally zero import commands (Init prelude only). Across all 1,495 lines I observed no `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `set_option`, or `native_decide`. `by decide` occurs at :1388, :1390, :1429, :1447, :1454, :1458, :1461–1464 — kernel reduction, not `native_decide`, and it introduces no axiom. VerifyAxioms.lean has `#print axioms` on lines 3–121 inclusive = 119 entries, one per line. The 13 described additions are present at VerifyAxioms :93–107 in the same order as the closure receipt lists them (6 list helpers, `csrFromRules_wellFormed`, `csrUpdate_entries_length`, `csrUpdate_wellFormed`, `csrRow_update_eq`, `csrLookup_update_eq`, `csrLookup_fromRules_update_ne`, `csrLookup_update_two_ne`), followed by the two `rfl` hit witnesses at :106–107 / Lean :1387–1391. Note: the 1224–1391 region contains 15 declarations. “106 + 13 = 119” reconciles only if the two hit witnesses pre-existed and the 13 were inserted before them; if both witnesses were also new the baseline would be 104. This is a documentation ambiguity, not a soundness issue. I cannot independently confirm the `[]` output without running Lean.

Build config: lakefile.toml:1–8 declares `WSCompilerCert` and `VerifyAxioms` as default targets and two lean_lib entries; lake-manifest.json:1–4 has `"packages": []`; lean-toolchain:1 is `leanprover/lean4:v4.36.0`. Consistent with the receipt.

Cross-artifact. w1_results.json line 1 and the receipt agree on 1,281 cases, 1,243 distinct sequences, 41,600 routed tokens, 1,830,400 MLA entries, 594 positive labels, zero mismatches/route errors/noise error, three null seeds with joint 1/0/0 and label 789/528/624, PTQ 143 joint / 868 label, and eight distinct R5 codes. The 1,830,400 and 41,600 figures are consistent with lengths {0:1, 1..64:20}. test_w1_ws_compiler.py has no bare `assert` and uses only unittest assertions; all randomness is seeded (DATA_SEED / NULL_SEEDS / per-null `random.Random(seed)`); `exact_reference_oracle` (:287–303) is an independent scalar implementation and does not call the compiler, matrices, or CSR. The receipt’s RSS/PYCACHE/CRLF/symlink claims are runtime assertions I did not execute.

3. W4 R3 VERDICT — PASS (P0: 0 | P1: 0 | P2: 6)

W4R2-P1-1 is closed. No surviving “uniform d_E^2 = 8” or “at exact d_E^2 = 8 across all pairs” claim exists in any read artifact. The only occurrence of those phrases is W1_W4_P1_CLOSURE_RECEIPT.md:38, which quotes them as the strings that were replaced — a historical description, not an assertion. Every live statement now says minimum:

  STAGE1_REPORT.md:25 — full 64-sign lift “drops to minimum d_E^2 = 4 (d_E^2 ∈ {4,8,10,12,14,16,20,24}, 1-flip witness)”; 32-sign even-parity lift “achieves minimum d_E^2 = 8 ... (same-support {8,16,24}, cross-support {8,10,12,14,16})”.
  STAGE1_REPORT.md:30 — “even-parity lift 2,432 directions with minimum d_E^2 = 8 — pairwise d_E^2 ∈ {8,10,12,14,16,24}, full-sign lift 4,864 with minimum d_E^2 = 4”.
  ASTRA_WS_WAVE2_RECEIPT.md:24 — same corrected wording, same two spectra.
  STAGE1_VERDICT.json:66–69 — even_lift_size 2432 / even_lift_min_d_euclid_sq 8 / full_lift_size 4864 / full_lift_min_d_euclid_sq 4.
  W4_DEVIN_RECEIPT.md:13–17 — table “Even signs 2,432, exact minimum 8”; “Full signs 4,864, exact minimum 4”.
  W1_W4_P1_CLOSURE_RECEIPT.md:30–40 — describes the replacement and matches the Lean names liftSameDist/liftCrossEight.

Mathematics and artifact match. Lean `liftSameDist` (:179–219) gives euclidSq = 4·signDiffCount on a common support; `liftCrossGeHamming` (:243–274) gives euclidSq ≥ hammingDist; `liftCrossEight` (:784–792) gives cross-support euclidSq ≥ 8 from weightSix + dotBin ≤ 2; witnesses `signs6OneFlip_distance4` (:844–845) and `signs6TwoFlip_distance8` (:851–852); `evenParityPacking32` (:560–570) bounds even-parity pairwise-separated sign lists at 32; `allSign6_length`/`evenSign6Enum_length` (:502–504) give 64/32. Python `lift_minimum` (w4_cwc_siliquant.py:82–91) computes same = min 4·popcount(s^t) over the sign family and cross = min support Hamming distance, returns min(same, cross); `run_check` (:334–335) requires (even_min, full_min) == (8, 4); results :326–329 and :331 record 8/4/2432/4864. test_w4_cwc_siliquant.py:24–41 independently expands the two-support subbook literally and asserts 8 for EVEN and 4 for range(64). The claimed spectra are arithmetically consistent: d_H = 12 − 2|A∩B| ∈ {8,10,12} and euclidSq = d_H + 4t with t ∈ {0,1,2} over the intersection, so cross ∈ {8,10,12,14,16}; same-support 4·{2,4,6} = {8,16,24}; union {8,10,12,14,16,24}. Full-sign same-support adds 4·{1,3,5} = {4,12,20}, giving {4,8,10,12,14,16,20,24}. Both lifts’ minima are thus correct and now correctly labelled.

Zero regressions on the conditional disclosure. STAGE1_REPORT.md:14, :20, :26, :40; STAGE1_VERDICT.json:34, :37, :92–96; ASTRA_WS_WAVE2_RECEIPT.md:14, :23, :25–26 all still state A(24,8,6) ≤ 92 under colDegree ≤ 23 and ≤ 88 only under the 65-clique/`ext ≤ 65` premise at deg = 23, and explicitly disclaim an end-to-end Lean composition from hammingDist ≥ 8. The Lean sources match: `johnson92_of_degree23` (CWCSiliQuantCert.lean:1757–1765), `johnson88_of_degree22` (:1767–1775), `cliqueCover_extension88` (:1027–1034), `johnson88_conditional_extension` (:1982–2005), with `johnson88_conditional_extension` branching on colDegree ≤ 22 or (=23 ∧ filtered ≤ 65). VerifyAxioms.lean has 162 `#print` lines (4–165); names I checked against declarations all resolve, including :140 johnson92_of_degree23, :141 johnson88_of_degree22, :156 johnson88_conditional_extension, :164 certifiedParityDecoder, :165 decoderExampleOptimal_certified. CWCSiliQuantCert.lean has no `import` command (comment block at :1–5, `namespace CWC` at :7); no `sorry`/`admit`/`axiom`/`opaque`/`unsafe`/`partial`/`native_decide` appears in the 2,075 lines; `by decide` is used for arithmetic only. lakefile/manifest/toolchain are consistent (two lean_lib, `"packages": []`, v4.36.0).

No new P0/P1. All previously flagged non-blocking items remain and are listed below; none touches a proved statement’s truth, the distance spectra, or the conditional-bound disclosure.

4. FINDINGS LIST

P0 — none.

P1 — none.

P2 findings (W1)

W1-2 (new observation, model scope)
  Path: w1_r2/WSCompilerCert.lean:1048–1050 (CSR.WellFormed), :1282–1290 (csrUpdate_entries_length), :1292–1340 (preservation); w1_r2/w1_ws_compiler.py:259–278 (CSR invariant).
  Evidence: `CSR.WellFormed` requires only (a) rowPtr monotone and (b) rowPtr i ≤ entries.length. Python’s `from_rules`/`update` additionally maintain ptr[-1] = len(col) = len(data), so extra trailing entries are unreachable in Python but admissible in the Lean model. Consequently `csrUpdate_wellFormed` certifies lookup-preservation but not conservation of the total entry count / final-pointer equality.
  Fix: add a third conjunct `c.rowPtr ⟨n, Nat.lt_succ_self n⟩ = c.entries.length` to `CSR.WellFormed`; prove it for `csrFromRules` with `list_replicate_length`, and for `csrUpdate` directly from `csrUpdate_entries_length` (the new final pointer is `a + ins.length + (rowPtr_last − b)` and the new length is the same expression). Theorem count stays 119; only statements strengthen.

W1-1 (retained, unchanged)
  Path: w1_r2/w1_ws_compiler.py:568.
  Evidence: separation gate is `need(4 * max(*rand_hits, ptq_hits) < total, "KG-W1-2")`, i.e. every null/PTQ arm may reach 24.99% joint-exact before failing. Observed maxima are far below (PTQ 143/1,281 = 11.16%; random nulls 1, 0, 0), so the claim is true but the guard is loose and would not catch a materially weaker null.
  Fix: tighten to a margin that reflects the data, e.g. `10 * max(...) < total` (10%), or compare each arm against the label-only base rate (594/1,281) with an explicit separation ratio; keep the reported raw counts.

Note (not scored): the “106 → 119” / “13 added” arithmetic in W1_W4_P1_CLOSURE_RECEIPT.md:16–20 and ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md:32 reconciles only if `csrUpdate_fromRules_insert_hit`/`remove_hit` (WSCompilerCert.lean:1387–1391; VerifyAxioms.lean:106–107) pre-existed. If they were also added in R2, the baseline is 104, not 106. Recommend stating the baseline declarations explicitly.

P2 findings (W4)

W4-1 (retained, unchanged)
  Path: w4_r3/STAGE1_REPORT.md:25; w4_r3/w4_cwc_siliquant/CWCSiliQuantCert.lean:560–570.
  Evidence: report says “`evenParityPacking32`: any 6-bit sign code with `d_H >= 2` has size `<= 32`”. The theorem’s premises are `heven : ∀ x ∈ xs, parity6Even x` and `hsep : Sign6Separated xs`; only even-parity sign lists are bounded (by inclusion in the 32-element `evenSign6Enum`). The unrestricted A(6,2) = 32 statement is true but is not what is formalized.
  Fix: say “any even-parity 6-bit sign code with pairwise sign distance ≥ 2 has size ≤ 32”; or add the omitted premise explicitly in the parenthetical.

W4-2 (retained, unchanged)
  Path: w4_r3/STAGE1_REPORT.md:26, :40; compare w4_r3/ASTRA_WS_WAVE2_RECEIPT.md:25.
  Evidence: :40 says “proves unconditional `A(24,8,6) <= 92` (`colDegree <= 23`)”. The word “unconditional” is being used relative to the 65-clique premise, but `colDegree <= 23` is itself a hypothesis of `johnson92_of_degree23` (CWCSiliQuantCert.lean:1757–1760), and :26 similarly presents `A(22,8,4) <= 5` and `A(23,8,5) <= 23` without noting their colDegree/weight hypotheses. The wave-2 receipt :25 is more precise (“`johnson92_of_degree23` at `colDegree <= 23`”).
  Fix: replace “unconditional” with “axiom-free under the degree hypothesis `colDegree <= 23` (the `d_H >= 8 ⇒ colDegree <= 23` step is not formalized)”, and annotate the two Johnson-chain labels with their hypotheses.

W4-3 (retained, unchanged)
  Path: w4_r3/STAGE1_REPORT.md:5, :14; w4_r3/STAGE1_VERDICT.json:16, :60; w4_r3/w4_cwc_siliquant/W4_DEVIN_RECEIPT.md:58.
  Evidence: report and verdict state peak RSS 22.1 MiB; the track receipt states 22,420 KiB (≈21.9 MiB, ÷1024). Both cannot be the same measurement; 22.1 MiB would be ≈22,630 KiB.
  Fix: publish one figure with units (e.g. “22,420 KiB = 21.9 MiB”) and use it in all four places.

W4-4 (retained, unchanged)
  Path: w4_r3/w4_cwc_siliquant/w4_cwc_siliquant.py:204 (`fast_dot = getattr(math, "sumprod", dot)`), used at :215, :239, :258, :283, :286.
  Evidence: on Python ≥3.12 `math.sumprod` is used; on older interpreters the `dot` fallback runs `sum(a*b ...)`. These can differ in the last bits, so w4_results.json’s SHA-256 (7af0dbc3…) is interpreter-version-dependent, not portable. The track receipt :54 pins CPython 3.14.8, which uses `sumprod`.
  Fix: either pin the summation path unconditionally (`fast_dot = dot`, or an explicit compensated-sum kernel) so the hash is version-stable, or record the interpreter version inside the JSON and state that the hash is version-scoped.

W4-5 (retained, unchanged)
  Path: w4_r3/w4_cwc_siliquant/w4_cwc_siliquant.py:343–352; w4_r3/w4_cwc_siliquant/test_w4_cwc_siliquant.py:9; w4_r3/w4_cwc_siliquant/W4_DEVIN_RECEIPT.md:59–66.
  Evidence: `--check` is not a check. `main()` parses `--check` as required, recomputes, and unconditionally opens w4_results.json in `"w"` and overwrites it; there is no read-back/byte comparison, so a corrupted or stale receipt is silently replaced. The test module imports `w4_cwc_siliquant` at top level, which fails under `-I` (isolated mode drops the script directory), as the track receipt honestly documents; the workaround is a `discover` snippet, not the documented `-I -m unittest` form.
  Fix: add a real `--verify` path that compares canonical bytes before writing (mirroring W1’s w1_ws_compiler.py:596–600), keep `--write` separate; and load the module by file path via importlib in the test (as W1’s test does at :12–16) so `-I -m unittest` works without a discovery shim.

W4-6 (retained, informational)
  Path: w4_r3/w4_cwc_siliquant/CWCSiliQuantCert.lean:9.
  Evidence: global `set_option maxRecDepth 20000` is active for the whole module and is not mentioned in any receipt. It is a search-depth setting, not an axiom, and does not weaken soundness; but it can mask proof-search blowup and is an undisclosed deviation from default kernel settings.
  Fix: either scope it (`section ... set_option ... end`) to the `decide`-heavy proofs only, or disclose it in the purity statement alongside “0 warnings”.

Summary
  W1 R2: PASS — SPRINT-P1-1 closed by unconditional fromRules initialization and update preservation, with end-to-end non-target lookup no longer assuming well-formedness; 119/119 manifest and pure-Init/banned-token checks hold in the source text. P0: 0 | P1: 0 | P2: 2.
  W4 R3: PASS — W4R2-P1-1 closed; minimum-distance wording is correct in every artifact and matches Lean + Python; conditional ≤88 / ≤92 disclosure unchanged. P0: 0 | P1: 0 | P2: 6.
  Neither verdict relies on executed builds or kernel output; the `[]`, RC=0, RSS, timing, and hash claims are as-asserted by the artifacts, not re-run here.

session_id: local-248ce3fd48ff5c79c0f8a6d204c950c1b9e583beff946005c9a800131ccfdff6
~~~~
