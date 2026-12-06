# Blinded 2-Arch H4 Audit Report — `astra-ws-wave2` (`431/431 []` Pure-`Init` Lean `4.36.0`: `W4/W5/W6`)

- **Audit ID:** `AUDIT-ASTRA-WS-WAVE2-DEC05`
- **Date (UTC):** `2026-12-06T04:06Z`
- **Auditor:** `council-ws-wave2` (`#6984`, `SOP-11` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, `<350 MiB` budget, study targets untouched read-only)
- **Audited Targets:** `$HOME/Projects/expedition/studies/astra-ws-wave2/` (`29` files, `9,992` lines, `29/29` SHA-256 verified, `0` `.lake/`, `PYCACHE=0`) + receipt `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE2_RECEIPT.md` (`100` lines, `12,358 B`, `sha256:0d8e32b466ac7fb8201d68b1dbd92c9dfac118c1c4572890c2c09bdaa437b39b`)
- **Overall Verdict:** **`HOLD` (`P0: 0 | P1: 1 | P2: 6`)**
  - **Per-Track Disposition:** **`W5` (`STAGE1_PROMOTED`, `168/168 []`) = `BLINDED_PASS (0 P0 | 0 P1)`**, **`W6` (`STAGE1_PROMOTED`, `101/101 []`) = `BLINDED_PASS (0 P0 | 0 P1)`**, **`W4` (`PARTIAL`, `162/162 []`) = `HOLD (0 P0 | 1 P1)`** — **NOT cleared for `SOP-14` promotion until `P1-1` is resolved.**
- **Executive Summary & Adjudication:**
  - **All Formal Kernel, Oracle, & Empirical Verification Gates PASS (`0 P0`):** Isolated `lake build` (`0` warnings, `3/3` packages), live `VerifyAxioms.lean` (`431/431` literal `[]` `does not depend on any axioms` = `162 + 168 + 101`, `0 B` stderr), `6/6` `leanchecker --fresh RC=0`, `3x -I` Python matrix (`3/3` bit-exact JSON SHA-256 `7af0dbc3721d` / `904acce99bc8` / `3402e4fdf732`, `84/84` unit test executions, `18/18` R5 negative controls, `0` bare `assert`s, `0 B` stderr, peak RSS `22,428 KiB` = `21.9 MiB`), and `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors PASS` (`29/29` files, `0` findings).
  - **Blinded 2-Arch Panel Adjudication (`0` P0, `1` Confirmed P1, `6` Non-Blocking P2):**
    - **Panel A (`vibe`, `mistral-large-4-0`, `180.9s`, `rc=0`):** Read all `29/29` files (`63` RO `file_system.read_file` calls, `1` denied `bash`) and returned **`PASS` (`P0: 0 | P1: 0 | P2: 2`)**.
    - **Panel B (`hermes`, `deepseek/deepseek-v4.1-flash-1017`, `372.5s`, `rc=1` at `--max-turns 48` cap after reading all `29/29` files):** Returned **`REVISE` (`P0: 0 | P1: 1 | P2: 5`)**.
    - **Host Adjudication of `P1-1` (`CONFIRMED HOLD`):** Panel B caught a real claim-vs-proof gap in `W4`: `STAGE1_REPORT.md:14, 26`, `ASTRA_WS_WAVE2_RECEIPT.md:14, 25`, and `STAGE1_VERDICT.json:34, 37, 92-95` promote `W4` under **`A(24,8,6) <= 88`** and **`"full dichotomy (johnson88_conditional_extension)"`**, omitting from `honest_boundaries` that `CWCSiliQuantCert.lean:1027-1034` (`cliqueCover_extension88`) and `:1982-2005` (`johnson88_conditional_extension`) **assume** `cliques.length <= 65` / `(filterB (fun r => !(r j)) rows).length <= 65` as unproven hypotheses in the `colDegree = 23` branch (`A(24,8,6) <= 92` and `max_deg <= 22 -> M <= 88` are proved as incidence lemmas, while `ext <= 65` for `colDegree = 23` is not formalized).
  - **Snapshot Isolation:** Staged read-only at `$HOME/.cache/aletheia-snaps/ws_wave2_audit/` (`29` files `0444` / dirs `0555`, `diff -rq` = 0, `aletheia audit-check PASS`), audited with blinded prompt `sha256:5bec5c6219c025bf573dc5c3680de47514c1579be76261efc71ff35cb5e0c436` (`0` model/vendor/tier/CLI/host-path tokens), and cleanly deleted post-audit (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Scope & Method | Observed Result |
|---|---|---|
| **Isolated `lake build`** | Separate temp copy `/tmp/ws_wave2_lean.*` (`LEAN_NUM_THREADS=1`, `leanprover/lean4:v4.36.0`, `"packages": []`, auto-cleaned) | **`3/3` `RC=0`**, `7` jobs/pkg, **`0` errors, `0` warnings** |
| **Live `VerifyAxioms.lean`** | `lake env lean VerifyAxioms.lean` on `W4`, `W5`, `W6` + 1-to-1 AST declaration parity | **`431/431` literal `[]` (`does not depend on any axioms`)**, **`0 B` stderr** (`W4: 162/162`, `W5: 168/168`, `W6: 101/101`, exact 1-to-1 name & order match) |
| **Independent Kernel Replay (`leanchecker --fresh`)** | `lake env leanchecker --fresh <Mod>` on all `6/6` modules | **`6/6 RC=0`**: `CWCSiliQuantCert` (`44.35s`), `W4 VerifyAxioms` (`43.31s`), `F4OctonionCert` (`79.35s`), `W5 VerifyAxioms` (`75.10s`), `SSMLambda0Cert` (`50.54s`), `W6 VerifyAxioms` (`46.39s`) |
| **Pure-`Init` & Banned-Token Audit** | AST/regex scan + live `lean` `lemma` test (`leanprover/lean4:v4.36.0`) | `431` top-level `theorem`s (`0` `lemma`/`example`/`private`/`axiom`/`sorry`/`admit`/`native_decide`/`unsafe`/`partial`/`opaque`/`noncomputable`/`implemented_by`/`macro`/`syntax`/`elab`); `lemma` rejected (`RC=1`); `set_option` (`1` in W4, `13` in W5) limited to `maxRecDepth`/`maxHeartbeats` |
| **`3x -I` Python Matrix (`W4`, `W5`, `W6`)** | `-I -B`, `-I -O -B`, `-I -B -W error` on `--check` + `unittest.defaultTestLoader.discover` in isolated temp copy | **`9/9` `--check` `RC=0`**, **`0 B` stderr**, bit-exact JSON (`7af0dbc3721d`, `904acce99bc8`, `3402e4fdf732`), **`84/84` UT (`30+27+27`)**, **`18/18` R5**, **`0` bare `assert`s**, per-script RSS: `22,428` / `20,508` / `17,388 KiB` |
| **`29/29` SHA-256 & Cross-Artifact Parity** | Hash check vs `ASTRA_WS_WAVE2_RECEIPT.md` + JSON/report parity script | **`29/29` SHA-256 match**; `w4_results.json`, `w5_results.json`, `w6_results.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` numeric tables match (modulo `P1-1` & `P2-4/5`) |
| **`aletheia audit-check`** | `--lean-audit --allow-project-import ... --safety-scan --include-host-hygiene --strict-ancestors` | **Study (`29/29`):** `PASS` (`0` findings); **Snapshot (`29/29`):** `PASS` (`0` findings); **Outputs:** `PASS` |

---

## 2. Track-by-Track Mathematical & Engineering Verification

### Track W4 (`w4_cwc_siliquant/`, `CWCSiliQuantCert.lean` `162/162 []` — `HOLD` on `P1-1`)
- **Verified Sound Mathematics (`0 P0`):**
  - Binary–Euclidean identities (`binaryIdentity`, `weightSix`, `bitVec24_weightSix`) and signed lifts (`liftSameDist`, `liftCrossGeHamming`, `liftCrossEight`) accurately show full `64`-sign lift yields `4,864` directions with `d_E^2 = 4` (`signs6OneFlip_distance4`) while `evenParityPacking32` (`32` even-parity signs) yields `2,432` directions with uniform **`d_E^2 = 8`** and is optimal among `d_H >= 2` 6-bit sign codes.
  - Universal `Int^6` decoder (`optEvenSign6_even`, `optEvenSign6_optimal`) proves greedy sign-flipping at minimum `|x_i|` attains the exact maximum inner product over all `32` even-parity masks.
  - Parseval flat ceiling (`flat24_hadamard_ceiling`) proves `4 * |dot x v|^2 <= (24 * c^2) * 6` (`cos^2 <= 1/4`, `<= 1.2494 dB`) for bounded 24-vectors and weight-6 ternary vectors.
  - Python `w4_cwc_siliquant.py` (`76` supports: `64` `GF(4)` quadratic transversals + `12` `K_6 \ M` supports, uniform degree `19`, `2,850` pairs checked, `0/50` decoder mismatches, `6/6` R5 controls) and paired `1,024`-block/regime benchmarks honestly report `PARTIAL`: even CWC (`2.6360 dB`) beats sparse null (`2.4933`), dense null (`2.6000`), and top-2 RTN (`2.3203`) on 6-sparse outliers, loses to dense null on cubed-Gaussian (`2.4519` vs `2.6000`) and Gaussian (`2.4138` vs `2.6265`), and degrades under Paley `H_24` rotation (`-0.2398 dB`, `2.3962`, `cos^2 = 0.4214` vs dense 1-bit RTN `4.4903`, `0.6375`).
- **Blocking Defect (`P1-1`):** See §4 (`johnson88_conditional_extension` and `cliqueCover_extension88` assume `ext <= 65` / `cliques.length <= 65` rather than proving `A(24,8,6) <= 88` unconditionally, contradicting the `"full dichotomy"` claim in `STAGE1_REPORT.md:26` and `ASTRA_WS_WAVE2_RECEIPT.md:25`).

### Track W5 (`w5_f4_holosphere/`, `F4OctonionCert.lean` `168/168 []` — `BLINDED_PASS`)
- **Verified Clean-Room Algebra & Representation Split (`0 P0 | 0 P1`):**
  - Reflective polynomial normalization (`cert_sound` / `rcert_sound`, proved via `evalPoly_*` and `evalRExpr_norm`) certifies `quat_assoc`, `oct_left_alt`, `oct_right_alt`, `oct_norm_mul`, `oct_nonassoc_witness`, `oct_jacobi_defect` (`-12 e_7`), `oct_right_nucleus_scalar`, and `oct_left_endo_scalar` (`End_{O_L}(O) = R I_8`).
  - Jordanator contrast is exact: `j3_diag_offdiag_jordan_zero` (universal over `diag3 a b c` × arbitrary `Mat3Oct`) vs `j4_jordanator_24` / `j4_jordanator_42` (`4×` integer scale `-2 e_6` / `+2 e_6` matching exact rational `-1/2 e_6` / `+1/2 e_6` at 1-based `(2,4)`/`(4,2)`, all other 14 entries `0`, `j4_not_jordan`).
  - Cartan & Albert invariants match exact Molien series and `HoloSphere` phase transitions: `W(F_4)` (`1,152`, `[0,1,0,1,0,2,0,3]`, `f4_general_quartic_isotropic` + `J6_b4_invariant` + `J6_r4_2` + `J6_separates_orbits` -> accuracy `[1/3..1/3, 1]`, `362/576` unaveraged quartic breaks, Hessian rank `0` for `deg < 6` vs `J_6` `-2/-2/-2` short, `+2/+2/+2` long, rank `3` on `(1,2,3,5)`), `W(B_4)` (`384`, `[0,1,0,2,0,3,0,5]`, `[1/2,1/2,1/2,1,1,1]`), `J_3(O)_0` `S_3` (`6`, `[0,1,1,1,1,2,1,2]`, `s3_j3o0_det3_invariant_odd_separates` -> `[1/2,1/2,1,1,1,1]`), and `S_3 × Z_2` (`12`, `[0,1,0,1,0,2,0,2]`, `s3_j3o0_even_deg2_deg4_isotropic` -> `[1/2..1/2, 1]`).
  - Clean-room `lic=null` integrity (`0` third-party code markers) and honest boundaries (`STAGE1_VERDICT.json:234-237`: diagonal × arbitrary + 30 dense rational pairs, synthetic section-orbit regression) are accurately disclosed.

### Track W6 (`w6_ssm_lambda0/`, `SSMLambda0Cert.lean` `101/101 []` — `BLINDED_PASS`)
- **Verified Exact Reset Algebra & 2-Hop Boundary (`0 P0 | 0 P1`):**
  - Affine monoid decomposition (`runDoc_affine`, `runCorpus_append`, `corpus_difference`) and zero-cross-talk laws (`runCorpus_zero_last`, `zero_cross_talk_perturbation`, `runCorpusVec_zero_last`, `vec_zero_cross_talk`) hold with zero spectral-radius hypotheses.
  - Geometric tail (`two_hop_correction`, `three_hop_correction`), `explosive_leakage_two_pow` (`2^m ≠ 0` at `lam = 1` vs `0` at `lam = 0`), `concrete_leakage_witness` (`4096` vs `0` at `m = 12`), `cleanSum_perm` (`ListPerm`), `canonical_top_k_prefix_invariance` vs `unreset_not_perm_invariant`, and 2-hop erasure (`reset_kills_cross_doc_chain`) + `bridgeNote_correct` / `summary_bridge_restores_chain` are all non-vacuous and kernel-checked.
  - Exact `Fraction` oracle (`0` residuals across scalar, `8×8` matrix, geometric tails `lam ∈ {1, 1/2, 1/10}`, `12` explosive distractors, `24` BM25 permutations, and 2-hop reset `0` vs bridge `1`), `d=16` Walsh SSM benchmark (`480/480` clean BM25 `0.0` drift vs `unreset λ=1` `60/480` at `K=64, a=1.015`, honest 2-hop `480/480` null reads / `34/480` tie-rule chance vs `summary_bridge_lambda0` `480/480`), `6/6` R5 controls, and clean-room `lic=null` integrity all reconcile cleanly.

---

## 3. Blinded Multi-Arch Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `180.9s`, `rc=0`, `11` assistant turns, `63` RO `file_system.read_file` / `1` denied `bash`, `838,685 B` log (`a856fb60...`), `8,836 B` extracted (`b9439686...`) | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 2`) | Confirmed `0 P0`, full `29/29` read coverage, exact JSON/report reconciliation; `P2-1, P2-2` (`set_option`) merged with Panel B `P2-1` into **`P2-1`** (exact 1-indexed line citations corrected). |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `372.5s`, `rc=1` (hit `--max-turns 48` after reading all `29/29` files and emitting complete report), `11,932 B` log (`e46a92b2...`) | **`REVISE`** (`P0: 0 \| P1: 1 \| P2: 5`) | **`P1-1` (`CONFIRMED`):** `A(24,8,6) <= 88` conditional `ext <= 65` hypothesis is undisclosed and mislabeled `"full dichotomy"` in `STAGE1_REPORT.md:26` & `ASTRA_WS_WAVE2_RECEIPT.md:25`. `P2-1..P2-5` retained as `P2-1..P2-5`. |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14.8` | Isolated `lake build` (`0w`), live `VerifyAxioms.lean` (`431/431 []`), `6/6 leanchecker --fresh RC=0`, `3x -I` (`84/84` UT, `18/18` R5), `29/29` SHA-256, `audit-check PASS`, `SNAP_GONE=1` | **`HOLD`** (`P0: 0 \| P1: 1 \| P2: 6`) | **`W5` & `W6` PASS (`0 P0 | 0 P1`); `W4` HELD on `P1-1` pending report/verdict/receipt rewording (or `ext <= 65` proof).** |

Full verbatim critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WS_WAVE2_CRITIQUES.md`.

---

## 4. Blocking `P1` & Non-Blocking `P2` Findings (`P0: 0 | P1: 1 | P2: 6`)

### Blocking `P1` (`1`)
1. **`P1-1` (Panel B `P1-1` — Confirmed): `W4` `A(24,8,6) <= 88` is conditional on an unproven `ext <= 65` hypothesis, contradicting `"full dichotomy"` wording.**
   - **Evidence:** `w4_cwc_siliquant/CWCSiliQuantCert.lean:1027-1034` (`cliqueCover_extension88`) takes `(hlen : cliques.length <= 65)` as an unproven premise, and `:1982-2005` (`johnson88_conditional_extension`) assumes `hbranch : colDegree rows j <= 22 ∨ (colDegree rows j = 23 ∧ (filterB (fun r => !(r j)) rows).length <= 65)`. Nothing in `CWCSiliQuantCert.lean` or `w4_cwc_siliquant.py` proves `ext <= 65` when `colDegree = 23` (unlike `LuminaBench`'s `71`-module `65`-clique partition of orbits `17673`/`18513`); furthermore, `johnson92_of_degree23` (`:1757-1765`), `johnson23_of_degree5` (`:1820-1828`), and `disjointWeight4_bound5` (`:1830-1838`) take `colDegree` bounds separately rather than composing an end-to-end `A(24,8,6)` bound from `hammingDist >= 8`.
   - **Misalignment:** `STAGE1_REPORT.md:14, 26` claims `"A(24,8,6) <= 88"` and `"full dichotomy (johnson88_conditional_extension)"`; `ASTRA_WS_WAVE2_RECEIPT.md:14, 25` repeats `"A(24,8,6) <= 88"` and `"general K-clique cover (23 + 65 = 88) & full dichotomy"`; and `STAGE1_VERDICT.json:34, 37, 92-95` titles W4 `A(24,8,6) <= 88` / `STAGE1_ALGEBRA_PROMOTED_BENCHMARK_SCOPED` while omitting this unproven `ext <= 65` dependency from `honest_boundaries`. *(By contrast, `w4_cwc_siliquant.py:174` accurately labels it `"conditional_cover": 88`.)*
   - **Required Fix Before `SOP-14` Promotion:** Update `STAGE1_REPORT.md:14, 26`, `STAGE1_VERDICT.json:34, 37, 92-95`, and `ASTRA_WS_WAVE2_RECEIPT.md:14, 25` to state clearly that Lean proves `A(24,8,6) <= 92` (at `colDegree <= 23`), `M <= 88` under `max_deg <= 22`, and **conditional** `23 + ext <= 88` assuming `ext <= 65` / `cliques.length <= 65` (with the `colDegree = 23` clique-cover reduction unmechanized) — **or** formalize the `ext <= 65` proof in `CWCSiliQuantCert.lean`.

### Non-Blocking `P2` Observations (`6`)
1. **`P2-1` (Panel A `P2-1, P2-2` + Panel B `P2-1`):** `CWCSiliQuantCert.lean:9` uses file-global `set_option maxRecDepth 20000`, and `F4OctonionCert.lean:1017, 1818-1819, 1860-1861, 1868-1869, 1902-1903, 2044-2045, 2296-2297` uses `13` scoped `set_option maxRecDepth/maxHeartbeats ... in` lines. *(Panel A cited `:8`, `:1016`, `:1859-1860` off-by-1.)* Permitted resource knobs (`0` axioms added, `0` kernel bypasses, `aletheia audit-check PASS`), though W4's `:9` can be scoped with `in`.
2. **`P2-2` (Panel B `P2-2`):** `w5_f4_holosphere.py:584-586` and `w6_ssm_lambda0.py:413-426` enforce benchmark transitions via `require(...)`, causing runs to fail closed (`ValueError`) rather than allowing `w5_results.json`/`w6_results.json` to record sub-threshold accuracies. Appropriate for verification gates, worth labeling as asserted invariants.
3. **`P2-3` (Panel B `P2-3`):** `w4_cwc_siliquant.py:204` uses `fast_dot = getattr(math, "sumprod", dot)`, silently changing floating-point summation on Python `< 3.12` and altering `w4_results.json` SHA-256 (`7af0dbc3721d` on `3.14.8`). Pin one implementation or require `Python >= 3.12`.
4. **`P2-4` (Panel B `P2-4`):** W4 peak RSS mismatch: `W4_DEVIN_RECEIPT.md:58` records `22,420 KiB (21.9 MiB)` (matching host measurement `22,428 KiB` = `21.90 MiB`), whereas `STAGE1_REPORT.md:14`, `STAGE1_VERDICT.json:16, 60`, and `ASTRA_WS_WAVE2_RECEIPT.md:14, 65` record `22.1 MiB`.
5. **`P2-5` (Panel B `P2-5`):** `STAGE1_REPORT.md:84-87` tabulates `4` of the `6` `K x a` single-doc rows from `W6_DEVIN_RECEIPT.md:36-43` and `w6_results.json` (omitting `K=4, a=1.015` -> `291/114/452` and `K=16, a=0.985` -> `120/67/437` without a selected-rows note).
6. **`P2-6` (Host Observation):** `test_w4_cwc_siliquant.py:9` omits `sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))` (unlike `test_w5_f4_holosphere.py:10` and `test_w6_ssm_lambda0.py:10`), so literal `python3 -I -m unittest test_w4_cwc_siliquant.py` fails with `ModuleNotFoundError` under `-I` (acknowledged in `W4_DEVIN_RECEIPT.md:59-61`; `discover(".", ...)` passes `10/10` with `0 B` stderr). Also `--check` unconditionally rewrites `w*_results.json` in place (`w4:348`, `w5:619`, `w6:446`).

---

## 5. Sign-Off Disposition

**`HOLD` (`P0: 0 | P1: 1 | P2: 6`)** — **`W5` (`168/168 []`) and `W6` (`101/101 []`) pass blinded scrutiny (`0 P0 | 0 P1`), while `W4` (`162/162 []`) is held on `P1-1` (`STAGE1_REPORT.md:14,26`, `ASTRA_WS_WAVE2_RECEIPT.md:14,25`, and `STAGE1_VERDICT.json:34,37,92-95` must downgrade the `"full dichotomy"` / `A(24,8,6) <= 88` wording to disclose the unproven `ext <= 65` hypothesis at `colDegree = 23`, or formalize `ext <= 65` in Lean) prior to `SOP-14` promotion.** All kernel checks (`431/431 []`, `6/6 leanchecker --fresh RC=0`), `3x -I` Python suites (`84/84` UT, `18/18` R5, `0 B` stderr), `29/29` SHA-256 parity, `aletheia audit-check PASS`, and teardown (`SNAP_GONE=1`, `PYCACHE=0`, `0` `.lake/`) are verified.
