# SOP-11 / SOP-20 R2 External 2-CLI Adversarial Re-Audit Report — Track S203 (`EXP-Q101b`: Petersen `P_10 = KG(5,2)`, Pure-`Init` Lean `4.36.0`, Aquarius/Unit-Dials CRT, Winding, & `Had.16.3 -3/7`)

- **Audit Target:** `$HOME/Projects/expedition/track-s203-petersen-lean/` (`9` files, `5,949` lines, `276,598 B`) — pre-PR closure audit for `Foundation-0/math0` (plus `quotient-lp-bounds` & `bayt-al-hikma`).
- **Prior Baseline:** `AUDIT-S203-PETERSEN-LEAN-R1.md` (`1c6ff54a6062a0e7692216b4b34df1d07ae2069f44e6c284780558dc208a4bb8`, `4H + 9M + 6L = 19` findings).
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`eb6ef655ac8e6d721176cec46f9c3af0f3f16ffd96f1b44b264d7856c7109166`): `overall_pass = true`, `5/5` `kill_gates = true`, `35/35` pure-`Init` Lean `4.36.0` theorems (`0` axioms), `25/25` `R5` controls killed, `payload_sha256 = 1c9fa9d6486ef2d1ac390498c9f25ca8f9d31ba030a5d218601abc9bb0018351`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/Claude invocations, `0` `__pycache__`/`.lake`/symlinks retained in track dir), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/internal-ID/home-path strings), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s203_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `0444`/`0555`, `TARGET_PARITY_OK=1`, `SNAP_MANIFEST_OK=9/9`, shared SHA-256 `c05119fa58748332832ef7a8c51fc3aa88ea75806469af11ffcd5989d55819a5`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**).
- **Substitute 2nd-CLI Authorization:** `muse` (`1.4.25-R9361.1`, `muse-wonder-full-1.0`) hit HTTP `429` (`Subscription quota exhausted` until `2026-11-30T00:00:00Z`, `weekly.used_percent=100`); `opencode-go` (`gpt-6-luna`) also hit its weekly usage limit (`429`). Coordinator (`#5002`) authorized `qwen` (`0.29.0`, `qwen4-max` in read-only `--approval-mode plan --chat-recording=false`, distinct model family from `vibe`/`mistral-large-4-0` and ZERO Claude).
- **Joint Adjudicated R2 Disposition:** **`PASS (CLEARED FOR FOUNDATION-0/MATH0 PR; 4/4 R1 HIGH CLOSED; 0 HIGH; 5 NON-BLOCKING VERIFIER-HARDENING MED + 7 LOW)`** — **`HIGH=0, MED=5, LOW=7`**
  - **R1 Closure Scorecard:** **`17/19 CLOSED` (`4/4 HIGH`, `7/9 MED`, `6/6 LOW`)**, **`2/19 PARTIAL`** (`S203-M7`, `S203-M9`), **`0 OPEN`**.
  - **Raw External Verdicts:** `qwen` (`0.29.0`, `qwen4-max`): **`NEEDS-FIX | HIGH=1 | MED=3 | LOW=5`** *(adjudicated `0H/5M/7L` — downgrading `Qwen H1` AST-gate bypass to `R2-M1`, matching R1 `S203-M7` `MED`, because `verify_s203_exact.py` itself has `0` floats/`pow`/`importlib`/`builtins`/`div`/`assert` and `PetersenAndDials.lean` is `100%` kernel-checked)*; `vibe` (`3.1.4`, `mistral-large-4-0`): **`PASS | HIGH=0 | MED=2 | LOW=5`**.
  - **Adjudication Summary:** Live deterministic verification confirms that **all `4` R1 `HIGH` blockers (`S203-H1..H4`) and `35/35` pure-`Init` Lean `4.36.0` zero-axiom theorems are genuinely closed and mathematically sound**: `lake build`, `lake env leanchecker --fresh PetersenAndDials`, and `lake env lean VerifyAxioms.lean` (`--check --live-lean`, `RC=0`) pass with `0` axioms (`packages=[]`, matching `axiom_audit.log` verbatim); `3x -I` `--check` parity passes (`294 B`, `e1b8a235...`); `--test` passes (`1` test, `25/25` R5 controls killed); `aletheia 2.1.0 audit-check` passes (`9/9` files, `0` leaks/asserts/safety); and `dcPolyOpt_sound`/`p10_colorings_exact`, `w9_sign_mirror_p97_counts` (`orbit97`), ordered `VerifyAxioms` + `35x` `'dummy'` rejection, and real graph-checked `C_5` peeling + blossom separation on $P_{10}$ and Blanuša are all verified. Remaining findings (`5` `MED`, `7` `LOW`) are strictly non-blocking verifier-script hardening notes (`R2-M1` AST gate bypasses via `pow`/`importlib`/`globals`/`__truediv__`/aliased `Fraction`; `R2-M2` `STAGE1_VERDICT.json` omitting `axiom_verification_mode`; `R2-M3` `loads_strict_json` missing duplicate-key rejection; `R2-M4` static-mode `parse_lean_constants` arm-label/comment/Char gaps; `R2-M5` sufficient dual check for `>15` edges; plus `7` `LOW` polish notes).

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`9` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`qwen` (`0.29.0`)** *(auth `#5002`)* | `qwen4-max` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 620 qwen -m qwen4-max --approval-mode plan --chat-recording=false --advisor off --max-session-turns 35 --max-wall-time 10m --output-format stream-json "<BLIND_PROMPT_QWEN>"` *(initial `360s` run aborted code `55`; `muse` & `opencode-go` returned `429` weekly quota)* | `c05119fa58748332832ef7a8c51fc3aa88ea75806469af11ffcd5989d55819a5` (`9` files, `0444`) | `RC=0` (`5` turns, `0` delegation/shell/write; `27` `read_file` + `5` `grep_search` = `32` tools, `permission_denials=[]`; `515,007` in / `229,991` cached / `48,429` out tok; `476.14s`; JSONL `211,558 B` `2342bbde...` / text `160 L`, `21,235 B` `7bf9a6e6...`) | **`NEEDS-FIX \| HIGH=1 \| MED=3 \| LOW=5`** *(adjudicated `0H/5M/7L`)* |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_VIBE>` | `c05119fa58748332832ef7a8c51fc3aa88ea75806469af11ffcd5989d55819a5` (`9` files, `0444`) | `RC=0` (`read_file`-only, bash/write/delegation disabled; `42 L`, `5,270 B` text `0bc146e3...`) | **`PASS \| HIGH=0 \| MED=2 \| LOW=5`** |

### Audited `Track S203` File Manifest (`TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `PetersenAndDials.lean` (`790258ca355d1a846f56c5d9295d3f1d8566fca92da0fbe695b8e8b460482698`, `179,065 B`, `3,878 L`)
- `VerifyAxioms.lean` (`54104d7898036009386962d460c40908e77cf9f83671d50585bad5bf54c6bb62`, `2,583 B`, `44 L`)
- `verify_s203_exact.py` (`e850767ed9846704d10471d973b5d106f5a5bae3d1c2b3f697774f3c8f843d7a`, `71,445 B`, `1,629 L`)
- `STAGE1_VERDICT.json` (`eb6ef655ac8e6d721176cec46f9c3af0f3f16ffd96f1b44b264d7856c7109166`, `6,438 B`, `255 L`)
- `STAGE1_REPORT.md` (`654c08b8fd6a23153197130bec0abb7b4a7123fdd6a60df68c1f1b19431e97f2`, `14,066 B`, `96 L`)
- `axiom_audit.log` (`8d97bae75fcb1cd9d3d6beed05a114064ee2f05a408ba5be4d7f5ae59b55a0b8`, `2,732 B`, `35 L`)
- `lakefile.toml` (`0de61f7988ffdebc63b2de46f26f4d08087fc89e571c750772ad3cdc16433da7`, `122 B`, `6 L`)
- `lake-manifest.json` (`024b3d2607d191e706a453fc889915b6aa9a8dee63f4b7a6fcbd966322973321`, `122 B`, `5 L`)
- `lean-toolchain` (`582a63f8f9c5128067b88778c1051cf1464c3ca9d57b9325025c051c29b774a`, `25 B`, `1 L`)

---

## 2. R1 -> R2 Closure Verification Matrix (`17/19 CLOSED`, `2/19 PARTIAL`, `0 OPEN`)

| R1 ID | R1 Sev | R2 Closure Adjudication & Verified `file:line` Evidence | R2 Status |
| :--- | :--- | :--- | :--- |
| **`S203-H1`** | `HIGH` | `dcPolyOpt_sound` (`PetersenAndDials.lean:1524-1757`), `p10_colorings_exact` (`:1759-1761`), `petersenFactored_all` (`:1763-1790`), and `p10_chrom_poly_algebraic_match` (`:1792-1799`) formally link `countColoringsList k (List.range 10) edgesFromAdj10` over `p10Adj`/`p10Edge` to `petersenCoeffs` and `petersenFactoredEval t` for all `k : Nat` and `t : Int`. | **CLOSED** |
| **`S203-H2`** | `HIGH` | `orbit97`, `signMirror97`, `canonMirror97`, `orbit97_size_and_mem`, and `w9_sign_mirror_p97_counts` (`PetersenAndDials.lean:2948-3276`) formalize `Z/2 x Z/2` sign-mirror orbits on `Fin 97 x Fin 97`, prove `canonMirror97` membership equivalence, size `2` vs `4`, and partition sum `2304*4 + 48*2 = 9312`. | **CLOSED** |
| **`S203-H3`** | `HIGH` | `validate_lean_axiom_lines` (`verify_s203_exact.py:1151-1183`) enforces ordered 1-to-1 `'PetersenAndDials.<name>' does not depend on any axioms` lines (`r5_dummy_axiom_log_35x`, `r5_duplicate_axiom_log`, `r5_short_axiom_log` all fail closed), and `--check` stdout labels `axiom_verification_mode` (`:1616`; missing JSON field logged as `R2-M2`). | **CLOSED** |
| **`S203-H4`** | `HIGH` | `verify_cochain_peeling_invariant` (`verify_s203_exact.py:470-493`), `verify_c5_blossom_bounds` (`:496-544`), and `verify_cochain_peeling_and_blossom_separation` (`:547-575`) verify real graph-cycle peeling and induced `C_5` blossom-cut separation (`5/2 > 2` vs `5/3 <= 2`) on both $P_{10}$ and Blanuša, paired with Lean `p10_cochain_peeling_cycle_invariant` (`PetersenAndDials.lean:2329-2339`; minor unused-binder notes in `R2-L1`/`R2-L2`). | **CLOSED** |
| **`S203-M1`** | `MED` | Sylvester `-1/3` dual `{5: 1/3, 10: 1/3, 15: -1/3}` proved in Lean (`sylvester_s0_dual_certificate_exact` `:3503`, `sylvester_s0_dual_simplex_lower_bound` `:3510`) and Python (`verify_s203_exact.py:1005-1006`). | **CLOSED** |
| **`S203-M2`** | `MED` | `p10_four_coloring_valid_and_gap` (`PetersenAndDials.lean:2360-2509`) replaces arithmetic tautologies with `p10_fractional_cover_dual_lb` (`3 * B <= sumListNat w` from `p10_matching_size_le_five`) alongside `6`-PM cover `2` and `p10_no_three_edge_coloring`. | **CLOSED** |
| **`S203-M3`** | `MED` | `had16_3_s0_dual_simplex_lower_bound` (`PetersenAndDials.lean:3448-3501`) quantifies `∀ r : Fin 15` over rows `1..15` and carries explicit nonnegativity `_hw_nonneg` (`R2-L4` notes `_hw_nonneg` is unused in the proof). | **CLOSED** |
| **`S203-M4`** | `MED` | `unit_dials_sunzi_105_and_qin_20` (`PetersenAndDials.lean:2614-2713`) proves `Fin 105` and `Fin 20` bidirectional bijections, full ring homomorphisms (`phi105_ring_hom_fin105`), and `(4,6)` non-coprime `12`-class feasibility. | **CLOSED** |
| **`S203-M5`** | `MED` | `tFast_eq_sumAltRunsGe3` (`:3861`) and `kenwu_pr27_roller_coaster_n17_witness` (`:3867-3875`) certify `sumAltRunsGe3 = 798783`, mirror sums `26` at `i in {3, 5}`, oddness on all `6` remaining pairs, midpoint `7`, and inline rule docs (`:3563-3567`). | **CLOSED** |
| **`S203-M6`** | `MED` | `verify_stage1_report` (`verify_s203_exact.py:1335-1349`) verifies `STAGE1_REPORT.md` hash/count parity, `payload` embeds `verifier_script_sha256` (`:1535`), and `kill_gates`/`overall_pass` (`:1492-1527`) are dynamically computed (`R2-L5` notes literal `True` in sub-dicts). | **CLOSED** |
| **`S203-M7`** | `MED` | `check_ast_zero_float_zero_div_zero_assert` (`:1284-1332`) now blocks `ast.Pow`, `getattr`, `operator`, `math`, and `Fraction('0.1')`; **however**, live reproduction confirmed builtin `pow(2, -1)`, `importlib`, `globals()["__builtins__"]`, `builtins`/`vars`, `(1).__truediv__(2)`, `Fraction as F`, `Fraction(s)`, and `Fraction.from_float(1)` still bypass (`R2-M1`). | **PARTIAL** |
| **`S203-M8`** | `MED` | `run_r5_must_fail_suite` (`verify_s203_exact.py:1352-1475`) verifies `25/25` controls with exact `caught_code == expected_code`; `r5_overweight_dual_matching` uses valid primal `[1/2]*6` hitting `DUAL_INFEASIBLE_MATCHING`, `r5_deg3_zero_charge_claim` calls `verify_w10_deg3_spectrum`, and `r5_bad_had16_dual_l1` calls `verify_hadamard_dual_certificate`. | **CLOSED** |
| **`S203-M9`** | `MED` | `is_strict_int`/`strict_json_equal` (`:137-138, 164-174`), `strip_lean_comments_and_strings` (`:1023-1075`), and `parse_lean_constants` (`:1083-1148`) were added; **however**, `parse_lean_constants` discards `p10Edge`/`had16_3RowList` match-arm labels and scans unstripped `src_text`, and `strip_lean_comments_and_strings` mis-parses `Char` `'"'` (`R2-M4`, static mode only). | **PARTIAL** |
| **`S203-L1`** | `LOW` | `p_whitney[-1] == 1` monicity explicitly asserted for RRT (`verify_s203_exact.py:613, 714, 720`; `R2-L7` notes general RRT divisor step). | **CLOSED** |
| **`S203-L2`** | `LOW` | `STAGE1_REPORT.md:19` accurately describes `Thm A10` (`bilateral_margin_q = 1/6`) and `Taa` coboundary telescope. | **CLOSED** |
| **`S203-L3`** | `LOW` | `check_graph_girth5` (`verify_s203_exact.py:244-254`) explicitly enforces adjacency length, duplicate neighbors, bounds, looplessness, symmetry, and `[3]` cubic regularity. | **CLOSED** |
| **`S203-L4`** | `LOW` | `from collections.abc import Callable, Sequence` imported at `verify_s203_exact.py:29`. | **CLOSED** |
| **`S203-L5`** | `LOW` | `count_proper_3_edge_colorings` (`verify_s203_exact.py:360-366`) documents `S_3`-canonical `6 * sols`, and docstring `:17` removes the stale SiliQuant cross-reference. | **CLOSED** |
| **`S203-L6`** | `LOW` | `verify_lean_artifacts` (`verify_s203_exact.py:1196-1198, 1271`) unconditionally requires `axiom_audit.log` and enforces exact equality with live stdout under `--live-lean`. | **CLOSED** |

---

## 3. Adjudicated R2 Findings (`HIGH=0, MED=5, LOW=7` — Non-Blocking for `math0` PR)

### `MED` Severity (Verifier-Script Hardening Notes)

1. **`R2-M1` [Qwen `HIGH-1`, Downgraded to `MED` per R1 `S203-M7` + Live-Reproduced] (`S203-M7` PARTIAL) — `check_ast_zero_float_zero_div_zero_assert` remains bypassable via builtin `pow`, `importlib`, `globals`/`builtins`, dunder `__truediv__`, and aliased/dynamic `Fraction`.**
   - **Location:** `verify_s203_exact.py:1284-1332`.
   - **Evidence:** Live reproduction confirmed all seven constructs pass `check_ast_zero_float_zero_div_zero_assert` with `{'float_nodes': 0, 'div_nodes': 0, 'pow_nodes': 0, 'assert_nodes': 0}`: `pow(2, -1)`, `import importlib; importlib.import_module("math").sqrt(2)`, `globals()["__builtins__"]["float"](1)`, `import builtins; vars(builtins)["flo"+"at"]("1.5")`, `(1).__truediv__(2)`, `from fractions import Fraction as F; F("0.1")`, and `s="0.1"; Fraction(s)`.
   - **Impact & Fix:** Actual `verify_s203_exact.py` contains `0` occurrences of any of these constructs (`STAGE1_VERDICT.json` math/purity unaffected; non-blocking for `math0` PR). Ban `pow`, `globals`, `vars`, `locals`, `hasattr`, `setattr`, `delattr`, `type`; modules `importlib`, `builtins`, `ctypes`, `pickle`, `marshal`; dunder/float attrs `__truediv__`, `__rtruediv__`, `__itruediv__`, `from_float`, `import_module`, `sqrt`, `exp`, `log`, `pow`, `__dict__`, `__globals__`, `__builtins__`; and resolve `Fraction` aliases/non-int arguments, with matching R5 controls.

2. **`R2-M2` [Qwen `MED-1` + Vibe `MED-1`, Live-Reproduced] — `STAGE1_VERDICT.json` omits `axiom_verification_mode` (`static_log_pinned` vs `live_lean_kernel_and_pinned_log`).**
   - **Location:** `verify_s203_exact.py:1273-1281, 1492-1501, 1616`.
   - **Evidence:** Only stdout (`:1616`) distinguishes `--live-lean` from default static mode; `compute_verdict_payload(..., run_live_lean=False)` produces an identical `STAGE1_VERDICT.json` (`lean_zero_axioms_35_of_35: true`) whether or not `leanchecker` ran. Live `--check --live-lean` independently passed (`RC=0`), confirming `35/35` zero-axiom theorems.
   - **Fix:** Record `axiom_verification_mode` in `part_a_lean_436` (and optionally require `--live-lean` or emit build/leanchecker RC receipt inside the payload).

3. **`R2-M3` [Qwen `MED-2`, Live-Reproduced] — `loads_strict_json` does not reject duplicate JSON keys.**
   - **Location:** `verify_s203_exact.py:160-161`.
   - **Evidence:** Live call `loads_strict_json('{"overall_pass": false, "overall_pass": true}')` returned `{'overall_pass': True}` (last-wins) because no `object_pairs_hook` is passed.
   - **Fix:** Add an `object_pairs_hook` raising `S203VerificationError("JSON_DUP_KEY", ...)` on repeated keys and add an R5 control.

4. **`R2-M4` [Qwen `MED-3` + Live-Reproduced `Char`/Comment Probes] (`S203-M9` PARTIAL) — Static Lean parser drops match-arm labels, parses unstripped comments, and `strip_lean_comments_and_strings` mis-parses `Char` `'"'`.**
   - **Location:** `verify_s203_exact.py:1023-1075, 1083-1148, 1243`.
   - **Evidence:**
     - `parse_lean_constants` (`:1107, 1112`) ignores match-arm labels (`| 0 =>` vs `| 1 =>`); live test swapping `| 0 => (0, 7)` and `| 1 => (0, 8)` labels passed `cross_bind_lean_constants`.
     - `parse_lean_constants(src_text)` (`:1243`) parses unstripped `src_text`; live test prepending `-- def targetN : Nat := 7349018265530947712856` before a mutated `targetN := 999` passed `cross_bind_lean_constants`.
     - `strip_lean_comments_and_strings` (`:1050-1071`) opens `in_string=True` on `'"'` inside a `Char` literal; live test `def q : Char := '"'\naxiom bogus : False\n` stripped `axiom bogus : False`. (All three are prevented in `--live-lean` by `lake build` + `VerifyAxioms.lean`.)
   - **Fix:** Run `parse_lean_constants` on comment/string-stripped source, validate exact arm labels `0..13,_` / `0..15,_`, and handle `'...'` `Char` literals in `strip_lean_comments_and_strings`.

5. **`R2-M5` [Vibe `MED-2`] — Dual-feasibility check in `verify_fractional_cover_and_dual` is non-exhaustive for `len(edges) > 15`.**
   - **Location:** `verify_s203_exact.py:433-463`.
   - **Evidence:** For `len(edges) <= 15` ($P_{10}$), all $2^{15}$ subsets are checked; for `> 15` (Blanuša `27` edges), only star-support (`y_e <= 1` on edges sharing a vertex) or global `max_y * (n_verts // 2) <= 1` is checked. Sound and fail-closed for Blanuša's shipped star dual (`y_e = 1` on vertex `0`), though incomplete for general non-star duals on larger graphs.
   - **Fix:** Enumerate matchings (branch-and-bound) for `27`-edge graphs or document the branch explicitly as a sufficient dual check.

### `LOW` Severity

1. **`R2-L1` [Qwen `L1`]:** `p10_cochain_peeling_cycle_invariant` (`PetersenAndDials.lean:2332-2339`) discards `isFiveCycle v0 v1 v2 v3 v4 = true` (`_`) and checks `c5MatchingMaxLe2` (`:2318-2327`) on abstract 5-cycle bits rather than `p10Edge` (real graph binding is in `p10_girth_five` `:570` + Python).
2. **`R2-L2` [Qwen `L2` + Live Repro]:** `verify_cochain_peeling_invariant` (`verify_s203_exact.py:490-492`) `COCHAIN_CYCLE_INV` check is an algebraic tautology once `COCHAIN_NOT_GRAPH_CYCLE` passes; sibling `verify_c5_blossom_bounds` (`:496-544`) leaves `adj` unused and does not check `cycle5` edges directly (live call accepted `K_4 - e + K_1`).
3. **`R2-L3` [Qwen `L3`]:** `build_blanusa_first_snark` (`verify_s203_exact.py:578-592`) verifies 18v, 27e, cubic, girth 5, $\chi'_f=3 < 4 = \chi'$, and `C_5` peeling+blossom on the Isaacs dot-product construction without an external canonical isomorphism check separating Blanuša 1st vs 2nd snark.
4. **`R2-L4` [Vibe `LOW-2`]:** `_hw_nonneg` in `had16_3_s0_dual_simplex_lower_bound` (`PetersenAndDials.lean:3450`) and `sylvester_s0_dual_simplex_lower_bound` (`:3512`) is unused by the Farkas proof (`3*sum w <= 7*M` holds for all integers `w_i`).
5. **`R2-L5` [Vibe `LOW-1` + `LOW-5`]:** Literal `True` booleans in return dicts (`verify_s203_exact.py:738, 831, 902, 1015, 1016`), and bare CLI execution without `--check`/`--test` (`:1584-1625`) skips `STAGE1_VERDICT.json` parity.
6. **`R2-L6` [Qwen `L4` + Vibe `LOW-3`]:** `verify_lean_artifacts` (`verify_s203_exact.py:1207`) regex `(?m)^theorem[ \t]+` matches only column-0 unannotated theorems (all 35 in `PetersenAndDials.lean` are column-0), and `verify_stage1_report` (`:1335-1349`) checks token presence rather than recomputing hashes inside itself (`compute_verdict_payload` + `--check` recomputes them).
7. **`R2-L7` [Qwen `L5` + Vibe `LOW-4`]:** `target_n_excluded_from_Z_and_Q` (`verify_s203_exact.py:720`) cites standard monic RRT without enumerating divisors of `targetN`, and `verify_winding_geometry` (`:851-864`) uses a seeded `random.Random(203)` multigraph where edge-incidence cancellation holds for every multigraph.

---

## 4. Deterministic CPU-Only Verification & Reproduction Ledger

1. **Live Lean `4.36.0` Kernel & Axiom Audit (`verify_s203_exact.py --check --live-lean`):**
   - **`PASS`** — `RC=0` in isolated temp copy (`.lake`/`.pyc` clean in track dir): `lake build`, `lake env leanchecker --fresh PetersenAndDials`, and `lake env lean VerifyAxioms.lean` all succeeded; **35/35** public theorems print `does not depend on any axioms` (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), matching `axiom_audit.log` verbatim; `axiom_verification_mode="live_lean_kernel_and_pinned_log"`, `payload_sha256="1c9fa9d6486ef2d1ac390498c9f25ca8f9d31ba030a5d218601abc9bb0018351"`.
2. **`3x -I` Parity & `--test` (`verify_s203_exact.py --check` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout (`294 B`, `sha256 = e1b8a235aefc22442ba373adba4bbd8f968cd978694403f1e5e9c35b1578896d`): `overall_pass=true`, `lean_theorems_zero_axioms=35`, `p10_integrality_gap_q="4/3"`, `had16_3_s0_val_d_q="-3/7"`, `r5_controls_killed=25`, `payload_sha256=1c9fa9d6486ef2d1ac390498c9f25ca8f9d31ba030a5d218601abc9bb0018351`; `--test` `Ran 1 test in 0.429s, OK`.
3. **`aletheia 2.1.0 audit-check` (`--lean-audit --allow-project-import PetersenAndDials --scripts verify_s203_exact.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** — `RC=0`, `9/9` files scanned, `1/1` R4 script `PASS`, `2/2` Lean files clean, `0` CRLF, `0` `__pycache__`, `0` bare asserts, `0` path/host leaks, `0` safety findings, `0` ancestor permission findings, `0` symlinks.
4. **Independent Pure-Python Verification & Live R2 Reproductions:**
   - Independent Python checks confirmed `KG(5,2)` 10v/15e with `3^10` brute-force `P(P_10, 3) = 120`, `targetN % 120 = 96` and exact prime factorization, Blanuša `18v`/`27e`/cubic/girth-5/5-edge induced `C_5`, CRT (`12`, `105`, `20`, `12`), `W8 D_12` (`24`), `W9 p=97` (`2352 = 2304 + 48`), `Had.16.3` `3/7` primal + dual `{1:1/7, 2:1/7, 3:1/7, 9:2/7, 15:-2/7}`, and `PR #27` `t = 798783`, mirror sums `[17,27,7,26,11,26,3,29]`, midpoint `7`.
   - Live Python `-B` reproductions confirmed `R2-M1` (`pow(2,-1)`, `importlib`, `globals()`, `builtins`/`vars`, `(1).__truediv__(2)`, `Fraction as F`, `Fraction(s)`), `R2-M2` (bare `--check` vs `STAGE1_VERDICT.json` lacking mode), `R2-M3` (duplicate JSON key last-wins), `R2-M4` (swapped match-arm labels, comment injection, `Char` `'"'` strip bug), and `R2-L2` (`K_4 - e + K_1` accepted by standalone `verify_c5_blossom_bounds`). Snapshot deleted cleanly (`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`).
