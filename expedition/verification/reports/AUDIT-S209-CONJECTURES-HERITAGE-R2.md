# SOP-11 / SOP-20 R2 External 2-CLI Adversarial Re-Audit Report — Track S209 (`EXP-Q106a`: Sidon/Singer/`C1a`/`OQP #23`, `LuminaBench +4`, & `ISMI`/`OpenITI` Heritage in Pure-`Init` Lean `4.36.0`)

- **Audit Target:** `$HOME/Projects/expedition/track-s209-formal-conjectures-ismi/` (`10` files, `6,917` lines, `340,437` B) — pre-PR closure audit for `Foundation-0/math0` (PR #11) and `Foundation-0/bayt-al-hikma`.
- **Prior Baseline:** `AUDIT-S209-CONJECTURES-HERITAGE-R1.md` (`808a611285f39bba7260658e2d745aa7b9c20e887c56d79a375aaa40d4eeaf4e`, `1H + 6M + 6L = 13` findings).
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`a8e016a2aa3bd6dd5ab45dabc96f45ed48f26766a353d5ca1642860884b50fa5`): `overall_pass = true`, `5/5` `kill_gates = true`, `lean_verification_mode = "live_lean_verified"`, `axiom_verification_mode = "live_lean_kernel_and_pinned_log"`, `live_lean_executed = true`, `21/21` pure-`Init` Lean `4.36.0` theorems (`0` axioms, `packages = []`), `20/20` `R5` controls killed, `payload_sha256 = 185ba31a6bdab56134ce7f291382dec322fe14bd5d363f7dd38bb00bef907fd5`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/CUDA/Claude/Muse invocations, `0` `__pycache__`/`.lake`/symlinks retained in target dir), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/SOP/council/home-path strings), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s209_r2_audit/snap/` (`PYTHONDONTWRITEBYTECODE=1`, `0444`/`0555`, `TARGET_PARITY_OK=1`, `SNAP_MANIFEST_OK=11/11` [`10` Track S209 files + R1 report], shared SHA-256 `b6d9c0e3d4d0ca1f3a4e90d545a28a1ebbff78ee5105d4879d459992526ab5fe`, `POST_AUDIT_SNAP_PARITY=1`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**, **`SNAP_PARENT_REMOVED_EMPTY=1`**).
- **Joint Adjudicated R2 Disposition:** **`PASS (CLEARED TO SHIP TO FOUNDATION-0/MATH0 PR #11 & FOUNDATION-0/BAYT-AL-HIKMA; S209-H1 & 6/6 R1 MED CLOSED; 0 HIGH; 0 MED; 5 NON-BLOCKING LOW)`** — **`HIGH=0, MED=0, LOW=5`**
  - **R1 Closure Scorecard:** **`12/13 CLOSED` (`1/1 HIGH`, `6/6 MED`, `5/6 LOW`)**, **`1/13 PARTIAL`** (`S209-L3`), **`0 OPEN`**.
  - **Raw External Verdicts:**
    - `vibe` (`3.1.4`, `mistral-large-4-0`): **`PASS | HIGH=0 | MED=0 | LOW=3`**
    - `qwen` (`0.29.0`, `qwen4-max`): **`PASS | HIGH=0 | MED=0 | LOW=3`**
  - **Adjudication Summary:** Live deterministic verification confirms that **`S209-H1` and all `6/6` R1 `MED` blockers (`S209-M1..M6`) are closed, `0` `HIGH` and `0` `MED` findings remain, and all `21/21` pure-`Init` Lean `4.36.0` theorems are non-vacuous and zero-axiom**: standalone isolated `lake build` (`Build completed successfully (4 jobs)`), `lake env leanchecker --fresh ConjecturesAndHeritage` (`RC=0`), and `lake env lean VerifyAxioms.lean` (`RC=0`, `LIVE_AXIOM_EXACT_MATCH=1`, `21/21` `'ConjecturesAndHeritage.<thm>' does not depend on any axioms`, `packages=[]`), plus `--check --live-lean` (`RC=0`, `a8e016a2...`, `0` `.lake` left behind) all pass; `3x -I` `--check` parity passes (`8,484` B, `a8e016a2aa3bd6dd5ab45dabc96f45ed48f26766a353d5ca1642860884b50fa5`); `--test` passes (`5/5` in `6.677s`, `20/20` R5 controls killed); `aletheia 2.1.0 mutate` kills `291/291` (`100.0%`, `0` survivors, `truncated = false`); and `aletheia 2.1.0 audit-check` passes (`10/10` files, `2/2` Lean files, `1/1` R4 script, `0` leaks/safety/CRLF/pycache/symlinks). Remaining `5` `LOW` items (`R2-L1..L5`) are strictly non-blocking AST/lexer edge-case hardening or scope/formatting notes.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`11` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --disabled-tools bash --disabled-tools write_file --disabled-tools edit --disabled-tools git_bash --disabled-tools task --auto-approve --trust --max-turns 35 --time-limit 360 --output text --output-dir <OUT_DIR> --prompt-file <BLIND_PROMPT>` | `b6d9c0e3d4d0ca1f3a4e90d545a28a1ebbff78ee5105d4879d459992526ab5fe` (`11` files, `0444`) | `RC=0` (`4` steps, `outcome=finished`, `read_file`-only; `303,260` in / `153,088` cached / `5,315` out / `308,575` total tok; text `52 L`, `5,568 B`, `c8d49ea9...`) | **`PASS \| HIGH=0 \| MED=0 \| LOW=3`** |
| **`qwen` (`0.29.0`)** | `qwen4-max` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --advisor off --allowed-tools read_file grep_search glob --exclude-tools edit write_file run_shell_command enter_worktree exit_worktree agent save_memory manage_memory --max-session-turns 48 --max-wall-time 900 --output-format stream-json -p "Execute the audit specified on stdin." < <BLIND_PROMPT>` | `b6d9c0e3d4d0ca1f3a4e90d545a28a1ebbff78ee5105d4879d459992526ab5fe` (`11` files, `0444`) | `RC=0`, `subtype=success, is_error=false` (`7` turns, `26` `read_file` + `5` `grep_search` = `31` read-only tools, `permission_denials=[]`; `821,753` in / `637,647` cache read / `32,445` out / `854,198` total tok; `343,384 ms`; JSONL `50 L`, `178,595 B`, `f96c08b3...` / result `54 L`, `6,609 B`, `57aa21ac...`) | **`PASS \| HIGH=0 \| MED=0 \| LOW=3`** |

### Audited `Track S209` File Manifest (`TARGET_PARITY_OK=1`, `POST_AUDIT_SNAP_PARITY=1`, `SNAP_DELETED=1`)
- `ConjecturesAndHeritage.lean` (`2766bcbf0a933cc1df82c993bb6c1f20a88ad889cda606c5a6d5dc0aaf2fa911`, `177,599 B`, `3,855 L`)
- `VerifyAxioms.lean` (`f1c7d428494bf92f30a2ac81372934bb0bea6408980a28ca9623390d0b5c0889`, `1,810 B`, `28 L`)
- `verify_s209_exact.py` (`9a0e754901dd1bef8f3acdfe4294becd879af6a1b261b63ce0edab00cc3b9d99`, `140,795 B`, `2,494 L`)
- `PREREG_S209.json` (`e89634491790067981dc9b1e9e8257e8776ff3951a8a414f1c43f093c8170205`, `4,005 B`, `156 L`)
- `STAGE1_VERDICT.json` (`a8e016a2aa3bd6dd5ab45dabc96f45ed48f26766a353d5ca1642860884b50fa5`, `8,484 B`, `290 L`)
- `STAGE1_REPORT.md` (`53d59a0c8d8f6210dfcdd69ed23ce993135ddf402346b2c77f01642674ab006a`, `5,512 B`, `59 L`)
- `axiom_audit.log` (`6f9f43acb7d0aff73516a0956740f1c54a257b1dc03d9ded08871b2b5cf621c0`, `1,931 B`, `21 L`)
- `lakefile.toml` (`1b620d8608927592248f78ed4282a69a9b73927ad68bba9174047331a93c9bcc`, `140 B`, `6 L`)
- `lake-manifest.json` (`2941d04f42616c4034786dad7df19f7112cbdeee38fec9055e41689c51a5a43b`, `136 B`, `7 L`)
- `lean-toolchain` (`582a63f8f9c5128067b88778c1051cf1464c3ca9d57b9325025c051c29b774a`, `25 B`, `1 L`)
- Snapshot also included `AUDIT-S209-CONJECTURES-HERITAGE-R1.md` (`808a611285f39bba7260658e2d745aa7b9c20e887c56d79a375aaa40d4eeaf4e`, `23,233 B`, `114 L`).

---

## 2. R1 -> R2 Closure Verification Matrix (`12/13 CLOSED`, `1/13 PARTIAL`, `0 OPEN`)

| R1 ID | R1 Sev | R2 Closure Adjudication & Verified `file:line` Evidence | R2 Status |
| :--- | :--- | :--- | :--- |
| **`S209-H1`** | `HIGH` | `pure_q_ast_and_r5_and_audit_pass` (`verify_s209_exact.py:1875-1883`) enforces all 6 `ast_hygiene` counts `== 0` plus `r5["killed"] == EXPECTED_R5_CONTROLS`; `check_kill_gates_match` (`:1807-1808`) dynamically binds `set(prereg["kill_gates"].keys())`; `gate_verification_scope` (`:1887-1900`, `STAGE1_VERDICT.json:12-26`) separates `in_script_checks` vs `external_cli_gates`; `lean_verification_mode`, `axiom_verification_mode`, and `live_lean_executed` are persisted (`:1621-1623`, `STAGE1_VERDICT.json:47, 52-53`); `render_stage1_report` (`:1649-1717`) conditions `Live Lean Kernel Check` and `N0` on `live_lean`; and `main` (`:2484`) defaults to `--live-lean` via isolated `tempfile.TemporaryDirectory()` (`check_live_lean_runs`, `:1506-1555`), passing `RC=0` with `0` `.lake` retained. | **CLOSED** |
| **`S209-M1`** | `MED` | All strengthened theorems verified in `ConjecturesAndHeritage.lean`: Thm 7 (`oqp23_welch_etf_d2_sic_gramian_exact`, `:1174-1182`) runs `oqpAllPairsGramianExact blochTet 6 2 = true` (all 16 pairs / 12 off-diagonals) + `oqpOffDiagCount = 12` + `oqpFrameSqSumCleared = 192`; Thm 8 (`unit_diameter_elim_budget_universal`, `:1790-1824`) proves universal `∀ n M, IsUnitUpperTri n M → applyRowSteps (unitUpperElimSteps M) M = identMat n ∧ length ≤ n*(n-1)`; Thm 12 (`heisenberg_group_assoc_and_word_sandwich`, `:2358-2407`) binds `heisMul` via `heisStepMul`/`heisEvalWord` + `heisWitnessWord_spec` + universal `a + b ≤ w.length` (`R2-L3` notes `heisDist` optimality beyond the sandwich is Python-checked); Thm 13 (`heisenberg_pair_variance_cleared_universal`, `:2832-2843`) proves the true `(a,b) ∈ Fin M × Fin M` double sum `heisPairLinearSum` & `6 * heisPairDevSqSum M = M^2*(M^2-1)`; Thm 14 (`rank_two_sharp_lower_bound_universal`, `:3238-3355`) proves `|rankTwoTightSeq q| = 4q-4`, no `IsLiftedZeroSum` subseq, and universal extension existence. | **CLOSED** |
| **`S209-M2`** | `MED` | `strip_lean_comments` (`verify_s209_exact.py:1297-1368`) uses a stateful lexer tracking nested `/- -/` (`depth`), `--`, `"..."` with escapes, and Char `'...'`; `parse_lean_constants` (`:1371-1397`) runs on stripped text with anchored regexes and `LEAN_DUP_CONST`; `verify_lean_artifacts` (`:1589-1607`) scans stripped `lean_code` & `verify_code` with whitespace-aware `(?:^|\s)import(?:\s|$)` and `BANNED_LEAN_TOKEN_RE` (including `set_option`, `simp`, `ac_rfl`, `omega`, `native_decide`, `bv_decide`, `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`). | **CLOSED** |
| **`S209-M3`** | `MED` | `validate_lakefile_toml` (`verify_s209_exact.py:1480-1504`) validates `lakefile.toml` via `tomllib.loads` (rejecting CRLF, `unix_home_path` leaks, `FORBIDDEN_LAKEFILE_OPTS`, `require`/`lean_exe`, and whitelisting top-level + `lean_lib` keys, which also blocks `leanOptions`); `verify_lean_artifacts` (`:1573-1576`) enforces `isinstance(manifest, dict)` (`LEAN_MANIFEST_TYPE`). | **CLOSED** |
| **`S209-M4`** | `MED` | `scan_python_ast_hygiene` (`verify_s209_exact.py:88-151, 296-411`) enforces `BANNED_IMPORTS` (`operator`, `importlib`, `builtins`, `math`, etc.), `BANNED_AST_NAMES` (`float`, `complex`, `pow`, `round`, `eval`, `exec`, `compile`, `__import__`, `__builtins__`, `builtins`, `getattr`, `globals`, etc.), `BANNED_AST_ATTRS`, `AugAssign` `/=`/`**=`, `Fraction` alias fixpoint, and strict 2-int-arg `Fraction(...)` calls (`TestS209Exact`:2089-2116 covers all R1 bypasses). | **CLOSED** |
| **`S209-M5`** | `MED` | `run_r5_must_fail_suite` (`verify_s209_exact.py:1775-1778`) routes `r5_conj18_corrupted_formula_rejected` directly to `check_conj18_graph(10, 5, 4)` (`CONJ18_DIAM_MISMATCH`), `r5_heisenberg_zero_var_rejected` directly to `check_heisenberg_mean_var_match(Fraction(1, 1), Fraction(0, 1), 2)` (`HEIS_VAR_MISMATCH`), and `r5_ibn_al_haytham_brief_typo_denom15` directly to `check_haytham_at(2, 15, 9, 17, 10)` (`IBN_HAYTHAM_CLOSED`). | **CLOSED** |
| **`S209-M6`** | `MED` | `require_strict_int` / `require_strict_int_list` / `strict_eq` (`verify_s209_exact.py:191-215`) enforce `type(val) is int` across PREREG schema, cross-binding, and all Pillar 1-3 verifiers (verified by unit tests rejecting `True`/`False`). | **CLOSED** |
| **`S209-L1`** | `LOW` | `heisenberg_dp_histogram` docstring (`verify_s209_exact.py:960`) and `STAGE1_VERDICT.json:116-119` (`heisenberg_cayley_bfs_verified_d_range: [1, 4]`) document the `+1`-generator `d <= 4` BFS-vs-DP equivalence scope. | **CLOSED** |
| **`S209-L2`** | `LOW` | `validate_prereg_schema` (`:419, 430-457`), `cross_bind_lean_constants` (`:1413-1449`), and `check_oqp23_cleared_sum` (`:672-674, 708`) validate PREREG fields and assert `oqp23_cleared_sq_sum == 192`. | **CLOSED** |
| **`S209-L3`** | `LOW` | Filler `3*2=6` (Thm 7) and `2 <= 3*2` (Thm 8) removed; concrete/definitional cross-checks `heisDiam29`/`42 = heisDist ...` (`:2838-2839`) and `rankTwoThresholdQ5 = 4 * rankTwoQ5 - 3` (`:3379`) remain in Thms 13 & 15 (`R2-L4`). | **PARTIAL** |
| **`S209-L4`** | `LOW` | `verify_rank_two_prime_power` (`:1153-1156`) checks all nonzero `(dx, dy)` classes mod `q^2` for `q <= 7` (`627` at `q=5`, `2,403` at `q=7`); `verify_pillar1_sidon_singer_erdos` (`:568-570`) passes `max(erdos_n11)` with `erdos_max == 11` guard. | **CLOSED** |
| **`S209-L5`** | `LOW` | `verify_lean_artifacts` (`:1576`) computes `packages_count = len(manifest["packages"])`; `STAGE1_REPORT.md` consistently renders reduced `Fraction` strings (`R2-L5` notes cosmetic unreduced strings in `PREREG_S209.json`). | **CLOSED** |
| **`S209-L6`** | `LOW` | External live Lean `4.36.0` + `3x -I` + `aletheia mutate` + `aletheia audit-check` independently executed and verified `PASS`. | **CLOSED** |

---

## 3. Adjudicated R2 Findings (`HIGH=0, MED=0, LOW=5` — Non-Blocking)

### `LOW` Severity (`5` Polish / Scope Notes)

1. **`R2-L1` [`Qwen LOW-1` + Live-Reproduced]:** `scan_python_ast_hygiene` (`verify_s209_exact.py:109-151, 322-341, 382-395`) omits reflection dunders (`__class__`, `__base__`, `__subclasses__`, `__mro__`, `__dict__`), `"pow"` in `BANNED_AST_ATTRS`, `AnnAssign`/`NamedExpr` in `Fraction` alias propagation, and non-`Name`/`Attribute` callables (`[Fraction][0]`, `Fraction.__new__`). Live probes confirmed `F: type = Fraction; F("0.5")`, `(F := Fraction)` `F("0.5")`, `(1).__class__.__base__.__subclasses__()`, `[Fraction][0]("0.5")`, `Fraction.__new__(Fraction, "0.5")`, `int.__dict__["__truediv__"](3, 2)`, and `sys.modules["builtins"].pow(2, -1)` bypass the AST counters (while `sys.modules["builtins"].float("0.5")` is caught via `"float"` in `BANNED_AST_ATTRS`). Shipped `verify_s209_exact.py` contains `0` occurrences and passes `291/291` mutate + `audit-check`.
2. **`R2-L2` [`Qwen LOW-2` + Live-Reproduced]:** `strip_lean_comments` (`verify_s209_exact.py:1297-1368`) does not model Lean 4 raw-hash `r#"..."#` or `s!"..."` interpolated string delimiters. Live probe confirmed `def s := r#" " "#\ntheorem t : True := sorry\n"#` desyncs quote-tracking in `--static-lean` mode (`BANNED=False`), whereas normal nested comments, escapes, and chars pass cleanly. Shipped `ConjecturesAndHeritage.lean` and `VerifyAxioms.lean` contain `0` `"` characters, and default `--live-lean` runs `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean`.
3. **`R2-L3` [`Vibe LOW-1`]:** In Theorem 12 (`heisenberg_group_assoc_and_word_sandwich`, `ConjecturesAndHeritage.lean:2358-2407`), `heisDist` is tied to `heisMul` via `heisEvalWord` (`a + b ≤ w.length` for any valid word `w`) and `heisWitnessWord_spec` (`(heisWitnessWord M a b z).length = heisDist M (a+b) (a*b) z ≤ a + b + 2*M`), establishing the exact sandwich `a+b ≤ D_min ≤ heisDist ≤ a+b+2M`; exact minimality of `heisDist` among all words when `z > a*b` rests on exhaustive BFS (`d <= 4`, `13` groups, `5,421` vertices) in Python.
4. **`R2-L4` [`Vibe LOW-2`, `S209-L3` PARTIAL]:** `ConjecturesAndHeritage.lean:2838-2839` (`heisDiam29`/`42 = heisDist ...`) and `:3379` (`rankTwoThresholdQ5 = 4 * rankTwoQ5 - 3`) remain as concrete/definitional cross-bind checks inside Theorems 13 & 15.
5. **`R2-L5` [`Vibe LOW-3` + `Qwen LOW-3`]:** Cosmetic `PREREG_S209.json:69,96,97` unreduced rational literals (`"15032/10000"`, `"165/100"`, `"1292/1000"`) vs reduced report rendering (`"1879/1250"`, `"33/20"`, `"323/250"`, equal rationals), plus `gate_verification_scope` / static-mode `overall_pass = true` semantics (`PREREG_S209.json:19`, `verify_s209_exact.py:1875-1900`) already disambiguated by `axiom_verification_mode` and `N0: STATIC_ONLY`.

---

## 4. All `21/21` Lean `4.36.0` Theorems Soundness & Axiom Matrix

| # | Theorem (`ConjecturesAndHeritage.lean:line`) | 0-Axiom | Non-Vacuous & Faithful | R2 Adjudication Note |
|---|---|---|---|---|
| 1 | `sidon_difference_counting_bound_universal` (`1004`) | `0` | Yes | Universal `List Nat` Sidon counting `k(k-1) ≤ 2N` via `posDiffs_nodup` |
| 2 | `singer_q2_mod7_exact_sidon` (`1051`) | `0` | Yes | `decide`: `[0, 1, 3]` exact Singer diff set mod `7` |
| 3 | `singer_q3_mod13_exact_sidon` (`1055`) | `0` | Yes | `decide`: `[0, 1, 3, 9]` exact Singer diff set mod `13` (`q=5,7` Python-checked) |
| 4 | `singer_q4_mod21_exact_sidon` (`1059`) | `0` | Yes | `decide`: `[0, 1, 4, 14, 16]` exact Singer diff set mod `21` |
| 5 | `non_sidon_collision_and_erdos_turan_sharpness` (`1063`) | `0` | Yes | Collision witnesses + `[0,1,4,9,11]` + `6*5 > 2*11` (`N=11` exhaustive in Python) |
| 6 | `c1a_autoconv_sum_and_step_bound` (`1120`) | `0` | Yes | Universal `polyMul` sum conservation + 24-bin `1112/675 ≤ 165/100` (`1319`-bin in Python) |
| 7 | `oqp23_welch_etf_d2_sic_gramian_exact` (`1174`) | `0` | Yes | `S209-M1` closed: all 16 Gramian pairs (`oqpAllPairsGramianExact`), 12 off-diags, Welch & frame sums (`48`, `192`) |
| 8 | `unit_diameter_elim_budget_universal` (`1790`) | `0` | Yes | `S209-M1` closed: universal `∀ n M, IsUnitUpperTri n M → applyRowSteps ... = identMat n ∧ len ≤ n(n-1)` |
| 9 | `unit_diameter_n36_vs_a136184_counterexample` (`1871`) | `0` | Yes | GF denominator + 37-term window + `1260 < 1434` (`U_n` BFS `2..6` in Python) |
| 10 | `consecutive_cycle_step_and_formula_bounds` (`1933`) | `0` | Yes | Universal single-block `±1` steps + formula/chain samples (`253`-graph BFS in Python) |
| 11 | `consecutive_cycle_0_to_j_path_universal` (`1988`) | `0` | Yes | Universal `jumpSeq` valid `markerStep` chain `0 → b*(k-1)` |
| 12 | `heisenberg_group_assoc_and_word_sandwich` (`2358`) | `0` | Yes | `S209-M1` closed: `heisMul` assoc + universal `a+b ≤ w.length` + `heisWitnessWord` realizing `heisDist` (`R2-L3`) |
| 13 | `heisenberg_pair_variance_cleared_universal` (`2832`) | `0` | Yes | `S209-M1` closed: true `(a,b) ∈ Fin M × Fin M` `6 * heisPairDevSqSum M = M^2*(M^2-1)` (`R2-L4`) |
| 14 | `rank_two_sharp_lower_bound_universal` (`3238`) | `0` | Yes | `S209-M1` closed: `|rankTwoTightSeq q| = 4q-4`, no lifted subseq, universal extension existence |
| 15 | `rank_two_q5_extension_witness` (`3378`) | `0` | Yes | Exact `q=5` `16`-element non-lifted check + `6` `17`-element extensions (`R2-L4`) |
| 16 | `al_karaji_sum_cubes_eq_sum_sq` (`3412`) | `0` | Yes | Universal induction `sumCubes n = sumLinear n * sumLinear n` |
| 17 | `al_karaji_sum_cubes_cleared_universal` (`3441`) | `0` | Yes | Universal `4 * sumCubes n = n * n * (n + 1) * (n + 1)` |
| 18 | `al_samawal_laurent_monomial_index_law` (`3458`) | `0` | Yes | Universal `Z`-indexed Laurent monomial monoid + inverse `(1,m)*(1,-m)=(1,0)` |
| 19 | `al_samawal_laurent_table_mul_exact` (`3546`) | `0` | Yes | Universal `laurentEval (laurentTableMul p q) k = laurentConvCoeff p q k` + 5-pt witness |
| 20 | `ibn_al_haytham_cube_to_fourth_identity` (`3569`) | `0` | Yes | Universal summation-by-parts `(n+1)*sumCubes n = sumFourth n + sumPrefixCubes n` |
| 21 | `ibn_al_haytham_sum_fourth_powers_universal` (`3821`) | `0` | Yes | Universal `Nat` & `Int` `30 * sumFourth n = n(n+1)(2n+1)(3n^2+3n-1)` |

---

## 5. Deterministic CPU-Only & Independent Verification Ledger

1. **Live Lean `4.36.0` Kernel & Axiom Audit (Standalone Isolated Build + `--check --live-lean`):**
   - **`PASS`** — Standalone isolated temp copy `lake build` (`Build completed successfully (4 jobs)`), `lake env leanchecker --fresh ConjecturesAndHeritage` (`RC=0`), and `lake env lean VerifyAxioms.lean` (`RC=0`, `LIVE_AXIOM_EXACT_MATCH=1` against `axiom_audit.log`, `21/21` theorems with `0` `Classical.choice`/`propext`/`Quot.sound`/`sorryAx`/compiler axioms, `packages=[]`); `CUDA_VISIBLE_DEVICES="" python3 -I -B verify_s209_exact.py --check --live-lean` exited `RC=0` with bit-identical `STAGE1_VERDICT.json` (`a8e016a2aa3bd6dd5ab45dabc96f45ed48f26766a353d5ca1642860884b50fa5`, `payload_sha256 = 185ba31a6bdab56134ce7f291382dec322fe14bd5d363f7dd38bb00bef907fd5`, `0` `.lake` retained in target dir).
2. **`3x -I` Parity & `--test` (`verify_s209_exact.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `aletheia 2.1.0 audit-check --scripts verify_s209_exact.py` verified all 3 modes `RC=0` with bit-identical stdout (`8,484 B`, `sha256 = a8e016a2aa3bd6dd5ab45dabc96f45ed48f26766a353d5ca1642860884b50fa5`); `python3 -I -B verify_s209_exact.py --test` passed `Ran 5 tests in 6.677s, OK` (`20/20` R5 must-fail controls killed).
3. **`aletheia 2.1.0 mutate` (`verify_s209_exact.py --work-root <TEMP_COPY> --add-cwd --guards require_ok --test-cmd "python3 -I -B verify_s209_exact.py --test" --max-mutants 0 --workers 4 --json`):**
   - **`PASS`** — `291/291` mutants killed (`100.0%`, `0` survivors, `truncated = false`, `null_mutant = "passed"`).
4. **`aletheia 2.1.0 audit-check` (`--lean-audit --allow-project-import ConjecturesAndHeritage --scripts verify_s209_exact.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** — `RC=0`, `10/10` files scanned, `2/2` Lean files clean, `1/1` R4 script `PASS`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare asserts, `0` safety findings, `0` ancestor permission findings, `0` symlinks.
5. **Independent Pure-Python Checks, Live Probes, & Snapshot Teardown:**
   - Verified `5/5` Singer sets (`q=2,3,4,5,7`), Erdős-Turán `N=11` sharpness, `C1a` `24`-bin (`1112/675 <= 33/20`), `OQP #23` Bloch tetrahedron (`1/3`, frame potential `8`), Heisenberg pair variance `(M^2-1)/6` (`M=2..12`), and Ibn al-Haytham `denom=30` (`n=0..40`, `denom=15` refuted at `n=1`).
   - Verified `ConjecturesAndHeritage.lean` has `0` `"` characters, live-tested `R2-L1` / `R2-L2` probes, verified `TARGET_PARITY_OK=1` & `POST_AUDIT_SNAP_PARITY=1`, and removed `$HOME/.cache/aletheia-snaps/s209_r2_audit/` cleanly (`SNAP_DELETED=1`, `SNAP_PARENT_REMOVED_EMPTY=1`).
