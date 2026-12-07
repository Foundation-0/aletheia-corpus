# SOP-11 R1 External 2-CLI Adversarial Audit Report — Track S226 (`EXP-Q110a` + `EXP-Q110b`: DDlog/DBSP $\mathbb{Z}$-Sets, `0hq/mean` CoC Kernel / Rational & Welford Invariants, & Historical Bridges in Pure-`Init` Lean `4.36.0`)

- **Audit Target:** `$HOME/Projects/expedition/track-s226-ddlog-zset-mean-lean/` (`10` files, `5,678` lines, `254,306` B) — R1 audit of `EXP-Q110a` (`Smith = 153/20`) + `EXP-Q110b` (`Smith = 27/4`).
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`8,041` B, `280` L, SHA-256 `000156ee86db1635947e062db05392d70573b8c4b302216a157f59941dd83104`; canonical JSON `fresh_sha256`: `592cea028a4b064621855baefa3a6e998feb3fab4ef8900a7cf65b891c0b52ac`): `verdict = "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS"`, `KG-1..KG-4 = true`, `24/24` pure-`Init` Lean `4.36.0` zero-axiom theorems (`packages = []`, `0` imports), `24/24` R5 controls killed (`0` survived), `220` CoC differential cases (`proved = 56`, `not_proved = 114`, `inconclusive = 50`), `120` incremental=batch DDlog transactions (`final_distinct_edge_count = 11`), `prereg_sha256 = b88bdacdcba54635e111dda9e0bb2927407010c50d9ab665c304f994a5e314df`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`0` GPU/CUDA/PyTorch, `0` Claude/Muse invocations, `0` `__pycache__`/`.lake` in workspace), blind prompts (`BLIND_PROMPT_OK=1`: zero model/vendor/tier/CLI/SOP/council/home-path strings; `prompt_vibe.txt` `46` L, `5,528` B, SHA-256 `e85ff622b0d1ad020611a7b5bfe221f2faf31541c0d380b22fb49c87c3fee9bd`; `prompt_qwen.txt` `30` L, `3,664` B, SHA-256 `ba03764330facf73aa50d00f1b2d45a5193628eac6e8da11906ebabceb82d4cb`), staged in an isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s226_audit/r1/track-s226-ddlog-zset-mean-lean/` (`PYTHONDONTWRITEBYTECODE=1`, `chmod -R a-w`, `SNAP_TARGET_PARITY=1`), deleted + `rmdir`'d post-verdict (**`SNAP_DELETED=1`**).
- **Joint Adjudicated R1 Disposition:** **`NEEDS-FIX (24/24 PURE-INIT LEAN 4.36.0 ZERO-AXIOM KERNEL, 3x -I --CHECK, LEANCHECKER --FRESH, AUDIT-CHECK PASS, & EXACT ARITHMETIC/AST/JSON PARITY VERIFIED; 0 HIGH / 1 MED / 9 LOW — DEAD COC PARAMETRIC GENERATOR & 13/220 UNIQUE AST COVERAGE + HARDENING ITEMS)`** — **`HIGH=0, MED=1, LOW=9`**
  - **Raw External Verdicts:**
    - `vibe` (`3.1.4`, `mistral-large-4-0`): **`PASS | HIGH=0 | MED=0 | LOW=3`** (`RC=0`, `4` steps, `outcome=finished`, `77.83s`; `186,574` in / `89,600` cached / `4,085` out / `190,659` total tok; stdout `57` L, `5,815` B, SHA-256 `ec2b16c4c88067b024465f8de222417f9f32aecd6ba85dbe431f5a78b7a628de`)
    - `qwen` (`0.29.0`, `qwen4-max`): **`NEEDS-FIX | HIGH=0 | MED=1 | LOW=7`** (`RC=0`, `subtype=success, is_error=false`, `9` turns, `582.92s` / `duration_ms=582195`; `821,754` in / `669,730` cache read / `54,893` out / `876,647` total tok; JSONL `60` L, `241,214` B, `49dc7e418191d8fcd9a186f28fbf6d3babe63d9582793deb16696e78fc6df21d`; result `74` L, `9,923` B, `e1109c602a285582ef4b07007e8696b5bbb48545f4029cd5cc1a7254dc637b5c`)
  - **Adjudication Summary:** Both independent external CLIs and direct deterministic verification confirm **`0 HIGH` defects**. Live isolated execution of `lake build`, `lake env leanchecker --fresh DDlogZSetAndMean`, and `lake env lean VerifyAxioms.lean` all exit `0` with `AXIOM_LOG_EXACT_MATCH=1` (`24/24` theorems print `does not depend on any axioms`), `3x python3 -I -B verify_s226_exact.py --check` (`--live-lean`) emits bit-identical SHA-256 `da3fb7f2fc8c149e1bcd089e088aa33086b161f295ea59e871766d2187196890` (`STAGE1_VERDICT.json` `000156ee...` / `592cea02...`), `--test` passes `6/6` in `2.372s`, and `aletheia audit-check --lean-audit --allow-project-import DDlogZSetAndMean --safety-scan --include-host-hygiene` returns `PASS` (`10/10` files, `0` leaks/CRLF/`.lake`/`__pycache__`). Vibe's `L3` (read-only inability to re-run `lake`) is closed by direct execution, and Vibe's `L2` (guarding future `decide` usage) is confirmed benign (all universal claims use inductive/algebraic proofs). The sole `MED` (`S226-M1`, caught by `qwen4-max` and verified via live AST probe) is that `run_coc_corpus` (`verify_s226_exact.py:1601-1630`) computes dead `claim_s`/`c_src` variables and collapses all `220` cases onto `42` unique source pairs and only **`13` unique built AST states** (`0` new `proved` ASTs beyond `upstream_examples`). Nine `LOW` hardening/modeling items (`S226-L1..L9`) are also logged.

---

## 1. CLI Provenance & Target Artifact Manifest

| Verifier / Gate | Model / Tool | Exact Invocation & Configuration | Usage / Timing | Raw Verdict / Exit |
| :--- | :--- | :--- | :--- | :--- |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --workdir <RO_SNAP> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --output-dir <VIBE_OUT> --prompt-file <PROMPT_VIBE>` | `77.83s`, `4` steps, `190,659` total tok (`186,574` in / `4,085` out) | `RC=0` (**`PASS \| 0H/0M/3L`**) |
| **`qwen` (`0.29.0`)** | `qwen4-max` | `PYTHONDONTWRITEBYTECODE=1 timeout 630 qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600 -o stream-json "$(cat <PROMPT_QWEN>)"` | `582.92s`, `9` turns, `876,647` total tok (`821,754` in / `54,893` out) | `RC=0` (**`NEEDS-FIX \| 0H/1M/7L`**) |
| **Direct Lean `4.36.0`** | `lake` / `leanchecker` / `lean` | Isolated `/tmp` copy: `lake build && lake env leanchecker --fresh DDlogZSetAndMean && lake env lean VerifyAxioms.lean` + `diff -u axiom_audit.log` | `4` jobs, `24/24` 0-axiom | `RC=0` (`AXIOM_LOG_EXACT_MATCH=1`) |
| **`3x -I -B --check`** | `python3 -I -B` | `3x` `python3 -I -B verify_s226_exact.py --check` (`--live-lean`) + `python3 -I -B verify_s226_exact.py --test` | `3x` bit-identical (`da3fb7f2...`); `--test` `2.372s` | `RC=0` (`PASS`, `6/6` tests `OK`) |
| **`aletheia audit-check`** | `aletheia` (`aletheia-s168-velocity-engine`) | `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s226-ddlog-zset-mean-lean --lean-audit --allow-project-import DDlogZSetAndMean --safety-scan --include-host-hygiene` | `10` files, `2` Lean files | `PASS` (`0` findings/leaks/CRLF) |

### Audited Target File Manifest (`10` files, `5,678` lines, `254,306` B, `SNAP_TARGET_PARITY=1`)
- `DDlogZSetAndMean.lean` (`63a18b4db96b24d87366b0e71e5d9ae57cc16504e68b206520b017cc3092c1c1`, `2,271` L, `101,016` B)
- `verify_s226_exact.py` (`bf54bf7d6ad0f1624e9c36b8383ce4a9fd95f6e23d517c71a9c9e9fe8e0d4582`, `2,850` L, `124,748` B)
- `PREREGISTRATION.md` (`b88bdacdcba54635e111dda9e0bb2927407010c50d9ab665c304f994a5e314df`, `198` L, `14,021` B)
- `STAGE1_VERDICT.json` (`000156ee86db1635947e062db05392d70573b8c4b302216a157f59941dd83104`, `280` L, `8,041` B; canonical `592cea028a4b064621855baefa3a6e998feb3fab4ef8900a7cf65b891c0b52ac`)
- `STAGE1_REPORT.md` (`1e4833aabf39703c20cd0e673f2f274824e8c5743c86960d6882eb46cd56e6a`, `10` L, `2,021` B)
- `VerifyAxioms.lean` (`99448086c56a3a868abe5df7aac1abbec87a1cd741ba281ceb71d4bf153be49b`, `31` L, `2,003` B)
- `axiom_audit.log` (`51a28a4a9833828ad9a0e36745612e06a1a0faaef17566337adec15113a439b0`, `24` L, `2,179` B)
- `lakefile.toml` (`094002a18079addf381c704118c7f5c920de8e663e3f305fe3e4ee6b52c9441a`, `6` L, `122` B), `lake-manifest.json` (`064e28035a2d8f407aea3e57970d5a232509cd4bd8073bf5a1e86b2fcdbb2d52`, `7` L, `130` B), `lean-toolchain` (`582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`, `1` L, `25` B).

---

## 2. Adjudicated `HIGH` (`0`) & `MED` (`1`) Findings

### `HIGH` Findings (`0`)
- None. Both external reviewers (`vibe`: `0H`, `qwen4-max`: `0H`), live `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` (`24/24` zero axioms), `3x -I -B --check`, and `aletheia audit-check` confirm pure-`Init` Lean `4.36.0` soundness, zero banned axioms/tactics, pure-$\mathbb{Z}/\mathbb{Q}$ AST enforcement, strict-JSON/type parity, and non-trivial core mathematical theorems.

### `MED` Findings (`1`)
1. **`S226-M1` — Dead CoC parametric generator & `13/220` unique AST coverage in `run_coc_corpus` (`verify_s226_exact.py:1601-1630`)** *(Reported by `qwen4-max` `M1`; verified via targeted read + live `-B` probe)*
   - **Defect & Reproduction:** In `run_coc_corpus` (`verify_s226_exact.py:1601-1609`), `claim_s` (`L1603`) and `c_src` (`L1605`) are constructed and never referenced. Odd `k` (`25` cases, `L1607`) emits `"+[.[.]-]-"` paired with `"+[.[]" + ">" * (k % 3) + "]"` where trailing `>` shifts occur after the inner `[` scope closes (`stack` already holds `lam(var(0), var(0))`) and the trailing `]` executes with `frames == []`, producing a single identical AST `lam(Prop, lam(var(0), var(0)))` matching `upstream_examples[0]` (`"identity"`). Even `k` (`25` cases, `L1609`) emits `"+[.[."` (`len(context) = 2`) paired with `">" * (1 + k) + "."`, where `(1 + k) % 2 == 1` for all even `k`, producing a single identical AST `var(0)` matching `upstream_examples[4]` (`"assumption"`). Likewise `adv_open_scope` (`50` cases, `L1612-1614`) cycles over `4` proof strings (`k % 4`), `adv_*` (`64` cases, `L1617-1625`) cycles over `4` static pairs, and `adv_budget` (`50` cases, `L1628-1629`) repeats `1` pair `50x`. Direct execution across all `220` cases gives **`COC_TOTAL=220 UNIQ_SRC=42 UNIQ_AST=13`** (`0` new `proved` ASTs beyond `upstream_examples`).
   - **Impact:** All `220` evaluations succeed and match expected statuses, but the `PREREGISTRATION.md` / `KG-3` claim of `220/220` parametric differential CoC kernel/scope/de Bruijn cases is materially overstated by `17x` AST duplication.
   - **Structural Tightening:** Replace dead `claim_s`/`c_src` with genuinely varying parametric nested `Pi`/`lam`/application/variable-index selectors across depths `1..k`, remove inert duplicate loops, and assert a minimum unique built-AST threshold (e.g., `len(uniq_ast) >= min_cases` or explicit distinct-AST floor) inside `run_coc_corpus`.

---

## 3. Adjudicated `LOW` Findings (`9`)

| ID | Source | Location | Verified Finding & Minimal Counterexample | Structural Tightening |
| :--- | :--- | :--- | :--- | :--- |
| **`S226-L1`** | `qwen` `L1` | `DDlogZSetAndMean.lean:49,50,57` | Three cross-bound constants (`negCyclePeriod`, `stratifiedDagNodes`, `kashiSexaBase`) appear only at their `def` sites; T9/T10/T21 hardcode `2`, universal `N`, and literal `60`, so `kashiSexaBase := 61` leaves every proof untouched. | Reference all `3` constants in T9/T10/T21 statements/proofs (or remove unused constants from `cross_bound_constants`). |
| **`S226-L2`** | `qwen` `L2` | `DDlogZSetAndMean.lean:1718-1733` | `CoCHasSort` (`L1718-1725`) omits `var`/`app`/conversion rules; T16 (`¬ CoCHasSort ctx CoCTerm.type s`) closes via `cases h` solely because no constructor targets `type`. | Document T16 explicitly as a two-sort universe-rule barrier (full CoC kernel runs in Python) or add `var`/`app` rules. |
| **`S226-L3`** | `qwen` `L3` | `DDlogZSetAndMean.lean:705-706`; `verify_s226_exact.py:900-910` | `ddlogNaiveDistinctWeight(w)` / `ddlog_naive_distinct_bug` evaluates `w + (1 - w) = 1` for all `w != 1`, returning `1` even for `w = 0` (live probe: `ddlog_naive_distinct_bug({"k": 0}) == {'k': 1}` vs `{}`). | Model `if w != 0 then 1 else 0` (omitting `w > 0` sign check) and assert both `w = -1 -> +1` and `w = 0 -> 0`. |
| **`S226-L4`** | `qwen` `L4` | `DDlogZSetAndMean.lean:2219-2227` | T23's dense-ID conjunct (`allShortValues [1, 1, 1] = true`) reduces by `rfl` without formally tying short dense `1..N` surrogate IDs to spurious `>= 9/10` FK containment in Lean (checked in Python `fk_is_ambiguous`). | Add a Lean lemma witnessing `fkContainmentPasses hits total = true` for dense `1..N` keys `[1..hits]` inside `[1..total]`. |
| **`S226-L5`** | `qwen` `L5` | `verify_s226_exact.py:1312` | `naive_diff_f64 = 3 * acc_f64 - s_sq_f64` rounds `x^2`, cumulative sum, and `(sum x)^2` to 53-bit `binary64`, performing `3 *` and `-` in exact `Int` (`-4`). Full intermediate `binary64` rounding yields `90000001800000016 - 90000001800000016 = 0` (both `!= 6`, proving cancellation). | Apply `ieee754_bin64_round_int` to `3 * acc_f64` and subtraction (updating expected witness value to `0`) for full IEEE-754 fidelity. |
| **`S226-L6`** | `qwen` `L6` | `verify_s226_exact.py:1000-1001` | `verify_pr725_lineage` rejects `cur in visited` globally across DFS (`frontier.pop()`), raising `PR725_LINEAGE_CYCLE` on reconvergent diamond DAGs (verified live: `("op1","b1","m1"),("op2","b1","m2"),("op3","m1","out"),("op4","m2","out")` fails). Fail-closed on current tree trace. | Track an active recursion path (`visiting` vs `visited`) to allow acyclic diamonds while rejecting true cycles. |
| **`S226-L7`** | `qwen` `L7` | `DDlogZSetAndMean.lean:1320,1325-1326,1699` | T11 conjuncts 3/6/7 (direct `rw` from conjuncts 1–2 and bare `Int` add assoc) and T15 conjunct 3 (`s1 + s2 = (q1*n1 + q2*n2) + (r1+r2)` from hypotheses `hs1/hs2`) are benign algebraic restatements alongside genuine claims. | Trim redundant conjuncts in a future cleanup; mathematical core is unaffected. |
| **`S226-L8`** | `vibe` `L1` | `verify_s226_exact.py:488` | `node.attr in (BANNED_PYTHON_CALL_NAMES - {"compile"})` skips the `"compile"` attribute ban for any receiver object, not strictly `re.compile`. | Allow `.compile` only when `isinstance(node.value, ast.Name) and node.value.id == "re"`. |
| **`S226-L9`** | `council` | `verify_s226_exact.py:1890-1891,1909-1914` | R5 controls `_c15`, `_c20`, and `_c21` test inline literal contradictions (`require_ok(2 == 3, ...)`, `all(0 <= d < 60 for d in [125, 59])`) without exercising domain helpers (`euclid_divmod_int`, `norm_sexa_lsb`) or injected validators, unlike `_c1.._c14, _c16.._c19, _c22.._c24`. | Route `_c15`/`_c20`/`_c21` through validator helpers or injected mutant callables so broken production helpers fail directly. |

*(Note: Vibe's `L2` on closed-witness `decide` usage and `L3` on unexecuted live Lean in its read-only sandbox are confirmed benign / closed by direct `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` execution.)*

---

## 4. Joint 24/24 Pure-`Init` Lean `4.36.0` Theorem Verification Matrix

All `24/24` theorems match `PREREGISTRATION.md`, `VerifyAxioms.lean`, and `axiom_audit.log` (`does not depend on any axioms` `24/24`, `leanchecker --fresh` `RC=0`, `0` imports, `packages = []`).

| # | Theorem (`DDlogZSetAndMean.lean`) | Line | Joint External + Deterministic Assessment |
|---|---|---|---|
| **T1** | `zset_abelian_group_laws_universal` | `L791` | **OK** — Universal Abelian group laws at `zAt`/`zCanon` level (`zCanon` inverse honest). |
| **T2** | `zset_retraction_inverse_exact` | `L804` | **OK** — Universal retraction `(R + ΔR) - ΔR = R` pointwise & canonical. |
| **T3** | `zset_equijoin_bilinear_delta_universal` | `L828` | **OK** — Universal pointwise Hadamard equijoin bilinearity (`ΔR*S + R*ΔS + ΔR*ΔS`). |
| **T4** | `zset_relational_join_sum_bilinear_universal` | `L845` | **OK** — Universal summed relational join bilinearity (`Σ_{k<K}`) by induction on `K`. |
| **T5** | `zset_filter_and_projection_linear_universal` | `L923` | **OK** — Universal filter/projection additivity & negation linearity. |
| **T6** | `zset_distinct_nonlinearity_and_ddlog_neg_bug` | `L931` | **OK** — Closed witness via `decide` (`[1]+[1]`, `[1]+[-1]`, `-1 -> +1`); bug model note (`S226-L3`). |
| **T7** | `zset_distinct_incremental_delta_retraction_safe` | `L968` | **OK** — Universal `deltaDistinct` additivity & exact zero-retraction (`zdistinct (zadd r (zneg r))`). |
| **T8** | `ddlog_i64_overflow_vs_pr1081_unbounded` | `L989` | **OK** — Concrete `i64AddWrap` wrap (`2^63-1+1 = -2^63`) vs unbounded `Int` + universal inverse. |
| **T9** | `ddlog_unstratified_negative_cycle_oscillation` | `L1003` | **OK** — Universal `∀x, 1-x ≠ x` + period-2 oscillation; unused `negCyclePeriod` (`S226-L1`). |
| **T10** | `ddlog_stratified_dag_exact_convergence` | `L1181` | **OK** — Non-trivial stabilization `t ≥ k` + ancestor lineage; `hDag` non-vacuous (`S226-L1` const). |
| **T11** | `mean_partition_sum_splitting_and_assoc_exact` | `L1316` | **OK** — Real `Q.eqv` weighted-mean merge & associativity (`S226-L7` benign conjuncts 3/6/7). |
| **T12** | `variance_shift_invariant_decomposition_exact` | `L1504` | **OK** — Universal shift-invariant decompositions (`n*sumSqShift`, `n^2*sumSqShift`) & shift invariance. |
| **T13** | `variance_nonneg_and_cancellation_wall_witness` | `L1537` | **OK** — Universal Lagrange nonnegativity (`scaledVar ≥ 0`) + `K=10^8` 53-bit wall witness (`sv=6`). |
| **T14** | `welford_chan_parallel_merge_exact` | `L1548` | **OK** — Universal Chan parallel variance merge identity in `Z` (empty-safe). |
| **T15** | `mean_pr1_truncating_div_vs_carry_conservation` | `L1695` | **OK** — `Int.tdiv` counterexamples + universal Euclidean `natDivMod` remainder spec (`S226-L7`). |
| **T16** | `mean_coc_two_sort_no_type_in_type` | `L1728` | **OK** — `Prop : Type ∧ ¬ CoCHasSort ctx Type s` (`S226-L2` minimal judgment fragment). |
| **T17** | `mean_coc_open_scopes_zero_axiom_isolation` | `L1897` | **OK** — Non-trivial `foldl` invariant: `tape = initCtx` iff `frames = []`. |
| **T18** | `mean_coc_debruijn_shift_zero_and_scope_bound` | `L1987` | **OK** — Universal `cocShift t 0 c = t` and `cocClosedAt` scope weakening. |
| **T19** | `mean_pr1_checked_int_overflow_soundness` | `L2001` | **OK** — Universal `addChecked64` soundness + concrete `none` overflow witnesses. |
| **T20** | `khwarizmi_al_jabr_muqabala_group_completion_iff` | `L2025` | **OK** — Universal `ofPair`/`Z`-set `a - b = c - d ↔ a + d = c + b` group-completion equivalence. |
| **T21** | `kashi_sexagesimal_positional_carry_exact` | `L2186` | **OK** — Universal `normSexa` value preservation + `< 60` invariant + `60*sin(1°)=814259474` (`S226-L1`). |
| **T22** | `kashi_fixed_radix_truncation_remainder_wall` | `L2203` | **OK** — Universal Euclidean division & `r < base^k` bound (`hb : 0 < base` non-vacuous). |
| **T23** | `auto_ontology_fk_containment_and_dense_id_trap` | `L2222` | **OK** — Universal `≥ 9/10` iff + `9/10` vs `8/10` witnesses (`S226-L4` dense-ID trap conjunct). |
| **T24** | `zset_filter_join_incremental_commutes` | `L2258` | **OK** — Universal filter-join incremental commutativity via `zAt_zfilterFrom` + T3. |

---

## 5. Python AST, Strict JSON, Lean Lexer, & Verifier Cross-Check Summary

- **AST Hygiene (`verify_s226_exact.py:393-525`):** `ast.walk` inspects every node, forbidding `float`/`complex` constants, `Div`, `Pow`, `Assert`, `AnnAssign`, `NamedExpr`, banned imports (incl. `*`), banned call names/reflection/dunder attributes, `from_float`/`from_decimal`, non-direct calls, and `Fraction` aliasing / non-exact string args. Only `isinstance(..., float/complex)` is whitelisted (`_is_isinstance_type_arg`), with `re.compile` exemption broadened (`S226-L8`).
- **Strict JSON & Mode Parity (`L258-368`, `L1975-2190`):** `loads_strict_json` enforces `parse_float` rejection, `parse_constant` rejection (`NaN`/`Infinity`), and `object_pairs_hook` duplicate-key rejection; `strict_eq` compares `type(a) is type(b)` (`True != 1`); `PREREGISTRATION.md` is SHA-256-locked (`b88bdacdcba54635e111dda9e0bb2927407010c50d9ab665c304f994a5e314df`); `--check` enforces mode-conditional (`live_lean` vs `static_lean`) parity against `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (`gate_verification_scope` explicitly lists external CLI gates as `external_cli_gates_executed_by_script = false`).
- **Lean Lexer (`L563-658`):** Character-by-character state machine handles nested `/- ... -/` comments, `--` line comments, strings with escapes, `r#"..."#` raw strings, and char literals; `s!/m!/v!"` interpolated strings and `#eval`/`#print`/`decide + native` are rejected via `BANNED_LEAN_EXTRA_PATTERNS`.
- **R5 & Family Logic:** `24/24` R5 negative controls raise specific `ValueError` failures (`_c15`/`_c20`/`_c21` noted in `S226-L9`); Family 1 (`120` transactions, `final_distinct_edge_count = 11`, DAG fixed point `[1,1,3,4,5,5]`), Family 2 (rational mean/Welford/trunc-div/checked-i64; `S226-M1` CoC AST duplication & `S226-L5` `f64` note), and Family 3 (Khwarizmi `3` pairs, Kashi `[5,1,2,1]` / `814259474`, FK `9/10` vs `4/5`) verify cleanly.
