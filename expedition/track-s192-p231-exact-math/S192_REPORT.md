# Track S192 (`EXP-Q84c`, Portals 231–233) — R4 Final Closure Exact Verification Report

- **Preregistration:** [`PREREG_W22_S192_P231_MATH.json`](PREREG_W22_S192_P231_MATH.json) (`PREREG-W22-S192-P231-MATH`)
- **Execution Profile:** Pure-CPU (`CUDA_VISIBLE_DEVICES=""`), zero PyTorch, zero Hugging Face weight loads, zero Claude CLI, zero floats in exact verification/oracle codepaths (`0` AST float literals, `0` bare `assert`s, `0` `AST_DUP_DEF`, `0` home-directory path leaks).
- **Separate Memory Budgets (`host_rss_telemetry`):**
  - **Pure-Python Orchestrator + Oracles:** `max_python_ram_mib = 512`; observed self max RSS `30,236 KiB` (`7559/256 MiB` ≈ `29.53 MiB`).
  - **Standalone `Lean 4.36.0` Compiler (`S192ExactCompanion.lean`):** `max_lean_compiler_ram_mib = 1024`; observed isolated child max RSS `547,748 KiB` (`136937/256 MiB` ≈ `534.91 MiB`). *(Note: the negative `import Lean` `TamperRunCmdAddDecl.lean` tamper check in `--live-lean` loads the full Lean compiler package at `1,580,140 KiB` = `395035/256 MiB` ≈ `1543.11 MiB` solely to demonstrate why `import Lean` is forbidden.)*
- **Deterministic Payload SHA-256:** `21433743590719bd2cc40678659657bde123cce1c5666c7bf9156f84d479babe` (`STAGE1_VERDICT.json` SHA-256 `59ba70e1736d1d9410964482556993d9a9cff319e731d174802eef8911f0d34a`, `28,166 B`, `897` lines).

---

## 1. Executive Verdict (`KG-S192-1` through `KG-S192-4`)

| Kill Gate | Scope / Portal | Oracle Class | Verdict | Key Verified Exact Witnesses |
|---|---|---|---|---|
| **KG-S192-1** | **Portal 231** (`0thernes/ultrametrica` v1.8.1) | `exact` | **PASS** | `39/39` Lean audit mutants killed (`M1..M39`), `5/5` positive controls (`Control 4` covers `poly.{u}` + `«has space»`; `Control 5` covers pre-import `/- ... -/`, `import Init.Data.Nat.Basic`, term `open ... in`, & signature `match \|`), `15/15` live Lean 4.36.0 compiler & comparator rejections (`sorry`, `s!"..."`, `r#"..."#`, weakened type, `s! "..."`, `println! "..."`, `run_cmd Lean.addDecl`, `attribute [extern]`, `@[inline] partial def` / `open ... in set_option`, comparator forged `audit.txt` / `def` swap, zero-hash `r"\"`, same-line `instance` / `variable+include` / `export`, and non-comparator `verify_live_lean=True` forged `audit.txt`); static comparator mode honestly flagged `kernel_verified=False` with cryptographic source-manifest binding; exhaustive base-$p$ Monna (`p=2,3,5,7` incl. `N=128` 131,072 pairs), `39,404` ultrametric triples, `53` Vladimirov/Kozyrev wavelets, 30-vertex/45-edge runtime-verified `girth = 8` Tutte-Coxeter Floyd-Warshall + SPFA sum `-30`, aligned `1/w` (`1 - w * W_1`) `K_4` SPFA (`7061/1980` vs telescoping `-4`), and `K_{1,3}` (`0` vs `-6`) R5 boundary controls. |
| **KG-S192-2** | **Portal 232** (`KenWuqianghao/kenwu-lab`) | `exact` | **PASS** | Triple-independent Dyck `2`-adic evaluator (`n=0..9` brute force, DP, Stieltjes `0..40`); `d_2(2)=3`, `d_2(3)=11`, `d_2(4)=3`, `d_2(19)=8`; complete parity deduction excluding all `c not in {3,11}` plus mod-`2^12` exhaustion (`0` solutions); `CS-09` `[2..18]` 17-step mirage collapsing at `n=19` (`conflict_with_n=3`), `k=1..22` mod-4 survey (`{2,6,10,14,18,22}` fail at `n=19`), Karatsuba `[1..512]` (`[58..64]` & `[165..256]`->`280`), real pure-integer `Track_S161_AG4_spread_exact_Z2_oracle` (`q=2..24` vs `25..29`, `s161_ag4_spread_z2_sweep`) anchored by full enumerative `AG(4, 2)` / `PG(3, 2)` 7-spread parallelism across `m=0..7` (`8/8` flag f-vectors & `(Z_1, Z_2, Z_3)` exact match); Bareiss exact simplex over all `8,008` `C(16,6)` subsets of `Had.16.3` (`-3/7`) vs Sylvester `S0` (`-1/3`); 12-machine/`36`-config `CLP(P,3)` mod-3 obstruction (`2*sum(w) mod 3 = 2`). |
| **KG-S192-3** | **Portal 233** (`openai/math`) & **`W12-OBS-3`** | `exact` | **PASS** | `W12-OBS-3` closed as **`CLOSED_AS_LOWER_BOUND_ANCHOR`**: exact `R_under(T_n) >= n^(9/4)` (`R^4 >= n^9`, gates `>= ceil(n^(9/4)/2)` for `n=2,3,4,5,8,9,16,81,256`), pre-oaM supermultiplicative threshold (`19,684 > 81^(9/4) = 19,683`), Sun `2^17 < 2^18` kill, exact `omega_F(1,1,t)` (`t in {0,1/4,1/2,3/5,2/3,3/4,1}`), while Pass algorithmic upper bound remains `GALACTIC_SHADOW`. Euclidean pointwise Cauchy directional-width `max|u.e_i| = sum|u.e_i|/2` verified across 6 rational `S^1` directions (analytic circle integral `W(S) = P/2`, `ratio = 2` on `(3,4,5)`, `(5,12,13)`, `(7,24,25)`), `CAT(0)` tripod (`det G = -4`, `v^T G v = -3`, CN slack `2`, `6 / oam_cited_tripod_shared_rate (8/3) = 9/4`), and two Law-5 walls: `Q^4` unit quaternions on `S^3` (`+1/4`, `+4` $\pi^2$ CN excess) and live `GF(2)` rank-5 / exhaustive `2^16` `A_16` (`2,048` codewords, `d_min = 4`). |
| **KG-S192-4** | **SOP-16** Cross-Repo & Bayt al-Hikma `CS-25` | `exact` | **PASS** | Laurent order valuation `v_0` on `Q[x,x^-1]` vs Archimedean `x=2` violation; `Thabit` `n=3` (`r_3=287`); Ibn al-Nafis positive-definite Schur determinant (`97/5`); `1`-Lipschitz Kantorovich quotient LP with verified flow conservation (`{0:2, 1:5, 2:-7}`) and strong duality optimum `34`. |

---

## 2. Companion Pure-Init Lean 4 Verification (`S192ExactCompanion.lean`)

Compiled standalone with `Lean 4.36.0` (`zero_mathlib = true`, `0` compiler warnings, `0` `sorryAx`, **`0` `Classical.choice`**) with all `12/12` public theorems dynamically audited via live `#print axioms` output (and statically header-checked in non-live mode):

- **Zero axioms (`[]`, `1/12`):**
  1. `S192ExactCompanion.p231c_oam_rank_floor_and_w12_obs3_witnesses`
- **Propositional extensionality only (`[propext]`, `4/12`):**
  2. `S192ExactCompanion.revBin_succ`
  3. `S192ExactCompanion.revBin_lt`
  4. `S192ExactCompanion.p231c_oam_rank_floor_dominates_quadratic`
  5. `S192ExactCompanion.sop16_nafis_positive_schur`
- **Constructive pure-Init (`[propext, Quot.sound]`, `7/12`):**
  6. `S192ExactCompanion.p231a_monna_involution_universal`
  7. `S192ExactCompanion.p231a_monna_ball_contiguity_universal`
  8. `S192ExactCompanion.p231a_tree_schur_elim_and_pivot_pos` (constructive cleared-denominator solution)
  9. `S192ExactCompanion.p231b_gaogu_k2_2adic_impossibility` (universal arbitrary `c : Int` via `hasTwoVal`)
  10. `S192ExactCompanion.p231c_oam_rectangular_core_nonneg` (cleared-denominator nonnegativity of the `oaM cor:rectangular` excess term + `a=b=c=1` diagonal `9` witness; asymptotic tensor rank stays scoped to `oaM`)
  11. `S192ExactCompanion.p231c_cat0_tripod_vs_cat1_s3_wall` (`det3`, `quadForm3`, `tripodGram`, `Q4` unit quaternions, guarded `s3DistSqPiHalfExact : Option Int` enforcing `0 < normSq4` and Cauchy-Schwarz collinearity)
  12. `S192ExactCompanion.sop16_samawal_geom_series_exact`

**Novelty Attribution:** Upstream theorems from Portals 231–233 are tagged `N0`; Track S192 reusable `lean_public_coverage_auditor.py`, `cs09_small_index_detector.py`, pure-`Z`/`Q` verification oracles, `W12-OBS-3` lower-bound closure, and zero-`Classical.choice` `S192ExactCompanion.lean` are tagged `N1`.

---

## 3. R2 & R3 → R4 Closure Matrices

### 3a. R3 → R4 Final Closure Matrix (`8/8` Findings: `1H / 4M / 3L`)

| R3 ID | Severity | R3 Finding Summary | R4 Remediation Implemented & Live-Verified | R4 Status |
|---|---|---|---|---|
| **R3-H1** | `HIGH` | Zero-hash raw string `r"\"` quote/escape desync hides `sorry` (`lean_public_coverage_auditor.py:391,497`) | Accepted zero-hash `r"..."` (`j >= i + 1` / `jh >= i + 1`, clearing `pending_diag_interp`) in both `strip_lean4_comments_and_strings()` and `_tokenize_lean_with_locs()`; kills `M34_zero_hash_raw_string_sorry`, live `Lean 4.36.0` `RC=0` `[sorryAx]` rejection, and static `audit_lean_project_coverage` check. | **CLOSED** |
| **R3-M1** | `MED` | Same-line `instance`/`variable`/`include`/`export` after prior decl evades ban (`:660,809,816`) | Enforced `_ALWAYS_FORBIDDEN_COMMANDS` (incl. `export`) and `_CONTEXT_DECL_COMMANDS` (`instance`, `variable`, `include`, plus same-line `local`/`scoped` prefix check) at depth 0 regardless of `at_cmd_head`; kills `M35..M37` and live `Lean 4.36.0` `RC=0` rejections. | **CLOSED** |
| **R3-M2** | `MED` | Static comparator truncates term `open ... in` (`non_theorem_defs`) & signature `match ... \|` (`theorem_sigs`) (`:990,1030`) | Added `_classify_open_at()` distinguishing term-level `open ... in <expr>` from command-level `open`, and `alt_stack` + `_is_pipe_operator_at()` + column tracking in `extract_public_decls_detailed()` preserving `match ... with \| ...`, `fun \| ...`, and `\|\|`/`\|>` while still splitting post-`match` equation clauses; kills `M38..M39` + `Control 5`. | **CLOSED** |
| **R3-M3** | `MED` | `verify_live_lean=True` with `comparator_json_path=None` skipped Lean & binding while emitting `LIVE_LEAN_VERIFIED` (`:1500,1514`) | Added `_run_live_lean_project_axiom_check()` compiling all project modules + `VerifyAxioms.lean` under live `Lean 4.36.0` when `verify_live_lean=True` without comparator (plus checking any non-comparator theorems when comparator is present), never emitting `LIVE_LEAN_VERIFIED` unless `kernel_verified=True`. | **CLOSED** |
| **R3-M4** | `MED` | Live comparator false-rejected valid `import Init.*` and pre-import `/- ... -/` block comments (`:1267,1298`) | Exempted `Init` / `Init.*` via `_is_builtin_lean_module()` + `_compile_local_module_tree()` topological compilation, and upgraded `_hoist_imports_and_wrap_namespace()` to handle leading/inline `--` and nested `/- ... -/` block comments while keeping `/-- ... -/` docstrings inside the namespace (`Control 5`). | **CLOSED** |
| **R3-L1** | `LOW` | `spfa_min_cost_flow_exact` & `exact_boosting_game_value` lacked negative-supply / ragged-input guards | Added strict `ValueError`/`ExactMathError` & `TypeError` guards for negative/non-`Fraction` marginals, ragged/mismatched `cost` matrices, ragged `mat`, non-int entries, and out-of-range/duplicate `cols`; tested in `test_s192_exact.py`. | **CLOSED** |
| **R3-L2** | `LOW` | `audit_portal_checkouts()` hardcoded comparator booleans & omitted mode/binding status | Derived all `portal_231..233` booleans dynamically from `u_cov`, `gaogu_scan`, `exp_json`, and `oai` scans, surfaced `verification_mode`, `kernel_verified`, `non_kernel_static_only`, `audit_log_binding_status`, `zero_mathlib`, and eliminated hardcoded booleans; tested via synthetic portal check in `test_s192_exact.py`. | **CLOSED** |
| **R3-L3** | `LOW` | Redundant `or preceded_nl` disjunct (`:809`), `S192_REPORT.md` §4 hash-deferral note, & `120s` contention timeout | Removed redundant `:809` disjunct, clarified the external-digest note in §4 below, and eliminated duplicate live Lean/verify subprocess bloat in `test_s192_exact.py` so all 3 `-I` modes pass cleanly well below the default `120s` `audit-check` timeout. | **CLOSED** |

### 3b. Prior R2 → R3 Closure Matrix (`14/14` Findings: `3H / 6M / 5L`)

| R2 ID | Severity | R2 Finding Summary | R2→R4 Remediation Summary | Status |
|---|---|---|---|---|
| **R2-H1** | `HIGH` | Whitespace interpolation escape (`s! "{(sorry : Nat)}"`, `println!`, `*At` forms) | `pending_interp` preserved across whitespace/comments + `*At` diag heads (`M21`, `M22`, live rejects). | **CLOSED** |
| **R2-H2** | `HIGH` | Comparator textual-parity bypasses (`variable`/`include`, `def` swap, `instance`, forged `audit.txt`) | Banned context decls + non-theorem `def` parity + cryptographic binding + live `__sameType` & project axiom check (`M23..M27`, `M33`, `R3-M1..M4`). | **CLOSED** |
| **R2-H3** | `HIGH` | `import Lean` + `run_cmd Lean.addDecl` & unbanned `attribute`/`instance`/`export` | Banned `import Lean*`, `run_cmd`, `run_elab`, `run_meta`, `#eval*`, `addDecl`, `attribute`, `instance`, `export`, `declare_*` (`M28`, `M29`, `M35..M37`). | **CLOSED** |
| **R2-M1** | `MED` | Position-anchored command regex bypassed by `@[...]` / `open ... in` | Depth-0 structural walker + depth-0 context/export enforcement (`M30`, `M35..M37`). | **CLOSED** |
| **R2-M2** | `MED` | `VerifyAxioms.lean` & `Spec.lean` unscanned in audit / tamper suite | Always scans `VerifyAxioms.lean` + `_inspect_verify_axioms_file()` & `Spec.lean` (`M31`). | **CLOSED** |
| **R2-M3** | `MED` | Duplicate public theorem names silently overwritten within & across files | Intra-file and cross-file duplicate theorem/def tracking (`M32`, `reject_duplicates=True`). | **CLOSED** |
| **R2-M4** | `MED` | Universe-polymorphic `poly.{u}` name corruption & `#print axioms «has space»` split | `_read_dotted_name()` stops before `.{`; guillemets tokenized properly (`Control 4` + live Lean). | **CLOSED** |
| **R2-M5** | `MED` | `S161` rank-7 weight tables lacked in-workspace small-`q` brute-force validation | `verify_s161_ag4_spread_q2_brute_force()` `AG(4, 2)` 7-spread `8/8` exact match. | **CLOSED** |
| **R2-M6** | `MED` | Circular/weakly scoped geometry & companion checks (`W(S)`, `8/3`, `K_4`, `p231c_*`, `s3DistSqPiHalf`) | Scoped analytic `W(S)=P/2`, cited `8/3` provenance, aligned `K_4`, guarded `s3DistSqPiHalfExact : Option Int`. | **CLOSED** |
| **R2-L1** | `LOW` | `s192_safe_io.py` FIFO block, physical-CWD/`$PWD`, surrogate/`fsync`/`max_bytes` | `O_NONBLOCK` FIFO refusal, `$PWD` fallback + symlink check, surrogate/size/`fsync` guards. | **CLOSED** |
| **R2-L2** | `LOW` | Unguarded public oracle / `CS-09` helper surfaces (`ceil_root_4(True)==1`, `spfa`, etc.) | Strict `_require_true_int` / `_require_fraction` + `R3-L1` measure-nonnegativity / rectangularity guards. | **CLOSED** |
| **R2-L3** | `LOW` | Static companion mode skipped `"zero Classical.choice"` header verification | Always verifies `"zero Classical.choice"` statically and flags `kernel_verified=False`. | **CLOSED** |
| **R2-L4** | `LOW` | Cross-doc count/label precision, runtime girth, verdict consistency, golden parity tests | Exact live counts, Floyd-Warshall + SPFA labels, BFS `girth == 8`, dynamic verdicts, golden parity. | **CLOSED** |
| **R2-L5** | `LOW` | Stale `s161_q_lt_25_plateau` key name in `cs09_small_index_detector.py` | Renamed to `s161_ag4_spread_z2_sweep` across code, tests, verdict, and report. | **CLOSED** |

---

## 4. Artifact Inventory (`10` Files in `track-s192-p231-exact-math/`)

| Artifact | Lines | Bytes | SHA-256 (Verified Post-Edit) |
|---|---:|---:|---|
| [`PREREG_W22_S192_P231_MATH.json`](PREREG_W22_S192_P231_MATH.json) | 151 | 10,628 | `03e879211afb496c35d2ad5693ee3aef2eb4b43293da67c198e22b3c1afcbdaf` |
| [`s192_safe_io.py`](s192_safe_io.py) | 317 | 12,378 | `7e777216cc442ec89715a40966e91bb7cfd37f1149ff4742c58be1d47f72f5c7` |
| [`cs09_small_index_detector.py`](cs09_small_index_detector.py) | 648 | 26,628 | `6d60498e2dbbc8afdb538d17d83203a0cbeab01287ddf376197720cfc1b501c4` |
| [`lean_public_coverage_auditor.py`](lean_public_coverage_auditor.py) | 2,680 | 111,945 | `fc9cc9aeec5278761f610ccf622b07bb409019f7f0d8751ceb6c32874b632777` |
| [`s192_exact_oracles.py`](s192_exact_oracles.py) | 1,292 | 58,834 | `b08bdf20b62660ed2501f5d9ac81cf5f12cd9631e5725412b847b48e200ad588` |
| [`s192_verify_all.py`](s192_verify_all.py) | 446 | 20,496 | `836676ffa7b1b2ec7c68f017c4fcb0c75beccf10490f3cc70c3f2c2c75c4bbd1` |
| [`test_s192_exact.py`](test_s192_exact.py) | 604 | 31,861 | `d2850d0745fc68699ad459d1df001bdb442d05a6076866f0bb97a984495c5cbe` |
| [`S192ExactCompanion.lean`](S192ExactCompanion.lean) | 516 | 23,871 | `294d1d5b9616c4db2b68648bd268d03fe23cfdfd45603a316ea801e8f1ca3b8c` |
| [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) | 897 | 28,166 | `59ba70e1736d1d9410964482556993d9a9cff319e731d174802eef8911f0d34a` |
| [`S192_REPORT.md`](S192_REPORT.md) | — | — | External digest recorded in `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (a file cannot contain its own SHA-256 hash; all `9` other track files above are verified post-edit, and `STAGE1_VERDICT.json` pins the `8` tracked source/prereg/Lean artifacts). |
