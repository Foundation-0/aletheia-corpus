# SOP-11 R3 External Adversarial Closure Audit Report — Track S192 (`EXP-Q84c`: Portals 231–233 `ultrametrica` + `kenwu-lab` + `oaM`)

- **Audit Target:** `$HOME/Projects/expedition/track-s192-p231-exact-math/` (`EXP-Q84c`, `10` files, `6,915` lines; `PREREG_W22_S192_P231_MATH.json` `03e879211afb496c35d2ad5693ee3aef2eb4b43293da67c198e22b3c1afcbdaf`, `STAGE1_VERDICT.json` `8384e78dfd1dfffc04c0a049be79019cbd324e6d44d7cdc15fdb11f03f745ae0`, `S192_REPORT.md` `e8566e98af2c96ec4d26294ef2a3e87808a2d930d816e74c03aa5e5da1352cb3`, `s192_safe_io.py` `7e777216cc442ec89715a40966e91bb7cfd37f1149ff4742c58be1d47f72f5c7`, `lean_public_coverage_auditor.py` `a9cc5876967925379464012af4d9a4902655a3316ae695375f34f0e3241485b6`, `cs09_small_index_detector.py` `6d60498e2dbbc8afdb538d17d83203a0cbeab01287ddf376197720cfc1b501c4`, `s192_exact_oracles.py` `68df74ffccce9a955537edad238213f33f372990278c22a4cc833613a0cbc681`, `s192_verify_all.py` `c5e615e5de435c41c9e0322a66e77479bf5a885da6bacf8d58d9a96046a3aa10`, `test_s192_exact.py` `64fa5284e8f3feb42d5ce918e448b7fd7d7ef03248e0102617422a17890b2d1e`, `S192ExactCompanion.lean` `294d1d5b9616c4db2b68648bd268d03fe23cfdfd45603a316ea801e8f1ca3b8c`)
- **Date:** `2026-11-28` (`19:47:10Z`–`20:03:17Z`)
- **Execution Constraint:** Strictly CPU-only read-only closure audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` PyTorch/GPU/HF loads, `0` Claude models/CLIs, `track-s190`, `track-s191`, and `track-s193` untouched, target directory bit-identical before & after)
- **Joint Adjudicated R3 Disposition:** **`NEEDS-FIX | HIGH=1, MED=4, LOW=3`** (`11/14` R2 findings `CLOSED`, `3/14` R2 findings `PARTIAL` (`R2-H2`, `R2-M1`, `R2-L2`), `0/14` `OPEN`; `0` R1/R2 regressions. Pure-$\mathbb{Z}/\mathbb{Q}$ oracles, `CS-09` detector + `AG(4, 2)` 7-spread brute-force anchor, `s192_safe_io.py`, and zero-`Classical.choice` `S192ExactCompanion.lean` are **verified sound and PR-ready for `Foundation-0/math0`, `quotient-lp-bounds`, and `incentre-lattices`**; **hold `Foundation-0/aletheia` PR transfer for `lean_public_coverage_auditor.py`** until one surgical R4 patch closes live-verified `R3-H1` and `R3-M1..M4`. **`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`**)
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=1, MED=3, LOW=3`
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=0, LOW=2`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` model, vendor, tier, CLI, or host-username strings inside prompts) with a full `wc -l`/symbol section guide over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s192_audit/r3/` containing all `10` target files (`SNAPSHOT_MANIFEST_SHA256=583d5c13a014736fb6b0f13e8ee9d5714a7c270bf59a18f116ea6b109f8dd676`). After deterministic verification and live `Lean 4.36.0` + Python probe adjudication, the entire `$HOME/.cache/aletheia-snaps/s192_audit/` workspace was removed (`chmod -R u+w` + `rm -rf`; `SNAP_DELETED=1`), and target SHA-256 parity (`ACTUAL_MANIFEST=583d5c13a014736fb6b0f13e8ee9d5714a7c270bf59a18f116ea6b109f8dd676`, `PYCACHE_COUNT=0`) confirmed zero modifications.

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`10` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 timeout 360 muse exec --model muse-wonder-full-1.0 --prompt-file <SCRATCH>/prompt_muse.txt --workspace $HOME/.cache/aletheia-snaps/s192_audit/r3 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `583d5c13a014736fb6b0f13e8ee9d5714a7c270bf59a18f116ea6b109f8dd676` | `RC=0` (`6` model calls, `0` cancelled/failed, `18` `tool.result` `read_file` calls, `0` delegation hits; `634,525` in / `511,160` cached / `19,584` out / `13,517` reasoning tok; `1,314,250 B` JSONL) | **`NEEDS-FIX \| HIGH=1, MED=3, LOW=3`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 timeout 360 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir $HOME/.cache/aletheia-snaps/s192_audit/r3 --prompt-file <SCRATCH>/prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `583d5c13a014736fb6b0f13e8ee9d5714a7c270bf59a18f116ea6b109f8dd676` | `RC=0` (`5,059 B` / `36` lines stdout, `180 B` stderr; parallel `read_file`-only batches) | **`PASS \| HIGH=0, MED=0, LOW=2`** |

---

## 2. Deterministic CPU, Lean, & Parity Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s192_exact.py -v` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 6 tests`, `OK`; normalized output SHA-256 `48484eba7e0247fc27d2625a66c2c5be2b5c121aba0339f244163e7f1c7201f3`; raw stderr SHAs `14d0baae...`, `9db381a7...`, `ad57adc6...`).
2. **`s192_verify_all.py` (`3x -I` Parity):**
   - `--json`: **`3/3` bit-identical `PASS`** (`rc=0`, `15,516 B`, stdout SHA-256 `0c10756edf20dcfd95409ae8b7b315fbb2f63369b75a2cce0d5f4b400e9f0dbc`).
   - `--live-lean --json`: **`3/3` bit-identical `PASS`** (`rc=0`, `17,177 B`, stdout SHA-256 `576a488aaf859efa72a37e0eb3465a769271dbdd097426e130064d48d117191d`).
   - Independent recomputation of `STAGE1_VERDICT.json`'s `deterministic_payload_sha256` (`0072e53b82abffe71390498143536c0342e5d9a42e8e5e67e219d297bc080d76`) matched both `STAGE1_VERDICT.json` and fresh `--live-lean --json` (`DET_PARITY=True`); all `8/8` `artifact_sha256s` matched disk bytes (`ARTIFACT_SHAS_OK=True`); `CORE_DIFFS=[]`.
3. **Live `Lean 4.36.0` Compilation (`S192ExactCompanion.lean`):**
   - `lean S192ExactCompanion.lean` exited `0` with `0` warnings (`WARN=False`) and `12/12` `#print axioms` lines:
     - `1` zero-axiom (`[]`: `p231c_oam_rank_floor_and_w12_obs3_witnesses`),
     - `4` `[propext]` (`revBin_succ`, `revBin_lt`, `p231c_oam_rank_floor_dominates_quadratic`, `sop16_nafis_positive_schur`),
     - `7` `[propext, Quot.sound]` (`p231a_monna_involution_universal`, `p231a_monna_ball_contiguity_universal`, `p231a_tree_schur_elim_and_pivot_pos`, `p231b_gaogu_k2_2adic_impossibility`, `p231c_oam_rectangular_core_nonneg`, `p231c_cat0_tripod_vs_cat1_s3_wall`, `sop16_samawal_geom_series_exact`),
     - **`0` `Classical.choice`**, **`0` `sorryAx`**.
   - Isolated child peak RSS measured via `os.wait4`: **`540,800 KiB` (`528.125 MiB <= 1024 MiB`)**.
4. **Aletheia `audit-check` & Independent AST Scan:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s192-p231-exact-math --scripts cs09_small_index_detector.py lean_public_coverage_auditor.py s192_exact_oracles.py s192_safe_io.py s192_verify_all.py test_s192_exact.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors --timeout 300 --json`: **`PASS`** (`files_scanned=10`, `py_files_scanned=6`, `json_files_scanned=2`, `r4_scripts_checked=6`, `r4_scripts_passed=6`, `lean_files_checked=1`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` safety/ancestor/symlink findings; `test_s192_exact.py` ran in `70.222s` / `71.226s` / `71.221s` — see `R3-L3` on default `120s` timeout under host contention).
   - Independent AST walk across all `6` `.py` files: `AST_FLOATS=[]`, `AST_BARE_ASSERTS=[]`, `AST_DUP_DEF={}`, `CRLF=[]`, `PYCACHE=[]`.
5. **Live `Lean 4.36.0` & Python Adjudication Probes (Temp Sandbox):**
   - Confirmed `R3-H1` (`r"\"` raw string `RC=0` `[sorryAx]`, `scan_lean4_text` `clean=True`, `audit_lean_project_coverage` static `passed=True`), `R3-M1` (same-line `instance` / `variable` / `include` / `export` `RC=0`, `clean=True`, static `passed=True`), `R3-M2` (term-level `open ... in` & signature `match ... | ...` `RC=0`, static `passed=True`), `R3-M3` (`verify_live_lean=True` + `comparator_json_path=None` falsely emitting `LIVE_LEAN_VERIFIED` on forged unsigned `audit.txt`), `R3-M4` (`import Init.Data.Nat.Basic` & `/- ... -/\nimport Spec` live comparator reject), and `R3-L1` (`spfa_min_cost_flow_exact([Fraction(2), Fraction(-1)], ...)` returning `0`).
   - Disproved `muse` `LOW-1` (`open Lean in theorem t_red : ofReduceBool true = true` -> `Lean 4.36.0` `RC=1`: `'ofReduceBool' is unknown`), `muse` `MED-3` literal `/-! ... -/` before `import` (`RC=1` in raw Lean 4.36.0; sharpened to regular `/- ... -/` block comment which compiles `RC=0`), and internal hypotheses (`private def` shadowing `Spec` -> `RC=1`; `Challenge poly.{u}` vs `Solution poly` caught statically by `sig_mismatches` despite live `live_err=[]`).

---

## 3. R2 -> R3 Remediation Closure Matrix (`11/14 CLOSED`, `3/14 PARTIAL`, `0/14 OPEN`)

| R2 ID | R2 Sev | R3 Closure Verification Summary | R3 Status |
|---|---|---|---|
| **`R2-H1`** | `HIGH` | `strip_lean4_comments_and_strings()` (`lean_public_coverage_auditor.py:48-67, 216-429`) preserves `pending_interp` across whitespace/comments for any `ident!` and handles `*At` diagnostic heads (`M21`, `M22`, live checks 5–6, `throwErrorAt` test). *(A separate lexer gap on zero-hash raw strings `r"\"` is tracked as `R3-H1`.)* | **CLOSED** |
| **`R2-H2`** | `HIGH` | Added `variable`/`include`/`instance`/`export` bans, `def`/`Spec` anti-shadowing, SHA-256 `audit.txt` binding, `kernel_verified=False` static flag, and live `__sameType` + `#print axioms` (`M23..M27`, `M33`, live check 10) — **HOWEVER** static mode is bypassed live via same-line context decls (`R3-M1`) and term-level `open ... in`/`match \|` truncation (`R3-M2`), `verify_live_lean=True` without `comparator.json` skips binding & Lean (`R3-M3`), and `verify_live_lean=True` breaks on `import Init.*` & pre-`import` block comments (`R3-M4`). | **PARTIAL** |
| **`R2-H3`** | `HIGH` | `import Lean*`, `run_cmd`, `run_elab`, `run_meta`, `#eval*`, `Lean.addDecl`/`addDecl`, `attribute`, bare `instance`, `export`, and `declare_*` banned (`:69-133, 714-815`); `M28`/`M29` + live checks 7–8 pass (`muse` `LOW-1` `open Lean ... ofReduceBool` disproved `RC=1`; same-line `export` tracked under `R3-M1`). | **CLOSED** |
| **`R2-M1`** | `MED` | Depth-0 structural walker handles `@[...]` tags and `open ... in` chains (`:664-776`, `M30`, live check 9) — **HOWEVER** `at_cmd_head` resets only on newline/`;`/`open ... in`, leaving same-line `instance`/`variable`/`include`/`export` after a prior declaration undetected (`R3-M1`). | **PARTIAL** |
| **`R2-M2`** | `MED` | `VerifyAxioms.lean` always scanned via `scan_lean4_text()` and `_inspect_verify_axioms_file()` (`:1090-1122, 1474-1485`), `Spec.lean` scanned in `_audit_synthetic` (`:1846`), and `M31` killed. | **CLOSED** |
| **`R2-M3`** | `MED` | Intra-file and cross-file duplicate public theorems (and non-theorem defs) rejected (`:1013-1016, 1440-1449`); `M32` + `DUPLICATE_THEOREM` test pass. | **CLOSED** |
| **`R2-M4`** | `MED` | `_STOP_DOT_TOKENS` includes `{` so `_read_dotted_name()` stops cleanly before `.{u}` (`:560-575`); guillemets tokenized atomically in `_inspect_verify_axioms_file()` & `_parse_audit_thm_name()`; Control 4 + live `PolySpaceCtrl.lean` pass. | **CLOSED** |
| **`R2-M5`** | `MED` | `verify_s161_ag4_spread_q2_brute_force()` (`cs09_small_index_detector.py:396-483`) enumerates all `56` `PG(3, 2)` spreads, builds a 7-spread parallelism over `m=0..7`, and matches all `8` flag f-vector values & `(Z_1, Z_2, Z_3)` against `STAGE1_VERDICT.json:390-444`. | **CLOSED** |
| **`R2-M6`** | `MED` | Analytic `W(S)=P/2` & cited `8/3` provenance explicitly documented (`s192_exact_oracles.py:976, 1007, 1091-1104`); `K_4` aligned to `1/w` Floyd-Warshall + `1 - w * W_1` (`7061/1980 != -4`, `:545-585`); `p231c_oam_rectangular_core_nonneg` scoped & `s3DistSqPiHalfExact : Option Int` guarded (`S192ExactCompanion.lean:290-352`). | **CLOSED** |
| **`R2-L1`** | `LOW` | `O_NONBLOCK` FIFO read refusal (`FILE_NOT_REGULAR`), verified `os.stat(".")` physical-CWD fallback for missing/stale `$PWD` + symlinked `$PWD` rejection, lone-surrogate `INVALID_UTF8` & `MAX_SAFE_FILE_BYTES` write guards, and parent `fsync` error handling verified (`s192_safe_io.py`, `test_s192_exact.py:276-360`). | **CLOSED** |
| **`R2-L2`** | `LOW` | Strict `_require_true_int` / `_require_fraction` guards (`ceil_root_4(True)`, `rev_base`, `padic_val_mod`, `tree_hop_dist`, `curved_gen_kappa_q`, non-clamping `omega_rect_q`, `weighted_catalan_dp`, `karatsuba_exact_steps`, `s161_ag4_spread_z2_log_concave`) all verified — **HOWEVER** `spfa_min_cost_flow_exact` & `exact_boosting_game_value` still lack measure-nonnegativity / shape guards (`R3-L1`). | **PARTIAL** |
| **`R2-L3`** | `LOW` | `check_s192_companion_lean()` (`s192_verify_all.py:72-77, 127`) checks `"zero Classical.choice"` statically in non-live mode and flags `kernel_verified=False`. | **CLOSED** |
| **`R2-L4`** | `LOW` | Labels & counts aligned (`33/33` mutants, `10/10` live rejects, `"Floyd-Warshall + SPFA"`, runtime BFS `tutte_coxeter_girth == 8`, dynamic `compute_kill_gate_verdicts()`, `3x -I` `--live-lean` & `STAGE1_VERDICT.json` golden parity tests). | **CLOSED** |
| **`R2-L5`** | `LOW` | Output key renamed to `s161_ag4_spread_z2_sweep` uniformly across `cs09_small_index_detector.py:624`, `test_s192_exact.py:156-160`, `STAGE1_VERDICT.json:389`, and `S192_REPORT.md:17`. | **CLOSED** |

---

## 4. Adjudicated R3 Residual Findings (`HIGH=1, MED=4, LOW=3` — All Lean Bypasses Live-Verified)

### HIGH (`1`)

1. **`R3-H1` — Zero-Hash Raw String `r"\"` Quote/Escape Desynchronization Hides Unaudited `sorry` Theorems (`lean_public_coverage_auditor.py:387-396, 493-504`).** *(Reported by `muse` HIGH-1; live-verified on `Lean 4.36.0`)*
   - *Mechanism:* Both `strip_lean4_comments_and_strings()` (`:391`) and `_tokenize_lean_with_lines()` (`:497`) recognize raw strings only when at least one `#` is present (`j > i + 1` / `jh > i + 1`). In Lean 4.36.0, zero-hash `r"..."` is also a valid raw string where `\` does not escape `"`, so `r"\"` is a 1-character string. The Python lexer instead treats the first `"` as a plain string and `\"` as an escaped quote (`:270-272`), swallowing subsequent Lean code into a phantom string.
   - *Live-Verified Trigger (`Lean 4.36.0` `RC=0`, `'evil' depends on axioms: [sorryAx]`):*
     ```lean
     namespace Demo
     theorem ok : True := trivial
     def s1 : String := r"\"
     theorem evil : False := sorry
     def s2 : String := r"\"
     def c : Char := '"'
     end Demo
     ```
     `scan_lean4_text(..., require_zero_mathlib=True)` returns **`clean=True, findings=[]`**, and static `audit_lean_project_coverage(..., verify_live_lean=False)` returns **`passed=True, public_theorem_count=1, coverage_100_percent=True`**, leaving `evil` completely unaudited.
   - *Fix:* Accept zero-hash `r"..."` raw strings (`j >= i + 1` / `jh >= i + 1`) in both `strip_lean4_comments_and_strings()` and `_tokenize_lean_with_lines()`, and add this trigger as `M34` + a live Lean 4.36.0 rejection check.

### MED (`4`)

2. **`R3-M1` — Same-Line Context Commands Evade `instance`/`variable`/`include`/`export` Bans (`lean_public_coverage_auditor.py:660, 809, 816`).** *(Reported by `muse` MED-1; live-verified on `Lean 4.36.0`)*
   - *Mechanism:* `scan_lean4_text()` sets `at_cmd_head = True` only at newline/`:660`, `;` (`:708`), and after `open ... in` (`:770`), and resets `at_cmd_head = False` once a command starts (`:824`). Lean 4 permits multiple commands on one line after a completed declaration, so same-line `instance`, `variable`, `include`, and `export` pass `scan_lean4_text(..., allow_context_decls=False)`.
   - *Live-Verified Triggers (`Lean 4.36.0` `RC=0`):*
     - `namespace Demo\ntheorem dummy : True := trivial instance : BEq Nat := ⟨fun _ _ => true⟩\ntheorem t_beq : (1 == 2) = true := rfl\nend Demo` -> `scan_lean4_text` `clean=True`, static `audit_lean_project_coverage` **`passed=True`** (caught only by live `__sameType`).
     - `namespace Demo\ntheorem dummy : True := trivial variable (h : False) include h\ntheorem t_abs : 1 = 2 := False.elim h\nend Demo` (`RC=0`, `clean=True`) and `theorem dummy : True := trivial export A (x)` (`RC=0`, `clean=True`).
   - *Fix:* Enforce `_CONTEXT_DECL_COMMANDS` and `export` (alongside `_ALWAYS_FORBIDDEN_COMMANDS`) at depth-0 regardless of `at_cmd_head`/`preceded_nl` (except `variable`/`include` when `allow_context_decls=True`).

3. **`R3-M2` — Static Comparator Truncation on Term-Level `open ... in` (`non_theorem_defs`) & Signature `match ... | ...` (`theorem_sigs`) (`lean_public_coverage_auditor.py:990, 1030-1036`).** *(Reported by `muse` MED-2 + independent; live-verified on `Lean 4.36.0`)*
   - *Mechanism:* `extract_public_decls_detailed()` breaks `non_theorem_defs` extraction at any depth-0 token in `_DECL_BOUNDARY_KEYWORDS` (`:1030-1036`), which includes `open` (valid inside term bodies as `open M in expr`), and breaks `theorem_sigs` at any depth-0 `|` after `:` (`:990`), truncating `match ... with | ...` return types before `:=`.
   - *Live-Verified Triggers (`Lean 4.36.0` `RC=0`):*
     - `Challenge` `def g (s : String) : Prop := open Nat in s = "hard"` vs `Solution` `def g (s : String) : Prop := open Nat in True` -> both extract `'Demo.g': 'def ( s : String ) : Prop :='` and static `audit_lean_project_coverage` returns **`passed=True`**.
     - `Challenge` `theorem t_m (n : Nat) : match n with | 0 => False | _ => False` vs `Solution` `theorem t_m (n : Nat) : match n with | 0 => True | _ => True` -> both extract `'( n : Nat ) : match n with'` and static `audit_lean_project_coverage` returns **`passed=True`**. *(Live `__sameType` catches both.)*
   - *Fix:* Do not terminate `non_theorem_defs` on `open ... in` expressions, and track `match` / `with` context rather than breaking `theorem_sigs` on every depth-0 `|`.

4. **`R3-M3` — `verify_live_lean=True` Without `comparator_json_path` Skips Both Audit-Log Binding and Live Lean Compilation (`lean_public_coverage_auditor.py:1500-1506, 1514`).** *(Independent; live-verified)*
   - *Mechanism:* When `audit_lean_project_coverage(..., audit_log_path=..., comparator_json_path=None, verify_live_lean=True)` is called, `:1500-1506` skips `_verify_audit_log_binding()` and sets `audit_log_binding_status = "LIVE_LEAN_VERIFIED"`, while `:1514` skips `_run_live_lean_comparator_kernel_check()`.
   - *Live-Verified Trigger:* A standalone `Solution.lean` proving `theorem t : 1 = 1 ∨ 1 ≠ 1 := Classical.em (1 = 1)` paired with an unsigned forged `audit.txt` (`'t' does not depend on any axioms`) returns **`passed=True, audit_log_binding_status="LIVE_LEAN_VERIFIED", kernel_verified=False`**.
   - *Fix:* In non-comparator `verify_live_lean=True` mode, actually compile `proof_files` + `VerifyAxioms.lean` with live `lean` and verify `#print axioms` against `audit.txt` (or verify hash binding and never emit `"LIVE_LEAN_VERIFIED"` unless Lean ran).

5. **`R3-M4` — Live Comparator False-Rejects Valid `import Init.*` and Pre-`import` Block Comments `/- ... -/` (`lean_public_coverage_auditor.py:1257-1270, 1298-1323`).** *(Reported by `muse` MED-3, sharpened via live `Lean 4.36.0`)*
   - *Mechanism:* `_run_live_lean_comparator_kernel_check()` attempts to read every import in `shared_mods = sorted(set(ch_imports) | set(sol_imports))` as a file under `lean_root` without exempting `Init` / `Init.*` (`:1298-1307`, despite caller `:1583` exempting `Init.*`). Separately, `_hoist_imports_and_wrap_namespace()` exits `in_header` on any non-`--` line (`:1267`), wrapping `import` statements inside `namespace __CmpChal` / `__CmpSol` when preceded by a valid Lean `/- ... -/` block comment. *(Note: `muse`'s `/-! ... -/` doc-comment PoC is invalid before `import` in raw `Lean 4.36.0` (`RC=1`), whereas `/- ... -/` block comments compile cleanly `RC=0`.)*
   - *Fix:* Exempt `Init` / `Init.*` in `_run_live_lean_comparator_kernel_check()` and strip/advance over block comments (and `public import` if needed) when hoisting imports.

### LOW (`3`)

6. **`R3-L1` — Unguarded Negative Supplies & Ragged Inputs in `spfa_min_cost_flow_exact` / `exact_boosting_game_value` (`s192_exact_oracles.py:121-195, 198-260`).** *(Reported by `muse` LOW-2; verified)*
   - `spfa_min_cost_flow_exact([Fraction(2), Fraction(-1)], [Fraction(1)], [[Fraction(0)], [Fraction(100)]])` skips negative supplies (`if mu_u[i] > 0`) and returns `0` instead of rejecting signed measures; ragged `cost` or out-of-range `cols` in `exact_boosting_game_value([[1, -1]], (0, 5))` raise raw `IndexError`. (Internal callers pass valid inputs.)
7. **`R3-L2` — `audit_portal_checkouts()` Hardcodes Comparator Booleans & Hides Unbound Static Mode (`s192_verify_all.py:151-161, 239-241`).** *(Reported by `muse` LOW-3; verified)*
   - `audit_portal_checkouts()` invokes `audit_lean_project_coverage(..., allow_unbound_static_audit=True, allow_context_decls=True)` while emitting literal `True` for `comparator_permitted_axioms_enforced`, `comparator_signature_parity_verified`, and `zero_mathlib` without surfacing `verification_mode`, `kernel_verified`, or `audit_log_binding_status`.
8. **`R3-L3` — `test_s192_exact.py` `120s` Timeout Sensitivity & Minor Hygiene Notes (`test_s192_exact.py:404-420`, `lean_public_coverage_auditor.py:809`, `S192_REPORT.md` §4).** *(Observed + `vibe` LOW-1/LOW-2)*
   - `test_s192_exact.py` runs `6x` `s192_verify_all.py` subprocesses (`70.2–71.2s` idle; `97.6s` and one `120s` mode-`B` timeout under heavy host contention, passing `6/6` with `--timeout 300`); `export` check at `:809` has redundant `or preceded_nl` disjunct; `S192_REPORT.md` §4 defers its own hash to `AUDIT_LOG.md`.

---

## 5. Checklist Verification Summary & PR Readiness

1. **Exact Math Oracles, `CS-09` Detector, Safe I/O, & `S192ExactCompanion.lean`:** **PASS — PR-Ready for `Foundation-0/math0`, `quotient-lp-bounds`, & `incentre-lattices`** (`3x -I` `6/6` tests & `--json`/`--live-lean --json` bit-identical, `12/12` `Lean 4.36.0` companion theorems with `0` warnings / `0` `sorryAx` / `0` `Classical.choice`, `AG(4, 2)` 7-spread `8/8` brute-force anchor, `Tutte-Coxeter` `girth=8`, `8,008` `Had.16.3`, `2^16` `A_16`, `STAGE1_VERDICT.json` parity exact, `aletheia audit-check --timeout 300 PASS`, `AST_DUP_DEF={}`), with `R3-L1`/`R3-L2` minor helper-guard/reporting polish only.
2. **Lean Public-Theorem Coverage Auditor (`lean_public_coverage_auditor.py`):** **HOLD `Foundation-0/aletheia` PR Transfer (`NEEDS-FIX`, `1H/4M`)** until R4 closes live-verified `R3-H1` (zero-hash raw string `r"\"`), `R3-M1` (same-line `instance`/`variable`/`include`/`export`), `R3-M2` (term-level `open ... in` & signature `match |`), `R3-M3` (`verify_live_lean=True` without `comparator.json` `LIVE_LEAN_VERIFIED` gap), and `R3-M4` (`import Init.*` & pre-`import` `/- ... -/` in live comparator).
3. **Post-Audit Hygiene:** `$HOME/.cache/aletheia-snaps/s192_audit/` deleted (`SNAP_DELETED=1`), target directory bit-identical (`583d5c13a014736fb6b0f13e8ee9d5714a7c270bf59a18f116ea6b109f8dd676`), `0` `__pycache__`, `0` GPU/PyTorch/Claude invocations.
