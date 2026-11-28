# SOP-11 R2 External Adversarial Closure Audit Report — Track S192 (`EXP-Q84c`: Portals 231–233 `ultrametrica` + `kenwu-lab` + `openai/math` `oaM`)

- **Audit Target:** `$HOME/Projects/expedition/track-s192-p231-exact-math/` (`EXP-Q84c`, `10` files, `5,338` lines; `PREREG_W22_S192_P231_MATH.json` `03e879211afb496c35d2ad5693ee3aef2eb4b43293da67c198e22b3c1afcbdaf`, `STAGE1_VERDICT.json` `04ac429d874eb9f4a1e4d294257f3c0dfbf750cf750c8c26dc914f23ffab14d9`, `S192_REPORT.md` `3f43cf24fa43e0688ebaa2f9e8c93073f769576c8c770d46eddc23e809d8de7e`, `s192_safe_io.py` `a39c09f4d1a1f88f23a1aef5539992f66dd5b179b2ee34d3c1f17af6a7a24589`, `lean_public_coverage_auditor.py` `54d20f2fee66a9992d3f431e2626baecbeb736df96b22c77b89a0a608ff7b9e6`, `cs09_small_index_detector.py` `a9f632ea5d224a4b171c346c6df41c6f229f040a9e85e7726b93fe64e9c7efe0`, `s192_exact_oracles.py` `1af03697dd09ba20960af11eda723c2146f2f55b7cd41e49a1a725a4c7d16533`, `s192_verify_all.py` `cdf3f91958531698527a156a1c3b583ad24d602c7e40697526ee1896b718c544`, `test_s192_exact.py` `b5f560ff5bc8140ff46ecdd2cb1b9ba8c622faab167684c819b6b16734d07e8a`, `S192ExactCompanion.lean` `9c45710746baae35ab3551e73772b69b5d3c588548cd7098084a440d5d9560f2`)
- **Date:** `2026-11-28` (`19:05:14Z`–`19:15:00Z`)
- **Execution Constraint:** Strictly CPU-only read-only closure audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` PyTorch/GPU/HF loads, `0` Claude models/CLIs, `track-s190`, `track-s191`, and `track-s193` untouched, target directory bit-identical before & after)
- **Joint Adjudicated R2 Disposition:** **`NEEDS-FIX | HIGH=3, MED=6, LOW=5`** (`11/20` R1 findings `CLOSED`, `9/20` R1 findings `PARTIAL`, `0/20` `OPEN`; `14` adjudicated residual findings after live `Lean 4.36.0` + Python probe validation of external outputs. Exact-arithmetic oracles, `CS-09` detector core, `s192_safe_io.py`, and zero-`Classical.choice` `S192ExactCompanion.lean` pass deterministic CPU/Lean checks cleanly, while `lean_public_coverage_auditor.py` retains live-verified lexer/command/comparator escapes before PR transfer to `Foundation-0/aletheia`; **`SNAP_DELETED=1`**)
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=3, MED=6, LOW=5`
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=0, LOW=3`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` model, vendor, tier, CLI, or host-username strings inside prompts) with a full `wc -l`/symbol section guide over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s192_audit/r2/` containing all `10` target files (`SNAPSHOT_MANIFEST_SHA256=75f533a70471da3500328181be6b58a4e6b4f6505b58599f2e5284e4695ab2d5`). After deterministic execution and live bypass verification, the entire `$HOME/.cache/aletheia-snaps/s192_audit/` workspace was removed (`chmod -R u+w` + `rm -rf`; `SNAP_DELETED=1`), and target SHA-256 parity (`ACTUAL_MANIFEST=75f533a70471da3500328181be6b58a4e6b4f6505b58599f2e5284e4695ab2d5`) confirmed zero modifications.

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`10` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 timeout 360 muse exec --model muse-wonder-full-1.0 --prompt-file <SCRATCH>/prompt_muse.txt --workspace $HOME/.cache/aletheia-snaps/s192_audit/r2 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `75f533a70471da3500328181be6b58a4e6b4f6505b58599f2e5284e4695ab2d5` | `RC=0` (`7` model calls, `0` cancelled/failed, `22` `tool.result` `read_file` calls, `0` delegation calls; `597,443` in / `495,532` cached / `23,733` out / `10,628` reasoning tok; `1.8 MiB` JSONL) | **`NEEDS-FIX \| HIGH=3, MED=6, LOW=5`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 timeout 360 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir $HOME/.cache/aletheia-snaps/s192_audit/r2 --prompt-file <SCRATCH>/prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `75f533a70471da3500328181be6b58a4e6b4f6505b58599f2e5284e4695ab2d5` | `RC=0` (`6.9 KiB` / `44` lines stdout, `180 B` stderr; parallel `read_file`-only batches) | **`PASS \| HIGH=0, MED=0, LOW=3`** |

---

## 2. Deterministic CPU, Lean, & Parity Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s192_exact.py -v` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 6 tests`, `OK`; normalized output SHA-256 `c0b5540b54b206a80c2470066bef10e669190fa775a1d82201edf793570fbfae`; raw SHAs `2378d42c...`, `4ad8ba10...`, `7f13ea82...`, `1,056 B`).
2. **`s192_verify_all.py` (`3x -I` Parity):**
   - `--json`: **`3/3` bit-identical `PASS`** (`rc=0`, `13,927 B`, stdout SHA-256 `30b79f56ae1d8ed023fd6cbc31046c82892f371451ec7f50c0a385c326ee526d`).
   - `--json --live-lean`: **`3/3` bit-identical `PASS`** (`rc=0`, `15,274 B`, stdout SHA-256 `ca5e55572132099ad1ca51eb5ae34f48c025e1511741c35b4cf1231957b1db4c`; standalone `deterministic_payload_sha256` without `--portal-root` `afdf670e34fd6dc8c20e8943fefcf55b6481048a81ed07fd1a780a4821414e6d`).
   - Independent recomputation of `STAGE1_VERDICT.json`'s `deterministic_payload_sha256` (excluding `artifact_sha256s`, `host_rss_telemetry`, and `deterministic_payload_sha256`) matched **`True`** (`1736d5ccf12d1999e53f6ca56dc2eba2c41455c237dac7227116866cd5f44793`); all `8/8` `artifact_sha256s` matched disk bytes identically, and comparing fresh `--json --live-lean` fields (`schema`, `track_id`, `queue_ids`, `prereg_id`, `oracle_class`, `novelty_tags`, `compute_constraints`, `kill_gates`, `companion_pure_init_lean`) against `STAGE1_VERDICT.json` yielded **`diffs=[]`**.
3. **Live `Lean 4.36.0` Compilation (`S192ExactCompanion.lean`):**
   - `lean S192ExactCompanion.lean` exited `0` with `0` warnings and `12/12` `#print axioms` output lines:
     - `1` zero-axiom (`[]`: `p231c_oam_rank_floor_and_w12_obs3_witnesses`),
     - `4` `[propext]` (`revBin_succ`, `revBin_lt`, `p231c_oam_rank_floor_dominates_quadratic`, `sop16_nafis_positive_schur`),
     - `7` `[propext, Quot.sound]` (`p231a_monna_involution_universal`, `p231a_monna_ball_contiguity_universal`, `p231a_tree_schur_elim_and_pivot_pos`, `p231b_gaogu_k2_2adic_impossibility`, `p231c_oam_rectangular_core_nonneg`, `p231c_cat0_tripod_vs_cat1_s3_wall`, `sop16_samawal_geom_series_exact`),
     - **`0` `Classical.choice`**, **`0` `sorryAx`**.
   - Isolated child peak RSS measured via `resource.getrusage`: **`546,740 KiB` (`533.93 MiB <= 1024 MiB`)**.
4. **Aletheia `audit-check` & Independent AST Scan:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s192-p231-exact-math --scripts cs09_small_index_detector.py lean_public_coverage_auditor.py s192_exact_oracles.py s192_safe_io.py s192_verify_all.py test_s192_exact.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors --json`: **`PASS`** (`files_scanned=10`, `py_files_scanned=6`, `json_files_scanned=2`, `r4_scripts_checked=6`, `r4_scripts_passed=6`, `lean_files_checked=1`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` safety/ancestor/symlink findings).
   - Independent AST walk across all `6` `.py` files: `AST_FLOATS=[]`, `AST_BARE_ASSERTS=[]`, `AST_INTRA_DUPS=[]`, **`AST_DUP_DEF={}`**.
5. **Independent Adversarial & Math Cross-Checks (Executed in Temp Sandbox from Read-Only Snapshot):**
   - Verified `Tutte-Coxeter` incidence graph has `15` synthemes (`30` vertices), all degrees `[3]`, and exact BFS **`girth = 8`**; verified `S161` formula transitions `True` (`q=2..24`) to `False` (`q=25..29`) with `neg_htypes_count=0`; verified `Had.16.3` `8,008` `6`-subsets `min=-1, max=-3/7`; verified `rc_perm17` is a valid permutation of `1..17`.
   - Verified R1 regression fixes pass (`s!"{(sorry : Nat)}"`, `r#" " "#` quote-flip, `@[simp]`/`«quoted_thm»`/`α_thm`/`section Foo`, `permitted_axioms=[]`, `M1..M20`), **AND live-verified remaining Lean 4.36.0 bypasses (`R2-H1..H3`, `R2-M1..M4`)** while disproving `muse`'s `N1` zero-hash `r" " "` / `N.s!"..."` and `N7` `private export` PoCs (`RC=1` invalid Lean syntax).

---

## 3. R1 -> R2 Remediation Closure Matrix (`11/20 CLOSED`, `9/20 PARTIAL`, `0/20 OPEN`)

| R1 ID | R1 Sev | R2 Closure Verification Summary | R2 Status |
|---|---|---|---|
| **`R1-H1`** | `HIGH` | `strip_lean4_comments_and_strings()` (`lean_public_coverage_auditor.py:102-299`) handles brace-depth `s!"..."`/`m!"..."`/`f!"..."` and `r#*"..."#*`, passing `M11..M13` & live checks — **HOWEVER** `:281` requires zero whitespace between `!` and `"`, so `s! "{(sorry : Nat)}"` and `println! "{(sorry : Nat)}"` (`Lean 4.36.0` `RC=0`, `[sorryAx]`) return **`clean=True`** (`R2-H1`). | **PARTIAL** |
| **`R1-H2`** | `HIGH` | `@[...]` attributes, multi-line headers, `«...»`, Unicode identifiers, `theorem`/`lemma`, and `namespace`/`section`/`mutual`/`end` stacks (`lean_public_coverage_auditor.py:472-638`) pass `M14` & positive control 3 — **HOWEVER** `theorem poly.{u}` corrupts to `'poly.{'` (`R2-M4`), duplicate theorem names overwrite silently (`R2-M3`), and `#print axioms «has space»` truncates (`R2-M4`). | **PARTIAL** |
| **`R1-H3`** | `HIGH` | Fail-closed `permitted_axioms` (`:792-805`), `keep_literals=True` header parity (`:806-830`), and duplicate-log rejection (`:681-694`) pass `M15..M17, M20` — **HOWEVER** comparator parity checks theorem-header text only (bypassed live via `variable+include`, `def` swap, global `instance`), and `audit_lean_project_coverage()` never binds `audit_log_path` to fresh `lean` compilation (`R2-H2`). | **PARTIAL** |
| **`R1-H4`** | `HIGH` | `S192ExactCompanion.lean:4` `"zero Classical.choice"` verified live on `Lean 4.36.0` across `12/12` theorems (`1 []`, `4 [propext]`, `7 [propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`), matching `STAGE1_VERDICT.json:15-66` & `S192_REPORT.md:25-41` (`R2-L3` notes static-mode skip only). | **CLOSED** |
| **`R1-H5`** | `HIGH` | Genuine `Q4` unit quaternions (`_quat_dot`/`_quat_norm_sq`/`_s3_geodesic_dist_sq_pi_half`) & `3x3` tripod Gram (`det=-4`, `vGv=-3`) implemented in `s192_exact_oracles.py:812-973` and `S192ExactCompanion.lean:310-433` (minor helper precision/citation notes tracked in `R2-M6`). | **CLOSED** |
| **`R1-M1`** | `MED` | `open_dir_nofollow()` (`s192_safe_io.py:64-99`) walks `/` with `O_DIRECTORY\|O_NOFOLLOW` + `ELOOP`/`lstat`, `write_lf_text()` (`:222-282`) uses `O_CREAT\|O_EXCL\|O_NOFOLLOW` + `fsync` + `dir_fd` `os.replace`, and symlink pre-checks were removed (`test_s192_exact.py:202-252`; minor FIFO/`PWD` polish in `R2-L1`). | **CLOSED** |
| **`R1-M2`** | `MED` | Expanded `FORBIDDEN_LEAN_TOKEN_RE`/`FORBIDDEN_LEAN_COMMAND_RE`/`IMPORT_LINE_RE`/`_find_cf_chars` (`lean_public_coverage_auditor.py:45-88`), recursive `UltrametricaProofs/**/*.lean` + `scan_only_files` + `CLAIMS.md` (`s192_verify_all.py:112-148`) — **HOWEVER** `import Lean` + `run_cmd` `addDecl`, global `instance`, `attribute [instance\|extern]`, `@[...]`/`open ... in`-prefixed commands (`R2-H3`, `R2-M1`), and unscanned `VerifyAxioms.lean` (`R2-M2`) bypass scanning. | **PARTIAL** |
| **`R1-M3`** | `MED` | Incoming constraint checked against prior constraints before insertion (`cs09_small_index_detector.py:161-180`); `k2_full_2_40.failure` records `n=19, conflict_with_n=3, d_conflict=11, d_n=8` (`STAGE1_VERDICT.json:200-206`, `test_s192_exact.py:116-117`). | **CLOSED** |
| **`R1-M4`** | `MED` | Enforced `2 <= n_min < n_max` (`:89`), span-based `short_window_warning` (`:206-208`), non-null `failure` on dual-parity failure (`:126-130`), deterministic tie-break (`:201-204`), and `horizon_local_crossover` (`:290,300`), tested at `test_s192_exact.py:128-140`. | **CLOSED** |
| **`R1-M5`** | `MED` | Synthetic `q < 25` dict replaced with pure-integer `s161_ag4_spread_z2_log_concave(q)` (`cs09_small_index_detector.py:315-389, 496`), verified `True` (`2..24`) -> `False` (`25..29`) (missing small-`q` brute-force anchor tracked as `R2-M5`; stale key name as `R2-L5`). | **CLOSED** |
| **`R1-M6`** | `MED` | Dead line removed; Tutte-Coxeter SPFA (`-30`), `8,008` Bareiss `Had.16.3` (`-3/7`) vs `S0` (`-1/3`), `12`-machine `CLP(P,3)` mod-3 (`2`), `K_{1,3}` (`0` vs `-6`) verified — **HOWEVER** flat `mean_w = perim / 2` & imported `oam_shared_rate = 8/3` remain assigned, and `K_4` uses unweighted `0/1` costs & `1 - W_1` (`R2-M6`). | **PARTIAL** |
| **`R1-M7`** | `MED` | Complete parity deduction excluding `c ∉ {3, 11}` (incl. `c < 0`) in `s192_exact_oracles.py:667-673` plus universal `S192ExactCompanion.lean:235-251` (`∀ alpha c : Int`) & mod-`2^12` exhaustion (`0` solutions). | **CLOSED** |
| **`R1-M8`** | `MED` | `p231a_tree_schur_elim_and_pivot_pos`, `p231b_gaogu_k2_2adic_impossibility`, and `p231c_cat0_tripod_vs_cat1_s3_wall` substantially strengthened — **HOWEVER** `p231c_oam_rectangular_core_nonneg` (`S192ExactCompanion.lean:290-308`) proves only `X <= X + ex^2` for arbitrary `ex`, and `s3DistSqPiHalf` (`:325-329`) is a sign table (`R2-M6`). | **PARTIAL** |
| **`R1-M9`** | `MED` | Separate budgets `max_python_ram_mib=512` (`27,700 KiB`) and `max_lean_compiler_ram_mib=1024` (`512,136 KiB`; isolated `546,740 KiB`) enforced across `PREREG:17-19`, `s192_verify_all.py:256-257,324-331`, `STAGE1_VERDICT.json:92-106`, and `S192_REPORT.md:5-7`. | **CLOSED** |
| **`R1-L1`** | `LOW` | Dynamic counts implemented in `s192_verify_all.py:48-94` — **HOWEVER** `S192_REPORT.md:16` mislabels Floyd-Warshall (`s192_exact_oracles.py:465`) as `"Dijkstra"`, claims `"5/5"` live rejects for `4` tests (`:1081-1127`), and `lean_public_coverage_auditor.py:16` says `"dynamically sized mutant count"` for a fixed `20`-item list (`R2-L4`). | **PARTIAL** |
| **`R1-L2`** | `LOW` | `k=1..22` survey (`cs09_small_index_detector.py:427-446`) and `karatsuba_full_1_to_512` (`:450-464`) wired; `8`-file input SHA-256 manifest enforced unconditionally in `STAGE1_VERDICT.json:2-10`, with `STAGE1_VERDICT.json` & `S192_REPORT.md` hashes logged in `S192_REPORT.md:8,86-87` and `AUDIT_LOG.md`. | **CLOSED** |
| **`R1-L3`** | `LOW` | Exhaustive `O(N)` Monna bucket partition (`131,072` pairs at `N=128`), live `GF(2)` rank `5` + `2^16` `A_16` scan (`2,048` codewords, `d_min=4`), and explicit Kantorovich dual flow conservation (`{0:2, 1:5, 2:-7}`) verified (`s192_exact_oracles.py:257-277, 974-998, 1109-1120`). | **CLOSED** |
| **`R1-L4`** | `LOW` | `test_s192_exact.py` expanded to `6` methods including `3x -I` subprocess parity (`:276-292`) — **HOWEVER** `--live-lean` parity & golden check against committed `STAGE1_VERDICT.json` are still untested (`R2-L4`). | **PARTIAL** |
| **`R1-L5`** | `LOW` | CLI functions renamed (`_cli_cs09_detector`, `_cli_lean_auditor`, `_cli_exact_oracles`, `_cli_verify_all`); independent AST scan confirms **`AST_DUP_DEF={}`**. | **CLOSED** |
| **`R1-L6`** | `LOW` | `cs09_small_index_detector.py` validates `bool`/`float`, `n_min < n_max`, and `MAX_MOD_EXP=4096` — **HOWEVER** `s192_exact_oracles.py:37-87, 801` public helpers (`ceil_root_4(True)==1`, `rev_base(True,2,1)==0`, `omega_rect_q` clamping) and CS-09 `q`/`max_n` upper bounds lack guards (`R2-L2`). | **PARTIAL** |

---

## 4. Adjudicated R2 Residual Findings (`HIGH=3, MED=6, LOW=5` — All Lean Bypasses Live-Verified)

### HIGH (`3`)

1. **`R2-H1` — Lean Lexer Whitespace-Interpolation Escape (`s! "..."`, `println! "..."`) (`lean_public_coverage_auditor.py:278-286`).** *(Live-verified on `Lean 4.36.0`)*
   - *Mechanism:* `strip_lean4_comments_and_strings()` sets `pending_interp = True` only when `"` sits immediately at `w_end + 1` (`src[w_end + 1] == '"'`), contradicting its own `"optional immediate"` comment (`:280`). Any whitespace between `!` and `"` causes Lean 4 interpolated strings to be stripped as plain strings, hiding `{...}` escapes.
   - *Live-Verified Triggers (`Lean 4.36.0` `RC=0`, `sorryAx` emitted):*
     - `def leak_sp : String := s! "{(sorry : Nat)}"` (`RC=0`, `'leak_sp' depends on axioms: [sorryAx]`) -> `scan_lean4_text(..., require_zero_mathlib=True)` returns **`clean=True, findings=[]`**.
     - `def leak_pr : IO Unit := println! "{(sorry : Nat)}"` (`RC=0`, `'leak_pr' depends on axioms: [propext, sorryAx]`) -> `scan_lean4_text(..., require_zero_mathlib=True)` returns **`clean=True, findings=[]`**.
     - *(Adjudication note: `muse`'s `N1` zero-hash `r" " "` and `N.s!"..."` PoCs were disproved on `Lean 4.36.0` — both fail syntax/elaboration with `RC=1`.)*
   - *Fix:* Skip horizontal whitespace between `!` and `"` before setting `pending_interp = True`, handle `*At` diagnostic forms, and add `M21`/`M22` live mutants.

2. **`R2-H2` — Comparator Textual-Parity Bypasses (`variable`/`include`, `def` Redefinition, Global `instance`, Unbound `audit_log_path`) (`lean_public_coverage_auditor.py:592-631, 716-841`).** *(Reported by `muse` N2; independently live-verified)*
   - *Mechanism:* `audit_lean_project_coverage()` compares only normalized tokens between `theorem <name>` and `:=`/`where`, ignoring `variable`/`include` binders, `def`/`structure` bodies (since `Solution` is barred from importing `Challenge`, `Solution` redefines symbols locally), global `instance` overrides, `export`, and `Solution` imports of `Spec` or third modules; moreover it never invokes `lean` to verify `audit_log_path` or elaborated type equality.
   - *Live-Verified Triggers (`Lean 4.36.0` `RC=0`):*
     - **`variable` + `include`:** `Challenge` `theorem absurd_goal : 1 = 2 := by sorry` vs `Solution` `variable (h : False)\ninclude h\ntheorem absurd_goal : 1 = 2 := False.elim h` compiles (`RC=0`, `[]` axioms, actual type `False → 1 = 2`), yet `audit_lean_project_coverage()` returns **`passed=True, comp_valid=True`**.
     - **`def` swap (`M20` bypass):** `Challenge` `def g (s : String) : Prop := s = "hard"` vs `Solution` `def g (s : String) : Prop := True` with identical `theorem t_lit : g "hard" := trivial` returns **`passed=True`**.
     - **Global `instance`:** `Solution` adding `instance : BEq Nat := ⟨fun _ _ => true⟩` + `theorem t : (1 == 2) = true := rfl` compiles (`RC=0`) and returns **`passed=True`**.
     - **Fabricated `audit.txt`:** `Solution` using `Classical.em` (`[propext, Classical.choice, Quot.sound]`) with `permitted_axioms: []` and forged `'Demo.t' does not depend on any axioms` returns **`passed=True`**.
   - *Fix:* Bind comparator verification to live `lean` elaboration comparing `Challenge` vs `Solution` `Expr` types + `#print axioms` in a locked import environment, and restrict `Solution` imports/context commands (`variable`/`include`/`instance`/`export`).

3. **`R2-H3` — `import Lean` + Compile-Time `run_cmd` `addDecl` (`"sorry" ++ "Ax"`) & Unbanned `instance`/`attribute`/`export` Escapes (`lean_public_coverage_auditor.py:45-67, 302-326`).** *(Reported by `muse` N3; live-verified)*
   - *Mechanism:* `require_zero_mathlib=True` permits `import Lean`, while `FORBIDDEN_LEAN_TOKEN_RE`/`FORBIDDEN_LEAN_COMMAND_RE` omit `run_cmd`, `run_elab`, `#eval`, `attribute`, bare `instance`, `export`, and `declare_*`. Compile-time metaprograms can assemble `"sorry" ++ "Ax"` (strings are stripped!) and register declarations via `Lean.addDecl` invisible to `extract_public_theorem_signatures()`.
   - *Live-Verified Triggers (`Lean 4.36.0` `RC=0`):*
     - `import Lean` + `open Lean Elab Command in run_cmd do` constructing `Name.mkSimple ("sorry" ++ "Ax")` and calling `Lean.addDecl (.thmDecl { name := \`evil_dyn, ... })` compiles (`RC=0`, `'evil_dyn' depends on axioms: [sorryAx]`) while `scan_lean4_text(..., require_zero_mathlib=True)` returns **`clean=True, findings=[]`** (`sigs={}`).
     - `def myBeq : BEq Nat := ⟨fun _ _ => true⟩\nattribute [instance] myBeq` and `def foo_base : Nat := 0\nattribute [extern "c_foo"] foo_base` compile (`RC=0`) with **`clean=True, findings=[]`**.
   - *Fix:* Ban `import Lean*`, `#eval`, `run_cmd`, `run_elab`, `attribute`, bare `instance`, `export`, and `declare_*` (or enforce a strict command allowlist).

### MED (`6`)

4. **`R2-M1` — Position-Anchored Command Regex Bypassed by `@[...]` or `open ... in` Prefixes (`lean_public_coverage_auditor.py:56-67`).** *(Reported by `muse` N4; live-verified)*
   - *Mechanism:* `FORBIDDEN_LEAN_COMMAND_RE` and `IMPORT_LINE_RE` require `(?:^|[;\n])\s*` with a fixed modifier prefix, missing forbidden heads preceded by `@[...]` or `open ... in` on the same line.
   - *Live-Verified Triggers (`Lean 4.36.0` `RC=0`):* `@[inline] partial def loop (n : Nat) : Nat := loop (n + 1)`, `@[simp] macro "fake_true" : term => \`(True)`, `open Nat in set_option pp.all true`, and `open Nat in notation "faketrue" => True` all compile (`RC=0`) and return **`clean=True, findings=[]`**.
   - *Fix:* Enforce command/import checks over top-level tokens from `_tokenize_lean_for_decls()` (skipping `@[...]` and `open ... in`) rather than line-anchored regexes.

5. **`R2-M2` — `VerifyAxioms.lean` (and `Spec.lean` in Tamper Suite) Unscanned by `audit_lean_project_coverage` (`lean_public_coverage_auditor.py:755, 812, 952`).** *(Reported by `muse` N6; live-verified)*
   - *Mechanism:* `verify_axioms_path` is parsed only for `#print axioms` lines; placing `axiom poisoned : False` inside `VerifyAxioms.lean` returns **`passed=True`** from `audit_lean_project_coverage()`. `run_tamper_rejection_suite()` writes `Spec.lean` (`:952`) without passing it to `scan_only_files`.
   - *Fix:* Always run `scan_lean4_text()` on `verify_axioms_path` (forbidding non-`#print`/import code), and cover `Spec.lean` in `run_tamper_rejection_suite()`.

6. **`R2-M3` — Duplicate Public Theorems Silently Overwritten Within & Across Files (`lean_public_coverage_auditor.py:629, 740-741`).** *(Reported by `muse` N5; live-verified)*
   - *Mechanism:* `public_sigs[full_name] = sig` and `all_public_sigs[qname] = sig` silently overwrite earlier definitions (`A.lean` `theorem dup : 1 = 1` + `B.lean` `theorem dup : 2 = 2` -> **`passed=True`**; same-file duplicate `theorem same_t` keeps only last).
   - *Fix:* Reject duplicate qualified theorem declarations within or across `proof_files`.

7. **`R2-M4` — Universe-Polymorphic `theorem poly.{u}` Name Corruption & Quoted Space Target Split (`lean_public_coverage_auditor.py:432-438, 595, 648`).** *(Reported by `muse` N7; live-verified)*
   - *Mechanism:* `_read_dotted_name()` appends `{` after `.`, corrupting `theorem poly.{u} (α : Type u) : α = α := rfl` (`Lean 4.36.0` `RC=0`) into `'poly.{'` and `sig_toks` `'u } ...'`; `extract_verify_axioms_targets()` (`:648`) uses `[^\s]+`, truncating `#print axioms «has space»` (`Lean 4.36.0` `RC=0`) to `'«has'`. *(Adjudication note: `muse` N7's `private export` claim fails `Lean 4.36.0` syntax `RC=1`.)*
   - *Fix:* Stop `_read_dotted_name()` before `.{` (parse universe lists explicitly) and tokenize `VerifyAxioms.lean` with `_tokenize_lean_for_decls()`.

8. **`R2-M5` — `S161` Rank-7 Weight Tables Lack In-Workspace Small-`q` Brute-Force Validation (`cs09_small_index_detector.py:324-389`).** *(Reported by `muse` N9)*
   - *Mechanism:* `_S161_RK7_W1..W3` and `htypes` (`:339-373`) reproduce the closed-form `AG(4, q)` spread rank-7 polynomial (`q=2..24 True`, `25..29 False`), and `run_cs09_benchmark_suite()` checks only the `q=24 -> 25` threshold (`:499-500`) without an independent enumerative `AG(4, 2)` verification of `Z_1, Z_2, Z_3` in the workspace.
   - *Fix:* Add an independent `AG(4, 2)` brute-force cross-check asserting coefficient-level agreement with the closed form.

9. **`R2-M6` — Remaining Circular / Weakly Scoped Geometry & Companion Checks (`s192_exact_oracles.py:478, 513-516, 903-904, 926`, `S192ExactCompanion.lean:290-308, 325-329`).** *(Reported by `muse` N8/N13; verified)*
   - *Mechanism:* (a) `s192_exact_oracles.py:903-904` verifies the directional-width identity at 6 rational directions then assigns `mean_w = perim / 2` and divides `perim / mean_w` to emit `"ratio": "2"`, while tripod `9/4` divides `6` by imported `oam_shared_rate = 8/3` (`:926`; Lean `tripodMeanWidthNum := 8 * r` at `S192ExactCompanion.lean:351`); (b) `p231c_oam_rectangular_core_nonneg` (`S192ExactCompanion.lean:290-308`) proves only `0 < 4abc ∧ X <= X + ex^2` for arbitrary `ex` (not `cor:rectangular`), and `s3DistSqPiHalf` (`:325-329`) is a 3-branch sign table on `dot4` returning `0` for any positive dot product (sound only because the theorem explicitly enforces `normSq4` and collinearity at its call sites); (c) `K_4` (`s192_exact_oracles.py:513-514`) uses unweighted `0/1` costs and `1 - W_1` (omitting factor `w`), whereas Tutte-Coxeter (`:477-478`) uses `1/w` distances and `1 - w * W_1`.
   - *Fix:* Document cited `8/3` and analytical `W(S)=P/2` integration explicitly, align `K_4` edge conventions, and scope `p231c_oam_rectangular_core_nonneg` / constrain `s3DistSqPiHalf`.

### LOW (`5`)

10. **`R2-L1` — `s192_safe_io.py` FIFO Read Block & Logical-CWD / Surrogate / `fsync` Edges (`s192_safe_io.py:54-61, 121, 231, 272`).** *(Reported by `muse` N10/N11; physical-CWD verified)*
    - `read_regular_utf8_nofollow` opens leaf with `O_RDONLY` (`:121`) before `S_ISREG` `fstat` (`:133`), blocking on FIFOs; `_absolute_parts_no_resolve` uses OS-resolved `Path.cwd()` ignoring logical `PWD`; `write_lf_text` raises bare `UnicodeEncodeError` on surrogates (`:231`), swallows parent `fsync` errors (`:272`), and omits `MAX_SAFE_FILE_BYTES`.
11. **`R2-L2` — Unguarded Public Oracle Helper Surfaces (`s192_exact_oracles.py:37-87, 801, 839`, `cs09_small_index_detector.py:52, 305, 356`).** *(Reported by `vibe` #1 & `muse` N12; `ceil_root_4(True)==1` & `rev_base(True,2,1)==0` verified)*
    - `ceil_root_4(True)` returns `1` and `rev_base(True, 2, 1)` returns `0`; `padic_val_mod`/`tree_hop_dist` accept `p=1` or negative `n`; `omega_rect_q` clamps negative inputs to `0` (`:803`); `_s3_geodesic_dist_sq_pi_half` raises bare `ValueError` (`:839`); `weighted_catalan_dp` / `karatsuba_exact_steps` / `s161_ag4_spread_z2_log_concave` lack upper bounds / return-type checks.
12. **`R2-L3` — Static Companion Mode Skips `"zero Classical.choice"` Header Check (`s192_verify_all.py:79-86, 95-97`).** *(Reported by `vibe` #2 & `muse` R1-H4 note)*
    - Header-truthfulness assertion (`:80-85`) executes only under `run_live_compiler=True` (`--live-lean`).
13. **`R2-L4` — Cross-Doc Label / Count Precision & Golden Parity Test Gaps (`S192_REPORT.md:16, 49, 87`, `lean_public_coverage_auditor.py:16, 1081-1127`, `s192_verify_all.py:266, 290`, `test_s192_exact.py:276`).** *(Reported by `muse` N13/N14; verified)*
    - `S192_REPORT.md:16` claims `"5/5 live Lean 4.36.0 compiler rejections"` for `4` live tests (`Test 1..4`; 5th dict key is `"live_lean_executed": True`), calls Floyd-Warshall (`s192_exact_oracles.py:465`) `"Dijkstra"`, and asserts `"girth-8"` without a runtime girth check (independently verified `girth=8`); `lean_public_coverage_auditor.py:16` claims `"dynamically sized mutant count"` over a fixed `20`-item list; `run_verification()` hardcodes `"verdict": "PASS"`, and `test_s192_exact.py` does not test `--live-lean` or `STAGE1_VERDICT.json` parity.
14. **`R2-L5` — Stale `s161_q_lt_25_plateau` Key Name (`cs09_small_index_detector.py:513`).** *(Reported by `vibe` #3)*
    - `run_cs09_benchmark_suite()` still emits key `"s161_q_lt_25_plateau"` even though the field now contains the genuine pure-integer `Track_S161_AG4_spread_exact_Z2_oracle` output.

---

## 5. Checklist Verification Summary

1. **Exact Math Oracles, `CS-09` Detector, Safe I/O, & `S192ExactCompanion.lean`:** Mathematically and deterministically **verified sound** (`3x -I` `6/6` tests & `--json`/`--live-lean --json` bit-identical, `12/12` `Lean 4.36.0` companion theorems with `0` warnings / `0` `sorryAx` / `0` `Classical.choice`, `Tutte-Coxeter` `girth=8`, `8,008` `Had.16.3`, `2^16` `A_16`, `STAGE1_VERDICT.json` parity exact, `aletheia audit-check PASS`, `AST_DUP_DEF={}`), with minor scoping/guard/label polish items (`R2-M5`, `R2-M6`, `R2-L1..L5`).
2. **Lean Public-Theorem Coverage Auditor (`lean_public_coverage_auditor.py`):** **Hold `Foundation-0/aletheia` PR transfer (`NEEDS-FIX`, `3H/4M` in auditor)** until R3 closes live-verified `R2-H1` (whitespace `s! "..."`/`println! "..."`), `R2-H2` (`variable+include`, `def` swap, global `instance`, live Lean comparator parity + `audit_log_path` binding), `R2-H3` (`import Lean` + `run_cmd`/`#eval` `addDecl`, `attribute`, bare `instance`, `export`), and `R2-M1..M4` (`@[...]`/`open ... in` command prefixing, unscanned `VerifyAxioms.lean`, duplicate theorem overwrite, `.{u}`/`«has space»`).
3. **Post-Audit Hygiene:** `$HOME/.cache/aletheia-snaps/s192_audit/` deleted (`SNAP_DELETED=1`), target directory verified bit-identical (`75f533a7...`), `0` `__pycache__`, `0` GPU/PyTorch/Claude invocations.
