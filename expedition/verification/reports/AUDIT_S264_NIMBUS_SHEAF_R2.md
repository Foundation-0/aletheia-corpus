# Blinded External Re-Audit Report — Track S264 (`NimbusSheaf`, Round 2)

- **Target:** `track-s264-nimbus-sheaf-lean/` (`NimbusSheaf` Pure-`Init` Lean `4.36.0` Exact Rational Theorem Library)
- **Audit Round:** `R2` (Independent Blinded External Re-Audit, `SOP-11` / `H4` Non-Claude, strictly CPU-only / `0` GPU / `0` model weights)
- **Prior R1 Baseline:** `NEEDS-FIX` (`P0: 0 | P1: 1 | P2: 6`) at `verification/reports/AUDIT_S264_NIMBUS_SHEAF_R1.md` (`sha256:741be5336baa0a940516618d690582dc7453e3cbc5f9701db9d80a6716a6275a`)
- **Timestamp (UTC):** `2026-12-02T23:47:47Z`
- **Auditor Harness / Model:** `vibe` / `mistral-large-4-0`
  - **Preflight Guard:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 ... --dry-run` (`route=PASS`, `h4=PASS`).
  - **Initial Wrapper Run Note:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --timeout 480 --scope pure-lean` read all `14/14` files in `4` parallel turns (`40` events, `523,970` B) and hit `rc=3` (`Stopped: deadline` at `481.3s`, `homing=ORBITING`) because `ext_worker_run.py` omits `--thinking low` / `--enabled-tools read_file`.
  - **Completed Blinded R2 Run:** Invoked with exact profile RO flags `PYTHONDONTWRITEBYTECODE=1 timeout 390 vibe --workdir $HOME/.cache/aletheia-snaps/s264_r2_audit/r2/snap --trust --auto-approve --output json --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360 --prompt-file $HOME/.cache/aletheia-snaps/s264_r2_audit/r2/prompt.md --model mistral-large-4-0`; **`rc=0`**, `73.5s` event span (`1796255146348..1796255219800` ms), `homing=CONVERGING p_fail=0.15 score=+0.71 (0.3ms)`, `39` JSON events (`26` `file_system.read_file` calls covering `14/14` files completely across `4` parallel batches, `0` bash/write/todo calls, `6` assistant turns); `prompt_sha256=caffb086fbfc6b133af56849ae241e0d5b0aaeea6f13d842cbadf928496ad685` (`51` lines / `7,005` B, `0` model/vendor/tier/CLI/host-user strings), `raw_log_bytes=482407`, `raw_log_sha256=90f91bdea9224c024dd9ea4003165350734aff772108391dbec1a625c692bf06`; extracted critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_S264_NIMBUS_SHEAF_R2.md` (`49` lines / `4,746` B, `sha256=1f3b5a9a37ac5c4765aad273c6cbd43f295349dbf474e04ed21dffb423f9c31f`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`); isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s264_r2_audit/r2/snap` `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`.
- **Audit Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 0` — blinded external R2 returned **`PASS` (`P0: 0 | P1: 0 | P2: 0`)** verifying **ALL `7/7` R1 findings (`P1-1` + `P2-1..6`) `CLOSED`** with zero new regressions. Router deterministic cross-check independently confirmed exact 14/14 source-vs-snapshot SHA-256 parity, live `/tmp` Lean `4.36.0` `435/435` 1-to-1 `VerifyAxioms.lean` (`<= [propext, Quot.sound]`, `0` forbidden), `742/742` full-env `Lean.collectAxioms`, `18/18` live kernel milestone pins, `3x -I` bit-identical parity (`31/31` R5 controls), isolated `/tmp` standalone PASS (`0` internal IDs), and `aletheia audit-check` `PASS` (`0` findings).)

---

## 1. Audited Snapshot SHA-256 Manifest (`14` Files, `8,573` Lines, `401,574` B, `0` `.lake` / `__pycache__` / ELF / Symlinks / CRLF)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `LICENSE` | 202 | 11,355 | `b22b5f4a47e686b0a8cc77d5053854f5e8b53d0c303505df7afd07d845d27bc6` |
| `README.md` | 92 | 5,745 | `a8246c1e8b0657361f8b5edcbcabb06404cb44e5fb7e5c307b06a177514bf37d` |
| `STAGE1_REPORT.md` | 52 | 3,464 | `bfa2617d78814744af65b81e3626e3d1c17e5736c6c1c4a365c1b048bbaf4554` |
| `STAGE1_VERDICT.json` | 175 | 7,510 | `63828b19b0d7673dcc8e9ea3c2a090eae0996ecdbaafb92778da1d8626bd970d` |
| `lean/NimbusSheaf.lean` | 25 | 1,292 | `d3847374f2b77bd10e4359a86d4c1530e08405e72a0ed11ded5765fd7d26c529` |
| `lean/NimbusSheaf/CellularSheafNormality.lean` | 898 | 45,676 | `1e34e919d1cd85f0978c3743cb01c3e1515365f807fc94ee2716b5eca42eee87` |
| `lean/NimbusSheaf/NimbusVietaCollapse.lean` | 1,124 | 55,042 | `488fce826956e005bc13bc94a2d7c50cd9f85c74added701b90ed975cd95932f` |
| `lean/NimbusSheaf/RatQ.lean` | 1,965 | 84,200 | `e71bf0179b5183f2bd9e4c4fdc4857b4bba459dabcdc2ef1928f8c0fb12349c4` |
| `lean/NimbusSheaf/StepanovWeilToy.lean` | 758 | 37,986 | `82e7b94b6a0b8e2df43851f3b480869398e4645770ca5788c034b53940a18aec` |
| `lean/VerifyAxioms.lean` | 455 | 19,468 | `88c8d07278e40000d9bb88de72c6562ae351ea7181e2d4686ebeb076dbb9883f` |
| `lean/lake-manifest.json` | 6 | 143 | `42b0a909b392a8e5c449cbfd3f9f014805a0821dedf23d99604c946c5aac204` |
| `lean/lakefile.toml` | 9 | 209 | `b5b8ca93230210aa1f557f0352b8afc6ca7091990a9f2f674a1c82dddf289b80` |
| `lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_nimbus_sheaf.py` | 2,811 | 129,459 | `2440ca8b061c74f3256e7f7f464ff950b43d4e53c3c52ab6ea6193dd98f48a7f` |
| **Source vs. Snapshot Parity** | 14 | — | `SRC_SNAP_EXACT_MATCH=True` (`14/14` exact byte parity) |

- **Parent Expedition Anchors (Verified Untouched & Exact SHA-256 Match):**
  - `scratch/BRIEF_nimbus_sheaf_lean.md`: `3e572457ca3a90155e35120fd06bb3b7ffe52d78d9877ea9461e840269d490b6`
  - `scratch/PORTALS_364_366_RH_FORMAL_0212.md`: `a2d762ef549fc54f110b2b341964a227887ac97e46d86be853c90affd3b1955d`
  - `scratch/PORTALS_367_372_HILBNET_TECH.md`: `14522d978aa36ed317c0f5e111d099f19affff0ff9e2ce5f0376c3574446bf44`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated Python Parity (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_nimbus_sheaf.py --check --test`):**
  - **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** stdout (`497` B, `sha256: e4f85c4566073e3cdc533efd1f54202b491fe96799fec7947a985b31437ce0ce`).
  - Reported summary: `anchor_mode="expedition"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `check_status="PASS"`, `overall_pass=true`, `payload_sha256="f91c45fa9ee57a68d086c42ed42908d272a7b1c0149348cb7af87e77a7902d66"`, `total_public_decls=435`, `total_theorems=300`, `r5_scientific_controls_passed=4`, `r5_negative_tamper_controls_passed=27`, `r5_total_controls_passed=31`.
- **Live `/tmp` Lean `4.36.0` Kernel & AST Verification:**
  - Direct isolated `/tmp` `lake build` (`leanprover/lean4:v4.36.0`): `RC=0` (`12` jobs, `0` warnings, `packages=[]`).
  - Direct isolated `/tmp` `lake env lean VerifyAxioms.lean`: `RC=0`, `435` output lines (`<= [propext, Quot.sound]`: `61` zero-axiom, `6` `propext`-only, `2` `Quot.sound`-only, `366` `[propext, Quot.sound]`, `0` forbidden). Directly confirmed `NimbusSheaf.RatQ.lift₂`, `NimbusSheaf.RatQ.indOn₂`, and `NimbusSheaf.RatQ.indOn₃` print `does not depend on any axioms`.
  - Full-environment `Lean.collectAxioms`: `742/742` constants audited (`0` forbidden, `0` unaudited public declarations).
  - Live kernel-pinned milestone signatures: `18/18` passed.
  - `audit_python_ast_source` (`ast.walk`): `ast_nodes_audited=19719`, `ast_clean=True` (`0` float literals, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`).
  - `audit_tree_hygiene`: `source_files_scanned=12` (`crlf_count=0`, `elf_count=0`, `symlink_count=0`, `pycache_or_lake_count=0`, `banned_ext_count=0`).
- **Isolated `/tmp` Standalone Copy (`STAGE1_VERDICT.json` & `STAGE1_REPORT.md` stripped pre-generation; no `scratch/` parent):**
  - `--standalone --generate` -> **`RC=0`** (`anchor_mode="standalone"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `overall_pass=true`, `payload_sha256="e673207099baf200eac699063f416e8e7d531a9b5ebed818579cf5e629552eef"`, `total_public_decls=435`, `total_theorems=300`).
  - `--standalone --check --test` -> **`RC=0`** (same `payload_sha256="e673207099baf200eac699063f416e8e7d531a9b5ebed818579cf5e629552eef"`, `4/4` sci + `27/27` neg = `31/31` R5).
  - Auto-detect `--check --test` -> **`RC=0`** (`anchor_mode="standalone"`, same `payload_sha256`, `31/31` R5).
  - `--require-expedition-anchors --check` -> **`RC=2`** (`VERIFIER_FAIL PREREG_ANCHOR_MISSING`).
  - `--static-lean --check` -> **`RC=1`** (`overall_pass=false`, `check_status="FAIL_STATIC_ONLY"`).
  - `--static-lean --test` -> **`RC=1`** (`overall_pass=false`, `r5_total_controls_passed=31`).
  - `--static-lean --generate` -> **`RC=2`** (`VERIFIER_FAIL GENERATE_REQUIRES_LIVE_LEAN`).
  - `aletheia audit-check` on `/tmp` standalone copy (`--scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --safety-scan --include-host-hygiene`) -> **`PASS`** (`14` files, `6` Lean, `r4=1/1`, `0` findings).
  - Full-tree `rg -ni` scan across all `14` standalone files (incl. `verify_nimbus_sheaf.py` & generated standalone `STAGE1_*`) -> `0` internal-ID hits (`track-s264`, `S264`, `EXP-*`, `SOP-*`, `CS-*`, `PORTALS_*`, `BRIEF_nimbus`); `0` `.lake` / `__pycache__`.
- **Expedition Target `aletheia audit-check` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s264-nimbus-sheaf-lean --scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --strict-ancestors --safety-scan --include-host-hygiene`):**
  - **`PASS`** (`passed=True`, `files_scanned=14`, `py_files_scanned=1`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `lean_files_checked=6`, `lean_findings_count=0`, `lean_notices_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`).

---

## 3. R1 Findings Closure Verification Matrix (`7/7` CLOSED)

| R1 ID | Severity | Verification Status | Verified File:Lines & Evidence (External R2 + Router Cross-Check) |
| :--- | :---: | :---: | :--- |
| **P1-1** | `P1` | **CLOSED** | `verify_nimbus_sheaf.py:877-895, 949-962, 1123-1124` widens Lean identifiers to Unicode classes (`_LEAN_ID_START`, `_LEAN_ID_CONT` incl. subscripts/superscripts, `_LEAN_ID`, `_LEAN_QUAL_ID`) across `DECL_HEAD_RE`, `PRIVATE_DECL_RE`, `NS_RE`, `END_RE`, `PRINT_AX_RE`, `zero_ax_re`, and `dep_ax_re`, plus fail-closed `LEAN_INDENTED_DECL` / `LEAN_UNPARSED_DECL` guards (`:949-957`). `lean/VerifyAxioms.lean:61, 64, 65` includes `#print axioms` for `NimbusSheaf.RatQ.lift₂`, `indOn₂`, and `indOn₃`; all docs/verdicts align at `435/300` (`RatQ` `271/187`), live `VerifyAxioms.lean` verifies `435/435` (`0` forbidden), and R5 `T27` (`verify_nimbus_sheaf.py:2676-2722`) exercises Unicode decl capture, incomplete output rejection, `LEAN_INDENTED_DECL`, and `LEAN_UNPARSED_DECL`. |
| **P2-1** | `P2` | **CLOSED** | `verify_nimbus_sheaf.py:413-441` (`_open_dir_chain`) performs `old_dfd = dfd; dfd = nxt; os.close(old_dfd)` (`:431-433`) and guards `os.close(dfd)` inside `except Exception` with `try/except OSError` (`:436-440`). `safe_read_bytes` (`:444-492`) enforces `O_DIRECTORY|O_NOFOLLOW`, `O_RDONLY|O_NOFOLLOW|O_NONBLOCK`, and pre/post `fstat` dev/ino/size parity (`FSTAT_TOCTOU`). `safe_write_lf_utf8` (`:503-552`) enforces `O_CREAT|O_EXCL|O_NOFOLLOW`, `fsync(fd)` + swap-before-close (`fd_to_close`), `os.replace`, and `fsync(dfd)`. |
| **P2-2** | `P2` | **CLOSED** | `verify_nimbus_sheaf.py:22` and `main()` (`:2737-2807`) align: `--static-lean --check` returns `1` (`FAIL_STATIC_ONLY`, `:2792-2795`), `--static-lean --test` returns `1` (`overall_pass=false`, `:2804`), `--static-lean --generate` fails closed with `2` (`GENERATE_REQUIRES_LIVE_LEAN`, `:2786`), and `0` is returned only when `verdict["overall_pass"] is True`. |
| **P2-3** | `P2` | **CLOSED** | `verify_nimbus_sheaf.py:1687-1706` (`BANNED_CALL_NAMES`) adds `"getattr"`, `"setattr"`, and `"delattr"`, rejected at `ast.Name` (`:1837-1838`) alongside folded-const `ast.Call` (`:1857-1865`). R5 `T20` (`:2599-2610`) exercises folded `getattr`, dynamic-name `getattr`, `setattr`, `delattr`, and aliased `[getattr][0]`. |
| **P2-4** | `P2` | **CLOSED** | `lean/NimbusSheaf/StepanovWeilToy.lean:585-593` adds an explicit `eps = 0` zero-defect boundary docstring on `power_tower_on_line_stable` contrasting `power_tower_amplification_threshold` (`eps > 0`, `q > 1`). |
| **P2-5** | `P2` | **CLOSED** | `verify_nimbus_sheaf.py:50-56` replaces plaintext anchor filenames in `EXPECTED_PARENT_ANCHOR_SPEC` with filename SHA-256 keys mapped to content SHA-256 digests (`verify_anchors` hashes filenames at `:1959-1961`), splits `STANDALONE_FORBIDDEN_NEEDLES` (`:321-334`), and runs `scan_standalone_no_internal_ids` (`:2007-2031`) across the entire standalone tree (`0` hits across all `14` files in `/tmp` standalone test, verified with R5 `T25` `:2660-2670`). |
| **P2-6** | `P2` | **CLOSED** | `lean/NimbusSheaf/StepanovWeilToy.lean:732-735` removes the stale `G = diag(2, 1)` draft question and accurately documents `B = [[1, 1], [1, -1]]`, `G = B^T B = diag(2, 2)`, and Kronecker power-tower determinants `[4, 48, 448]`. |

---

## 4. R2 New / Remaining Findings (`P0: 0 | P1: 0 | P2: 0`)

- **`[P0]` Critical:** None.
- **`[P1]` Significant:** None.
- **`[P2]` Minor:** None.

*(Non-defect observation cross-checked by router: external R2 noted that `STAGE1_VERDICT.json` on disk in the expedition workspace records `"track": "track-s264-nimbus-sheaf-lean"` and parent anchor names; in standalone mode, `verify_nimbus_sheaf.py:2099` sets `"track": None`, `:1942` empties `parent_anchors_sha256`, and regenerating via `--standalone --generate` emits zero internal IDs in `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`, independently verified in `/tmp` with `0` grep hits across all `14/14` standalone files.)*

---

## 5. Module-by-Module Cross-Check & Readiness Summary

| Component | Scope / Counts | R2 Verification Status |
| :--- | :--- | :--- |
| `lean/NimbusSheaf/RatQ.lean` | `271` decls / `187` thms (`lift₂`, `indOn₂`, `indOn₃` included) | **PASS** — Constructive `Quot PreRat.eqv`, guarded `inv 0 = 0`, constructive Bernoulli & Archimedean, `<= [propext, Quot.sound]`. |
| `lean/NimbusSheaf/NimbusVietaCollapse.lean` | `63` decls / `44` thms | **PASS** — Duplicate-free `chooseMasks`, general `vieta_collapse_general`, Newton `e1..e3`, `curved_simplex_not_affine`, exact witnesses `1`, `7/3`, `1/3`, `1/27`. |
| `lean/NimbusSheaf/CellularSheafNormality.lean` | `60` decls / `42` thms | **PASS** — Symmetric sheaf Laplacian PSD + zero commutator/Henrici/skew, Jordan shear `32`, chain `[1, 4, 16, 0]`, `C_3` `968/125`, `C_4` `8`. |
| `lean/NimbusSheaf/StepanovWeilToy.lean` | `41` decls / `27` thms | **PASS** — Strictly finite `RatQ` algebraic scope (`0` RH overclaim), Kronecker `[4, 48, 448]`, `k*=49`, sig `(1,2)` `-7`/`-7/3`, sig `(2,2)` `-1`/`-13`/`-13`; `P2-4` & `P2-6` closed. |
| `lean/VerifyAxioms.lean` + `lake*` | `435` `#print axioms` (`packages=[]`, Lean `4.36.0`) | **PASS** — Exact 1-to-1 bijection (`435/435`), `742/742` full-env `Lean.collectAxioms`, `18/18` milestone pins, `0` forbidden axioms, `0` build warnings. |
| `verify_nimbus_sheaf.py` + `STAGE1_*` + `README`/`LICENSE` | `2,811L` verifier + `4` sci + `27` neg (`31/31` R5) | **PASS** — `3x -I` bit-identical PASS (`0/0/0`), `/tmp` standalone PASS (`0` internal IDs), `audit-check` PASS (`0` findings); `P1-1` + `P2-1,2,3,5` closed. |

**Final R2 Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 0`) — All `7/7` R1 findings (`P1-1`, `P2-1..6`) verified closed, zero new regressions, clean-room Pure-`Init` Lean `4.36.0` (`435/435` decls / `300` theorems) and standalone distribution verified ready.
