# Blinded External Re-Audit Report — Track S265 (`ISPPureInit`, Round 2)

- **Target:** `track-s265-isp-pure-init/` (`ISPPureInit` Pure-`Init` Lean `4.36.0` Constructive Invariant Subspace & Non-Normal Shift Theory Library)
- **Audit Round:** `R2` (Independent Blinded External Re-Audit, `SOP-11` / `H4` Non-Claude, strictly CPU-only / `0` GPU / `0` model weights / `0` pushes)
- **Prior R1 Baseline:** `NEEDS-FIX` (`P0: 0 | P1: 1 | P2: 6`) at `verification/reports/AUDIT_S265_ISP_PURE_INIT_R1.md` (`sha256:3e985a416e44be8cd64cd09ba982ce43b57659992a54f1a6bc1e2246ec8971d4`)
- **Timestamp (UTC):** `2026-12-03T00:31:43Z`
- **Auditor Harness / Model:** `muse` / `muse-wonder-full-1.0`
  - **Preflight Guard:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --prompt $HOME/.cache/aletheia-snaps/s265_r2_audit/prompt.md --log $HOME/.cache/aletheia-snaps/s265_r2_audit/muse_r2.log --cwd $HOME/.cache/aletheia-snaps/s265_r2_audit/snap --timeout 900 --scope pure-lean --dry-run` (`route=PASS`, `h4=PASS`).
  - **Blinded R2 Run:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --prompt $HOME/.cache/aletheia-snaps/s265_r2_audit/prompt.md --log $HOME/.cache/aletheia-snaps/s265_r2_audit/muse_r2.log --cwd $HOME/.cache/aletheia-snaps/s265_r2_audit/snap --timeout 900 --scope pure-lean` (`ext_worker_run.py` invokes `muse exec --json --disable-approval --trust-workspace --workspace <snap> --prompt-file <prompt> --model muse-wonder-full-1.0`); **`rc=0`**, `elapsed=403.8s`, `homing=CONVERGING p_fail=0.13 score=+0.73 (0.2ms)`, `11` model calls (`completed_calls=11, failed_calls=0, cancelled_calls=0, children_included=false`, `100%` `muse-wonder-full-1.0`), `1,867,240` input tokens (`1,642,364` cached), `24,861` output tokens (`16,166` reasoning), `49` strictly read-only tool calls (`33 tool.read_file + 16 tool.search`, `0` shell/write/edit/web/workflow/subagent calls); `prompt_sha256=dc6a82707a6aaf2435e4da2454ccc54009cb2b06cd7d3ec9f690a0cccd6af179` (`60` lines / `8,583` B, `0` model/vendor/tier/CLI/host-user strings), `raw_log_bytes=1785504` (`1,140` lines, `raw_log_sha256=1655591e83722e097f6eb91c1a84b3585634fb91b989cc2885d002e784ef4454`), extracted critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_S265_ISP_PURE_INIT_R2.md` (raw `13,084` B `sha256=aeb09172e34ed8f18ef64afc0f04f249538717d31d56529af52f8e45aea1d3ae`, sanitized `39` lines / `9,311` B `sha256=bbeb90dc609c015976736b9b2a0f4f1df96fb7dca474a3ae8fa6fa54f8137c11`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` `leak_count=0`); isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s265_r2_audit/snap` (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, deleted cleanly + `rmdir` after verdict).
- **Audit Verdict:** **`NEEDS-FIX`** (**`P0: 0 | P1: 0 | P2: 1`** — blinded external R2 verified **ALL `7/7` R1 findings (`P1-1` + `P2-1..6`) `CLOSED`**, zero `P0`/`P1` defects, zero mathematical unsoundness/vacuity/tautologies/forbidden axioms/Law-4 scope overclaims, and all deterministic Lean `4.36.0`, `3x -I`, standalone `/tmp`, and `aletheia audit-check` gates `PASS`; the sole remaining item `P2-1` is a stale R5 count comment/docstring (`26 negative = 30 total` at `verify_isp_pure_init.py:2644,2673` vs `31` total / `27` negative at `:36,3113`).)

---

## 1. Audited Snapshot SHA-256 Manifest (`14` Files, `9,860` Lines, `436,997` B, `0` `.lake` / `__pycache__` / ELF / Symlinks / CRLF)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `LICENSE` | 201 | 11,354 | `3f7cd8c160d5302eb976f24e39d558864faeaebda1a788c895e6003d3d58be9c` |
| `README.md` | 41 | 4,237 | `4db2fe29eae3d91063f03ba85b19fa56ef15db09380d5442a4e39cef95320caf` |
| `STAGE1_REPORT.md` | 52 | 3,674 | `015d3187b91fc78e34a13386dc694be6084ad67d91d4a6b1551bca926d9b91de` |
| `STAGE1_VERDICT.json` | 172 | 7,848 | `3bf51bd4ae218b5489ca4fcf9c03243e631040daaefcaa7c87eb56fc62de2220` |
| `lean/ISPPureInit.lean` | 33 | 1,796 | `f917c7383e1ea84217c709490b005580595c26b9b6dfc28df7e82c0327ba145a` |
| `lean/ISPPureInit/CyclicKrylovObstruction.lean` | 1,998 | 91,978 | `b3c03b106749cebe82df10680d3849de201e9549c1fc008e67eb88f278022298` |
| `lean/ISPPureInit/InvariantSubspaceLattice.lean` | 960 | 39,292 | `9ec85ebff2c5885508cdc5e9ff9c210ee33eb54c366cd992f9cea8d025241f78` |
| `lean/ISPPureInit/RatQ.lean` | 1,655 | 67,098 | `d2d6877047779c79530c7403ab5b52ee9b7a40566c646a9e974c1b56fe11822e` |
| `lean/ISPPureInit/ShiftSequenceOperator.lean` | 970 | 36,720 | `cb14d917248b3a85d19f17771fef6131ffd2cee9676a8ea78c956e39a5becd45` |
| `lean/VerifyAxioms.lean` | 562 | 23,893 | `c96655f07b75685b215fee1611f2562b7467b8e4caf798c87a93f4674dfa3815` |
| `lean/lake-manifest.json` | 6 | 143 | `b057ae09e2141c96dfb8db83207961b8881020bc327ea4838b9157f10903c963` |
| `lean/lakefile.toml` | 9 | 209 | `3fd5ab6c1a10047a70bac941438a7b618d0f3fc148e55f47ad18d9dd87c534a2` |
| `lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_isp_pure_init.py` | 3,200 | 148,730 | `3db1b201964131c98ccdc94e96f526b325b82c110e773a907f5d55440bc75ea9` |
| **Source vs. Snapshot Parity** | 14 | 436,997 | `SRC_SNAP_PARITY=True` (`14/14` exact byte parity) |

- **Parent Expedition Anchors (Verified Untouched & Exact SHA-256 Match):**
  - `scratch/BRIEF_isp_pure_init.md`: `3a0ac6d62ee0cc9fedcf157884ee7cccbd08665d77b62b93642fc8324dffe5e3`
  - `scratch/PORTALS_364_366_RH_FORMAL_0212.md`: `a2d762ef549fc54f110b2b341964a227887ac97e46d86be853c90affd3b1955d`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated Python Parity (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_isp_pure_init.py --check --test`):**
  - **PASS (`RCs=0/0/0`, `0` stderr)**, **BIT-IDENTICAL** stdout (`sha256: c338aef66ce9cbbb7119ef2e5513e3555c8bcef255ae96cc45b83421cb76c1d5`).
  - Summary matches `STAGE1_VERDICT.json`: `anchor_mode="expedition"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `check_status="PASS"`, `overall_pass=true`, `payload_sha256="b151e069be6debbeecb1efbfd36f0d633a90a48ef325b0627fd72454a216e054"`, `total_public_decls=542`, `total_theorems=376`, `r5_scientific_controls_passed=4`, `r5_negative_tamper_controls_passed=27`, `r5_total_controls_passed=31`.
- **Live `/tmp` Lean `4.36.0` Kernel, Full-Environment & AST Audit:**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - Direct isolated `/tmp` `lake build`: `RC=0` (`0` warnings, `stderr_len=0`, `packages=[]`).
  - Direct isolated `/tmp` `lake env lean VerifyAxioms.lean`: `RC=0`, `542` output lines, `stderr=''` (`<= [propext, Quot.sound]`: `58` zero-axiom, `11` `propext`-only, `7` `Quot.sound`-only, `466` `[propext, Quot.sound]`, `0` other/forbidden).
  - Independent full-environment `CoreM` / `Lean.collectAxioms` via `env.constants.fold` across all `ISPPureInit*` constants: `FULL_ENV_TOTAL=906 BAD=0` (`0` forbidden, `0` unaudited public decls, `0` unexpected non-compiler constants).
  - Live kernel-pinned milestone signatures (`MILESTONE_TYPE_PINS`): `31/31` passed.
  - Independent `ast.walk(ast.parse(verify_isp_pure_init.py))`: `nodes=21862` (`floats=0`, `divs=0`, `pows=0`, `asserts=0`).
  - Stray directory scan on target: `[]` (`0` `.lake` / `__pycache__` / `.git`).
- **Isolated `/tmp` Standalone Copy (`STAGE1_VERDICT.json` & `STAGE1_REPORT.md` removed before generation; no `scratch/` parent):**
  - `--standalone --generate --check --test`: **`RC=0`** (`anchor_mode="standalone"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `overall_pass=true`, `payload_sha256="dff440a706b5acccb48a8544e6be33db4c252cdccad090c1c851d8c282b95774"`, `decls=542`, `thms=376`, `pins=31`, `full_env=906`).
  - Auto-detect `--check --test` (no `--standalone` flag): **`RC=0`**.
  - `--require-expedition-anchors --check`: **`RC=2`** (`VERIFIER_FAIL PREREG_ANCHOR_MISSING`).
  - `--static-lean --check`: **`RC=1`**.
  - `--static-lean --test`: **`RC=1`**.
  - `--static-lean --generate`: **`RC=2`** (`VERIFIER_FAIL GENERATE_REQUIRES_LIVE_LEAN`).
  - Internal-ID scan across entire standalone tree: `0` hits in `README.md`, `LICENSE`, `lean/**`, and generated standalone `STAGE1_*`; only the `2` intentional internal-ID detector/test lines inside `verify_isp_pure_init.py` (`:2294` and `:3022`).
  - Standalone `aletheia audit-check`: **`RC=0` (`PASS`)**, `14` files, `6` Lean, `r4=1/1`, `0` findings.
- **Expedition Target `aletheia audit-check` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s265-isp-pure-init --scripts verify_isp_pure_init.py --lean-audit --allow-project-import ISPPureInit --strict-ancestors --safety-scan --include-host-hygiene`):**
  - **`PASS`** (`passed=True`, `files_scanned=14`, `py_files_scanned=1`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `lean_files_checked=6`, `lean_findings_count=0`, `lean_notices_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`, `non_regular_count=0`, `unreadable_count=0`).

---

## 3. R1 Findings Closure Verification Matrix (`7/7` CLOSED)

| R1 ID | Severity | Verification Status | Verified File:Lines & Evidence (External R2 + Router Cross-Check) |
| :--- | :---: | :---: | :--- |
| **P1-1** | `P1` | **CLOSED** | All `20` formerly `private` helper theorems promoted to public (`RatQ` `258/178`, `InvariantSubspaceLattice` `92/66`, `CyclicKrylovObstruction` `82/61`, `ShiftSequenceOperator` `110/71` -> `542/376`, `verify_isp_pure_init.py:106-114`) and matched 1-to-1 in `lean/VerifyAxioms.lean` (`542` `#print axioms` lines). `BANNED_LEAN_TOKENS` (`verify_isp_pure_init.py:869-925`) bans `private`, `protected`, `noncomputable`, `nonrec`, `lemma`, `example`, `class`, `section`, `universe`, `infix`, `prefix`, `postfix`, `macro_rules`, `initialize`, `constant`, `coinductive`, `scoped`, `local`, `partial`, `unsafe`, `opaque`, `axiom`, `attribute`, `macro`, `syntax`, `elab`, `deriving`, etc.; `INDENTED_DECL_RE` & `NON_LEADING_DECL_RE` (`:930-931,987-988`) reject indented/inline declarations; `parse_full_env_audit_output` (`:1247-1307`) enforces closed-world compiler-aux accounting (`FULL_ENV_UNEXPECTED_CONST`); and R5 `T27` (`:3089-3111`) tests both static (`LEAN_BANNED_PROTECTED`/`LEAN_BANNED_PRIVATE`) and package-level tamper rejection. |
| **P2-1** | `P2` | **CLOSED** | `_CHAR_ESC_RE` (`verify_isp_pure_init.py:686`) handles `\xHH`, `\uHHHH`, and `\u{H+}` character escapes (`:816-826`); `lean_strip_comments_and_strings` (`:689-866`) handles space-separated `s! "..."` (`:767-779`), `\{` escapes (`:719-722`), and `{{` struct-literal interpolation opening (`:723-730`), nested `/- -/`, raw strings, and guillemets; verified by expanded `T4` controls (`:2760-2781`). |
| **P2-2** | `P2` | **CLOSED** | `MILESTONE_TYPE_PINS` (`verify_isp_pure_init.py:235-411`) expanded from `26` to `31` live kernel-checked signature pins, adding `block_diagonal_reducing_iff` (`:295`), `noncyclic_2d_invariant_witness` (`:325`), `seqDot_rightShift_leftShift` (`:371`), `rightShift_isometry` (`:380`), and `leftShift_no_nonzero_eigenvalue` (`:407`), all `31/31` compiled cleanly in live Lean `4.36.0`. |
| **P2-3** | `P2` | **CLOSED** | Cross-block & shadowing `_check_block_dup_defs` (`verify_isp_pure_init.py:2014-2045`), import-alias pre-pass (`:2058-2070`), `ast.NamedExpr` and augmented `/=`/`**=` bans (`:2077-2091`), bare `open` & banned builtin checks (`:2093-2095`), live folded `hasattr` check (`:2115-2123`, replacing dead folded-`getattr`), strict 2-positional-`int` `Fraction` guard + `from_float`/`from_decimal` attr bans (`:2124-2148`), and `T18` coverage (`:2943-2978`). |
| **P2-4** | `P2` | **CLOSED** | Removed the dead `v_m` overwrite in `oracle_cyclic_krylov_obstruction` / kept single `v_m` in `oracle_invariant_subspace_lattice` (`verify_isp_pure_init.py:1609`) and removed unused `q_div` / `q_pow` helpers (`:444-459` retains only `q_from_int`, `q_frac`, `q_str`). |
| **P2-5** | `P2` | **CLOSED** | `lean/ISPPureInit/CyclicKrylovObstruction.lean:17-21` now states *"every `J_3`-invariant subspace (`U : Subspace 3`) admits no 5th subspace outside the 4 nested subspaces"* matching `jordan3_unichain_no_fifth_subspace` (`:1734`) and explicitly notes `jordan3_unichain_classification_fg` (`:1783`) as the finitely-generated corollary. |
| **P2-6** | `P2` | **CLOSED** | `FullEnvAudit.lean` (`verify_isp_pure_init.py:1382`) iterates `env.constants.fold` rather than `env.constants.map₁.toList`, with fail-closed checks on forbidden axioms, count mismatch, unaudited public decls, and unexpected non-compiler constants (`:1284-1301`). |

---

## 4. R2 New / Remaining Findings (`P0: 0 | P1: 0 | P2: 1`)

### `P0` — Critical / Unsound

**None.** Blinded external R2 and router cross-checks re-verified quotient/guard soundness (`RatQ.inv`, `PreSeqQ`), bilateral inverses in `block_triangular_reduction_iff` & `block_diagonal_reducing_iff`, full quantification (`U : Subspace 2`, `U : Subspace 3`), finite-support descent (`rightShift_no_eigenvalue`, `weightedShift_no_eigenvalue`, `leftShift_no_nonzero_eigenvalue`), `0` `Float`/`Classical.choice`/`sorry`/`native_decide`/`axiom`, `packages = []`, and strict Law-4 finite/`c_00(Q)` scope.

### `P1` — Major / Blocking

**None.**

### `P2` — Minor / Documentation & Parity Nit

#### `P2-1` — Stale R5 control count (`26 negative = 30 total`) in `verify_isp_pure_init.py` section header & docstring
- **Source:** Blinded external R2 finding `P2-1`; directly verified by router (`read_file` on `verify_isp_pure_init.py:1-55` & `:2640-2690`).
- **Locations:**
  - `verify_isp_pure_init.py:2644` (`# R5 Scientific & Negative/Tamper Control Suite (4 Scientific + 26 Negative = 30)`)
  - `verify_isp_pure_init.py:2673` (`"""Execute 4 scientific controls and 26 negative/tamper controls (30 total)."""`)
- **Evidence & Root Cause:** When R1 remediation added negative tamper control `T27` (`:3089-3111`), the module header (`:36`, `"plus 31 R5 controls (4 scientific + 27 negative/tamper)"`) and runtime requirement (`:3113`, `sci_passed == 4 and neg_passed == 27`) were updated to `31` (`4 + 27`), leaving the section header (`:2644`) and `run_r5_controls` docstring (`:2673`) stale at `4 + 26 = 30`. Runtime verification is unaffected (`31/31` controls execute and pass), so impact is documentation parity only.
- **Required Fix:** Update `verify_isp_pure_init.py:2644` and `:2673` to `(4 Scientific + 27 Negative = 31)` / `27 negative/tamper controls (31 total)`, regenerate `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` via `--generate --check --test` (updating `verify_isp_pure_init.py` SHA-256 and `payload_sha256`), and re-run `3x -I`, standalone `/tmp`, and `audit-check` gates.

---

## 5. Module-by-Module Cross-Check & Readiness Summary

| Component | Scope / Counts | R2 Verification Status |
| :--- | :--- | :--- |
| `lean/ISPPureInit/RatQ.lean` | `258` decls / `178` thms (`5` promoted helpers included) | **PASS** — Constructive `Quot PreRat.eqv`, guarded `inv`, finite sums, `Vec n`/`Mat m n`, `<= [propext, Quot.sound]`. |
| `lean/ISPPureInit/InvariantSubspaceLattice.lean` | `92` decls / `66` thms | **PASS** — Lattice closure, Lomonosov commutant, splitting `Z^2 +- XZ = 2X^2 E_+-`, both-inverse block iff, `rotMat2` irreducibility over `Q`. |
| `lean/ISPPureInit/CyclicKrylovObstruction.lean` | `82` decls / `61` thms (`14` promoted helpers included) | **PASS** — `K_m`, 2D/3D CH + cyclic dichotomies, cross-product witnesses, `J_3` unichain (`P2-5` header closed), `diag3` `2^3` lattice. |
| `lean/ISPPureInit/ShiftSequenceOperator.lean` | `110` decls / `71` thms (`1` promoted helper included) | **PASS** — `c_00(Q)` (`SeqQ`), `R^*=L`, isometry, `[L,R]=P_0`, Beurling tail chain `T_k`, finite-support descent; `0` $\ell^2$ overclaim. |
| `lean/VerifyAxioms.lean` + `lake*` | `542` `#print axioms` (`packages=[]`, Lean `4.36.0`) | **PASS** — Exact 1-to-1 bijection (`542/542`), `906/906` full-env `Lean.collectAxioms`, `31/31` pins, `0` forbidden, `0` warnings (`P1-1`, `P2-2`, `P2-6` closed). |
| `verify_isp_pure_init.py` + `STAGE1_*` + `README`/`LICENSE` | `3,200L` verifier + `4` sci + `27` neg (`31/31` R5) | **NEEDS-FIX (`P2-1` nit)** — `3x -I` PASS (`0/0/0`), `/tmp` standalone PASS (`0` internal IDs in docs/Lean/verdict), `audit-check` PASS (`0` findings); `P1-1`, `P2-1..4`, `P2-6` closed; stale `(4 + 26 = 30)` comment/docstring at `:2644,2673` remains. |

**Final R2 Verdict:** **`NEEDS-FIX`** (**`P0: 0 | P1: 0 | P2: 1`**) — All `7/7` prior R1 findings (`P1-1`, `P2-1..6`) are verified closed with zero soundness/axiom/scope regressions and `100%` passing live Lean `4.36.0`, `3x -I`, standalone `/tmp`, and `audit-check` gates; fix `P2-1` (`verify_isp_pure_init.py:2644,2673` comment/docstring parity) + regenerate `STAGE1_*` artifacts cleanly.
