# Blinded External Audit Report — Track S265 (`ISPPureInit`, Round 1)

- **Target:** `track-s265-isp-pure-init/` (`ISPPureInit` Pure-`Init` Lean `4.36.0` Constructive Invariant Subspace & Non-Normal Shift Theory Library)
- **Audit Round:** `R1` (Independent Blinded External Adversarial Audit, `SOP-11` / `H4` Non-Claude, strictly CPU-only / `0` GPU / `0` model weights / `0` pushes)
- **Timestamp (UTC):** `2026-12-03T00:06:44Z`
- **Auditor Harness / Model:** `muse` / `muse-wonder-full-1.0`
  - **Preflight Guard:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --prompt $HOME/.cache/aletheia-snaps/s265_r1_audit/prompt.md --log $HOME/.cache/aletheia-snaps/s265_r1_audit/muse_r1.log --cwd $HOME/.cache/aletheia-snaps/s265_r1_audit/snap --timeout 900 --scope pure-lean --dry-run` (`route=PASS`, `h4=PASS`).
  - **Blinded R1 Run:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --prompt $HOME/.cache/aletheia-snaps/s265_r1_audit/prompt.md --log $HOME/.cache/aletheia-snaps/s265_r1_audit/muse_r1.log --cwd $HOME/.cache/aletheia-snaps/s265_r1_audit/snap --timeout 900 --scope pure-lean` (`ext_worker_run.py` invokes `muse exec --json --disable-approval --trust-workspace --workspace <snap> --prompt-file <prompt> --model muse-wonder-full-1.0`); **`rc=0`**, `elapsed=228.3s`, `homing=CONVERGING p_fail=0.13 score=+0.73 (0.3ms)`, `9` model calls (`completed_calls=9, failed_calls=0, cancelled_calls=0, children_included=false`, `100%` `muse-wonder-full-1.0`), `1,134,114` input tokens (`907,924` cached), `13,017` output tokens (`5,789` reasoning), `36` strictly read-only tool calls (`32 tool.read_file + 4 tool.search`, `0` shell/write/edit/web/workflow/subagent calls); `prompt_sha256=d1ce95e9e884530a21365ddcc9c41176bc8105c85c3004c6ace769950b4b5bf6` (`77` lines / `9,197` B, `0` model/vendor/tier/CLI/host-user strings), `raw_log_bytes=1774246` (`1,163` lines, `raw_log_sha256=dd362d870005eee5655684ca0754f916c72c065256dd7dc05d3bee8df46f6286`), extracted critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_S265_ISP_PURE_INIT_R1.md` (raw `13,676` B `sha256=9a7a11a7a821fbd4144f28a14fbfd2574733cc5df978ddf50de7dfd7a71957bf`, sanitized `71` lines / `11,667` B `sha256=c585a4ca87928e866d92fa00e79441120e4de98635ead144173d88cc781b7654`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` `leak_count=0`); isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s265_r1_audit/snap` (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, deleted cleanly + `rmdir` after verdict).
- **Audit Verdict:** **`NEEDS-FIX`** (**`P0: 0 | P1: 1 | P2: 6`** — blinded external R1 returned **`NEEDS-FIX`** (`P0: 0 | P1: 1 | P2: 6`), confirming zero mathematical unsoundness, zero vacuity, zero tautologies, zero forbidden axioms, zero security/I/O bypasses, and zero Law-4 $\ell^2$/Banach/FTA scope overclaims. Router independently verified all `7` findings on disk, reproduced **`P1-1`** directly in `/tmp` (`protected theorem cheat : True := trivial` bypassed both `audit_lean_package_static` and `run_live_lean_verification`), and confirmed all deterministic Lean `4.36.0`, `3x -I`, standalone, and `aletheia audit-check` gates.)

---

## 1. Audited Snapshot SHA-256 Manifest (`14` Files, `9,642` Lines, `0` `.lake` / `__pycache__` / ELF / Symlinks / CRLF)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `LICENSE` | 201 | 11,354 | `3f7cd8c160d5302eb976f24e39d558864faeaebda1a788c895e6003d3d58be9c` |
| `README.md` | 41 | 4,237 | `35e9bf41b05f6a014ca6e7d2d9bf5ddb49c0857f638283ff5bbeb30a5385f710` |
| `STAGE1_REPORT.md` | 52 | 3,648 | `8a3b3c6bb64886f0b08d353edc189bfc59393f48e6cf7b92ba4903a023413a7b` |
| `STAGE1_VERDICT.json` | 171 | 7,797 | `386a53f205f6e27c31d5581618fa84b870eff167d55184f2519cd999979e755f` |
| `lean/ISPPureInit.lean` | 33 | 1,796 | `f917c7383e1ea84217c709490b005580595c26b9b6dfc28df7e82c0327ba145a` |
| `lean/ISPPureInit/CyclicKrylovObstruction.lean` | 1,997 | 92,019 | `5ce3bc55e2332ccd82e9120f9815f16e3c9f0b8d8339b96baa58e02816127c6f` |
| `lean/ISPPureInit/InvariantSubspaceLattice.lean` | 960 | 39,292 | `9ec85ebff2c5885508cdc5e9ff9c210ee33eb54c366cd992f9cea8d025241f78` |
| `lean/ISPPureInit/RatQ.lean` | 1,655 | 67,138 | `0fb01281f1874da03b73e43d8d529673820734f72ff6d02b0769e44b6e2da379` |
| `lean/ISPPureInit/ShiftSequenceOperator.lean` | 970 | 36,728 | `2bc6e5e51fe949f1aad8fb46d093b97ac4a53336db610b9be81be2ad03c5942e` |
| `lean/VerifyAxioms.lean` | 542 | 22,930 | `1bd2cfb604ced845fa2e8fe5e5c39734290a085748b2eaf1f7192be34708f724` |
| `lean/lake-manifest.json` | 6 | 143 | `b057ae09e2141c96dfb8db83207961b8881020bc327ea4838b9157f10903c963` |
| `lean/lakefile.toml` | 9 | 209 | `3fd5ab6c1a10047a70bac941438a7b618d0f3fc148e55f47ad18d9dd87c534a2` |
| `lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_isp_pure_init.py` | 3,004 | 137,248 | `a7752f012fa0f2e4e4f3cca115ff5f4b26fe57b98837265aef7f1be632d2d6b0` |
| **Source vs. Snapshot Parity** | 14 | 501,562 | `parity=True` (`14/14` exact byte parity) |

- **Parent Expedition Anchors (Verified Untouched & Exact SHA-256 Match):**
  - `scratch/BRIEF_isp_pure_init.md`: `3a0ac6d62ee0cc9fedcf157884ee7cccbd08665d77b62b93642fc8324dffe5e3`
  - `scratch/PORTALS_364_366_RH_FORMAL_0212.md`: `a2d762ef549fc54f110b2b341964a227887ac97e46d86be853c90affd3b1955d`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated Python Parity (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_isp_pure_init.py --check --test`):**
  - **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** stdout (`sha256: a4a4a36b7a64fe254c7effe6f70fc5010f8ff7bb9f096dc8039547ac343d1fc3`).
  - Summary matches `STAGE1_VERDICT.json`: `anchor_mode="expedition"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `check_status="PASS"`, `overall_pass=true`, `payload_sha256="a941f8d35fcaa0c11e92b6d33e3247c8c81f28ec757e5f806f0f3f0b19359070"`, `total_public_decls=522`, `total_theorems=356`, `r5_scientific_controls_passed=4`, `r5_negative_tamper_controls_passed=26`, `r5_total_controls_passed=30`.
- **Live `/tmp` Lean `4.36.0` Kernel & Environment Audit:**
  - Direct isolated `/tmp` `lake build`: `RC=0`, `0` warnings (`stderr_len=0`), `packages=[]`.
  - Direct isolated `/tmp` `lake env lean VerifyAxioms.lean`: `RC=0`, `522` output lines, `stderr=''` (`<= [propext, Quot.sound]`: `58` zero-axiom, `11` `propext`-only, `7` `Quot.sound`-only, `446` `[propext, Quot.sound]`, `0` other/forbidden).
  - Independent full-environment `CoreM` / `Lean.collectAxioms` across all `ISPPureInit*` module constants: `906/906` constants audited (`bad=0`, `0` Unicode constant names). Cross-checking all `906` constants against the `522` `#print axioms` entries in `VerifyAxioms.lean` confirms the remaining constants are solely `_private.*`, `._*`/`.match_*`/`.proof_*`, `ctor`/`rec`, and `60` compiler-generated structure field/injectivity/`noConfusion`/`casesOn`/`recOn` and `.eq_1`/`.eq_def` equational lemmas.
  - Live kernel-pinned milestone signatures (`MILESTONE_TYPE_PINS`): `26/26` passed.
  - `ast.walk(ast.parse(verify_isp_pure_init.py))`: `ast_nodes=20984` (`0` float literals, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`).
- **Isolated `/tmp` Standalone Copy (`STAGE1_VERDICT.json` & `STAGE1_REPORT.md` removed before test):**
  - `--standalone --generate --check --test`: **`RC=0`** (`anchor_mode="standalone"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `overall_pass=true`, `payload_sha256="2d89d673683b5e101c6f7029aa529238ebd9ca00daa60f7866c24452bdcf6668"`, `30/30` R5 controls).
  - Auto-detect `--check --test` (no `--standalone` flag): **`RC=0`**.
  - `--require-expedition-anchors --check`: **`RC=2`** (`VERIFIER_FAIL PREREG_ANCHOR_MISSING`).
  - `--static-lean --check`: **`RC=1`** (`axiom_verification_mode="static_only_no_live_lean"`, `check_status="FAIL_STATIC_ONLY"`, `overall_pass=false`).
  - `--static-lean --generate`: **`RC=2`** (`VERIFIER_FAIL GENERATE_REQUIRES_LIVE_LEAN`).
  - Internal-ID check on standalone tree: `0` hits in `README.md`, `LICENSE`, `lean/**`, and generated `STAGE1_*`; `1` internal test string (`"track-" + "s265-isp"` at `verify_isp_pure_init.py:2850`) + `2` regex detector lines (`:2156-2157`) inside `verify_isp_pure_init.py` only.
  - Standalone `aletheia audit-check`: **`RC=0` (`PASS`)**, `14` files, `6` Lean, `r4=1/1`, `0` findings.
- **Expedition Target `aletheia audit-check` (`--scripts verify_isp_pure_init.py --lean-audit --allow-project-import ISPPureInit --strict-ancestors --safety-scan --include-host-hygiene`):**
  - **`PASS`** (`passed=True`, `files_scanned=14`, `py_files_scanned=1`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `lean_files_checked=6`, `lean_findings_count=0`, `lean_notices_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`, `non_regular_count=0`, `unreadable_count=0`).

---

## 3. Detailed Findings (`P0: 0 | P1: 1 | P2: 6`)

### `P0` — Critical / Unsound

**None.** Both the blinded external R1 auditor and router inspection verified:
- Quotient/field/order soundness in `RatQ.lean` (`PreRat.inv_resp` at `:174`, `RatQ.mul_inv_cancel` requiring `x ≠ 0` at `:695`), quotient/support soundness in `ShiftSequenceOperator.lean`, and bilateral inverse hypotheses (`matMul P Pinv = matId` and `matMul Pinv P = matId`) in `block_triangular_reduction_iff` (`InvariantSubspaceLattice.lean:695`) and `block_diagonal_reducing_iff` (`:717`).
- Full quantification without subspace-restriction or vacuous hypotheses: `rotMat2_irreducible_over_Q` quantifies over all `U : Subspace 2` (`InvariantSubspaceLattice.lean:815`), `jordan3_unichain_no_fifth_subspace` quantifies over all `U : Subspace 3` (`CyclicKrylovObstruction.lean:1733`), `diag3_eight_distinct_invariants` proves pairwise distinctness via `coordMaskSubspace_injective` (`:1950`), and `rightShift_no_eigenvalue` / `weightedShift_no_eigenvalue` / `leftShift_no_nonzero_eigenvalue` prove exact finite-support descent over `c_00(Q)` (`ShiftSequenceOperator.lean:883-968`).
- Strict Law-4 scope compliance (`Vec n` / `Mat m n` over `RatQ` and finitely-supported `c_00(Q)` `SeqQ`; zero $\ell^2$/Banach/Enflo/Read/FTA overclaims), `0` `Float`, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`, `packages = []`, and exact `README.md`/`STAGE1_*` numeric parity.

---

### `P1` — Major / Blocking

#### `P1-1` — Modifier-prefixed Lean declarations (`private`, `protected`, `noncomputable`, etc.) evade static decl capture, count gates, vacuity screening, and `VerifyAxioms.lean`
- **Source:** Blinded external R1 finding `P1-1`; confirmed & empirically reproduced by router.
- **Locations:**
  - `verify_isp_pure_init.py:864-867` (`DECL_KEYWORDS`, `DECL_HEAD_RE`, `DECL_ANY_HEAD_RE`, `INDENTED_DECL_RE`)
  - `verify_isp_pure_init.py:822-862` (`BANNED_LEAN_TOKENS` — omits `noncomputable`)
  - `verify_isp_pure_init.py:936-950` (`audit_lean_source_text`)
  - `verify_isp_pure_init.py:1182-1209` (`parse_full_env_audit_output`)
  - `lean/ISPPureInit/{RatQ.lean,CyclicKrylovObstruction.lean,ShiftSequenceOperator.lean}` (`20` column-0 `private theorem` declarations: `5` in `RatQ.lean:34,41,52,63,69`, `14` in `CyclicKrylovObstruction.lean:176,180,185,190,240,411,426,443,482,809,836,898,1752,1774`, `1` in `ShiftSequenceOperator.lean:458`)
- **Evidence & Root Cause:**
  1. `DECL_HEAD_RE` and `DECL_ANY_HEAD_RE` match only unprefixed column-0 `(theorem|def|abbrev|structure|inductive|instance)`. While `INDENTED_DECL_RE` (`L867`) rejects indented `(?:private\s+)?...`, column-0 modifier-prefixed declarations (`private theorem ...`, `protected theorem ...`, `noncomputable def ...`) match neither regex and are silently skipped by `audit_lean_source_text` (`L936-950`).
  2. All `20` existing `private theorem` helpers are excluded from the `522` declaration count and `VerifyAxioms.lean` (`522` entries) without triggering `LEAN_UNPARSED_DECL`. Worse, `protected` declarations *are* public in Lean 4, yet `protected theorem cheat : True := trivial` evades `VACUOUS_SIG_PATTERNS`, `DECL_COUNT_MISMATCH`, and `VerifyAxioms.lean` 1-to-1 coverage (`set(va_decls) == seen_decls`), AND passes `parse_full_env_audit_output` (which checks `bad == 0` and `expected_public ⊆ consts`, not unexpected constants).
  3. **Router `/tmp` Reproduction:** Injecting `protected theorem cheat : True := trivial` into `RatQ.lean` in an isolated `/tmp` copy passed both `audit_lean_package_static` (`total_public_decls=522`, `total_theorems=356`) and `run_live_lean_verification` (`constants_audited=907`, `forbidden_axiom_count=0`, `RC=0`). Current repo soundness is unaffected (`0` `protected`/`noncomputable` in source; all `906/906` constants audited by `FullEnvAudit`), but the stated static 1-to-1 guarantee has a real bypass.
- **Required Fix:**
  - Parse optional modifiers `(?:(?:private|protected)\s+)?` in `DECL_HEAD_RE` / `DECL_ANY_HEAD_RE` (and ban `noncomputable` in `BANNED_LEAN_TOKENS`), OR fail closed (`LEAN_BANNED_PROTECTED` / `LEAN_UNPARSED_MODIFIER_DECL`) on column-0 `protected`/`noncomputable` while explicitly checking `private theorem` lines against `VACUOUS_SIG_PATTERNS` (or including/counting the `20` `private` theorems in static tracking and matching all non-compiler-generated environment constants).
  - Add an R5 negative tamper control testing `protected theorem cheat : True := trivial` (and `noncomputable def`).

---

### `P2` — Minor / Hardening & Documentation Nits

1. **`P2-1` — Lean lexer char-escape & `{{` brace edges (`verify_isp_pure_init.py:685,770-779`):**
   - *Evidence:* `lean_strip_comments_and_strings` blanks only 3-char `'a'` and 4-char `'\n'`/`'\''` character literals (`L771-779`), leaving longer escapes (`'\u{41}'`, `'\x41'`) unconsumed, and `in_interp_text` (`L685`) treats `{` as interpolation start without handling `{{` literal braces. Both fail closed (leaving tokens exposed or raising `LEAN_LEX_UNTERM_INTERP`), with zero silent bypasses. Also confirmed all `522` public decls (`RatQ.lift2`, `RatQ.indOn2` at `VerifyAxioms.lean:59-61`) and all `906` compiled `ISPPureInit*` constants are pure ASCII.
   - *Fix:* Handle `\x..`/`\u....`/`\u{...}` char escapes and `{{` in `lean_strip_comments_and_strings`.
2. **`P2-2` — `MILESTONE_TYPE_PINS` omits 5 headline theorem signatures (`verify_isp_pure_init.py:212-355`):**
   - *Evidence:* All `26/26` existing `MILESTONE_TYPE_PINS` match live Lean kernel types cleanly, but five key theorems in `EXPECTED_CORE_THEOREMS` lack live signature pins: `ISPPureInit.seqDot_rightShift_leftShift`, `ISPPureInit.rightShift_isometry`, `ISPPureInit.leftShift_no_nonzero_eigenvalue`, `ISPPureInit.block_diagonal_reducing_iff`, and `ISPPureInit.noncyclic_2d_invariant_witness`.
   - *Fix:* Add live kernel type pins for these 5 theorems (`26 -> 31`).
3. **`P2-3` — Python AST auditor edge cases & dead folded-`getattr` branch (`verify_isp_pure_init.py:1911-2009`):**
   - *Evidence:* `_check_block_dup_defs` (`L1911`) uses a per-block `seen` set (allowing shadowed nested defs across outer/inner scopes), `ast.NamedExpr` and `Fraction("1.5")` string-literal args are not banned (neither is used in current source), and the folded-`getattr` check at `L2000-2008` is dead code because `getattr` is already rejected at `ast.Name` (`L1980`, `AST_BANNED_BUILTIN`).
   - *Fix:* Enforce `Fraction` `int`-only args (`type` / AST check) and `NamedExpr` / cross-block dup check if desired, and drop or generalize the dead folded-`getattr` branch.
4. **`P2-4` — Dead variable overwrite and oracle-unused rational helpers (`verify_isp_pure_init.py:400-417,1506-1508`):**
   - *Evidence:* `v_m = [q_frac(7, 5), q_frac(-3, 5), q_from_int(1)]` at `L1506` is immediately overwritten at `L1508` (`v_m = [q_frac(20, 21), q_frac(2, 7), q_from_int(1)]`). `q_div` (`L400`) and `q_pow` (`L406`) are called only by R5 negative control `T17` (`L2777-2779`), not by the three exact-`Q` oracles.
   - *Fix:* Remove the dead `L1506` assignment.
5. **`P2-5` — Module header comment understates `jordan3_unichain_no_fifth_subspace` scope (`lean/ISPPureInit/CyclicKrylovObstruction.lean:18`):**
   - *Evidence:* Header line `18` says *"every finitely-generated `J_3`-invariant subspace is strictly one of the 4 nested subspaces"*, whereas `jordan3_unichain_no_fifth_subspace` (`L1733`) already proves the stronger statement for *every* arbitrary `U : Subspace 3` (matching `README.md:17` and `STAGE1_VERDICT.json:99`), with `jordan3_unichain_classification_fg` (`L1782`) as the finitely-generated corollary.
   - *Fix:* Update line `18` wording to *"every `J_3`-invariant subspace"* (noting both the arbitrary-`Subspace 3` theorem and the finitely-generated corollary).
6. **`P2-6` — `FullEnvAudit` iterates `env.constants.map₁.toList` (`verify_isp_pure_init.py:1286`):**
   - *Evidence:* `FullEnvAudit.lean` uses `env.constants.map₁.toList` rather than `env.constants.fold`, though `parse_full_env_audit_output` (`L1203`) fails closed (`FULL_ENV_UNAUDITED_PUBLIC`) if any expected public decl is absent.
   - *Fix:* Optionally switch to `env.constants.fold` for Lean minor-version robustness.

---

## 4. Module-by-Module Soundness & Scope Matrix

| Module / Artifact | Sound | Non-Vacuous | Non-Tautologous | Law-4 Finite / `c_00(Q)` Scope | Findings |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `ISPPureInit/RatQ.lean` (`253/173`) | YES | YES | YES | YES (`RatQ`, `Vec n`, `Mat m n`) | `5` `private` thms (`P1-1`) |
| `ISPPureInit/InvariantSubspaceLattice.lean` (`92/66`) | YES | YES | YES | YES (`Subspace n`, `rotMat2` over `Q`) | None |
| `ISPPureInit/CyclicKrylovObstruction.lean` (`68/47`) | YES | YES | YES | YES (`J_3` all-`Subspace 3` + `diag3`) | `14` `private` thms (`P1-1`), header nit (`P2-5`) |
| `ISPPureInit/ShiftSequenceOperator.lean` (`109/70`) | YES | YES | YES | YES (`SeqQ` `c_00(Q)`, 0 $\ell^2$ claim) | `1` `private` thm (`P1-1`) |
| `VerifyAxioms.lean` (`522/522`) | YES (public) | — | — | YES (`<= [propext, Quot.sound]`, `0` forbidden) | Excludes `20` `private` thms (`P1-1`) |
| `verify_isp_pure_init.py` (`3,004` L) | YES (live) | YES | YES | YES (`int`/`Fraction`, `30/30` R5) | `P1-1`, `P2-1..4`, `P2-6` |
| `README.md` / `STAGE1_*` | YES | — | — | YES (exact scope + `522/356` parity) | None |
