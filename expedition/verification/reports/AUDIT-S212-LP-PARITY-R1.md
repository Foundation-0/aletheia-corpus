# SOP-11 / SOP-20 R1 External 2-CLI Adversarial Audit Report — Track S212 (`EXP-Q108c` + `EXP-Q108b`: Strongly-Polynomial LP `D_+ D_- = I` / Sparse Farkas & Constructive Rational `ParityGamesInPtime` Oracle in Pure-`Init` Lean `4.36.0`)

- **Audit Target:** `$HOME/Projects/expedition/track-s212-strongly-poly-lp-parity/` (`10` files, `5,815` lines, `272,051` B) — pre-PR R1 audit for `Foundation-0/math0` and `Foundation-0/quotient-lp-bounds`.
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`10,653` B, raw SHA-256 `54b5693c362cacb750b47e9a33ffe9361e0e8e2f5964bd0843b6bcd8f9a8d174`, canonical SHA-256 `c85d72de45e17424620bd3d7eb13eb3ac91dc56b150c5a12e3b4cc6287eba7e2`): `verdict = "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS"`, `4/4` `kill_gates = true`, `lean_verification_mode = "live_lean"`, `leanchecker_fresh_executed = true`, `20/20` pure-`Init` Lean `4.36.0` theorems (`0` axioms, `packages = []`), `20/20` `R5` controls killed, `prereg_sha256 = dac7f1fe00d27bbf66db2d6664311781a2f6a8442a34bbd8e3f25b829f0fc2e6`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/CUDA/Claude/Muse invocations, `0` `__pycache__`/`.lake`/symlinks retained in target dir), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/SOP/council/home-path strings), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s212_r1_audit/snap/` (`PYTHONDONTWRITEBYTECODE=1`, `0444`/`0555`, `TARGET_PARITY_OK=1`, `SNAP_MANIFEST_OK=10/10`, manifest SHA-256 `0f8908f4669d42560afe8b9afabe32c0113723b024b14c34b7a4a6c558a3cdec`, `POST_AUDIT_SNAP_PARITY=1`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**).
- **Joint Adjudicated R1 Disposition:** **`NEEDS-FIX (HOLD FOUNDATION-0/MATH0 & QUOTIENT-LP-BOUNDS PRS PENDING R1 FIXER PASS; CORE MATH & 20/20 ZERO-AXIOM LEAN 4.36.0 BUILD VERIFIED)`** — **`HIGH=0, MED=6, LOW=7`**
  - **Raw External Verdicts:**
    - `vibe` (`3.1.4`, `mistral-large-4-0`): **`PASS (with findings) | HIGH=0 | MED=1 | LOW=5`** (`RC=0`, `14` steps, `read_file`-only)
    - `qwen` (`0.29.0`, `qwen4-max`): **`NEEDS-FIX | HIGH=0 | MED=6 | LOW=8`** (`RC=0`, `7` turns, `22` `read_file` + `5` `grep_search`, `permission_denials=[]`)
  - **Adjudication Summary:** Live deterministic verification confirms **`0` `HIGH` findings**, **a clean, genuine `20/20` zero-axiom pure-`Init` Lean `4.36.0` build**, and **sound Pillar 1-3 mathematics**: standalone isolated `lake build` (`Build completed successfully (4 jobs)`), `lake env leanchecker --fresh StronglyPolyLPAndParity` (`RC=0`), `lake env lean VerifyAxioms.lean` (`RC=0`, `LIVE_AXIOM_EXACT_MATCH=1` across `20/20` theorems with `0` `Classical.choice`/`propext`/`Quot.sound`/`sorryAx` and `packages=[]`), and `python3 -I -B verify_s212_exact.py --check --live-lean` (`RC=0`, `c85d72de...`, `0` `.lake` left behind) all pass; `3x -I` `--check` parity passes (`371c8222...`); `--test` passes (`5/5` in `1.375s`); `aletheia 2.1.0 mutate` kills `231/231` (`100.0%`, `0` survivors); `aletheia 2.1.0 audit-check` passes (`10/10` files, `2/2` Lean files, `1/1` R4 script, `0` leaks/safety/CRLF); and independent pure-Python checks confirm `D_+ D_- = I`, `bigR(16,8)=59b < 2^64 < bigR(16,10)=2^72 (73b)`, the coupled 6-vertex fixed point (`v0..v2 >= 3/4`, `v3..v5 <= 1/4`, `48^(q+1)` denominators), and the `8x5` cochain Farkas witness. However, **`6` `MED` defects** (`S212-M1` bypassable AST hygiene gate, `S212-M2` `--check` static-default & silent `verification_scope` strip contradicting `PREREGISTRATION.md`, `S212-M3` `KG-1`/`KG-4` scope overclaim + unlisted 21st public theorem accepted, `S212-M4` contradictory `8x5` cochain `pivot_trace` vs `y_pruned`, `S212-M5` tautological `rfl` filler conjunct in Theorem 15, and `S212-M6` Theorem 8 vs `PREREGISTRATION.md` Carathéodory rank-bound scope gap) plus **`7` `LOW` defects** require an R1 fixer pass before shipping upstream PRs.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`10` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --disabled-tools bash --disabled-tools write_file --disabled-tools edit --disabled-tools git_bash --disabled-tools task --auto-approve --trust --max-turns 35 --time-limit 360 --output text --output-dir <OUT_DIR> --prompt-file <BLIND_PROMPT_VIBE>` | `0f8908f4669d42560afe8b9afabe32c0113723b024b14c34b7a4a6c558a3cdec` (`10` files, `0444`) | `RC=0` (`14` steps, `outcome=finished`, `read_file`-only; `933,013` in / `812,032` cached / `15,237` out / `948,250` total tok; `158.5s`; text `50 L`, `7,390 B`, `53d6efd6...`) | **`PASS (with findings) \| HIGH=0 \| MED=1 \| LOW=5`** |
| **`qwen` (`0.29.0`)** | `qwen4-max` | `env -C <RO_SNAP_DIR> PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --advisor off --allowed-tools read_file grep_search glob --exclude-tools edit write_file run_shell_command enter_worktree exit_worktree agent save_memory manage_memory --max-session-turns 48 --max-wall-time 900 --output-format stream-json -p "Execute the audit specified on stdin." < <BLIND_PROMPT_QWEN>` | `0f8908f4669d42560afe8b9afabe32c0113723b024b14c34b7a4a6c558a3cdec` (`10` files, `0444`) | `RC=0`, `subtype=success, is_error=false` (`7` turns, `22` `read_file` + `5` `grep_search` = `27` read-only tools, `permission_denials=[]`; `621,689` in / `474,257` cache read / `43,732` out / `665,421` total tok; `444,378 ms`; JSONL `49 L`, `208,511 B`, `46989fed...` / result `79 L`, `11,899 B`, `84c7533c...`) | **`NEEDS-FIX \| HIGH=0 \| MED=6 \| LOW=8`** |

### Audited `Track S212` File Manifest (`TARGET_PARITY_OK=1`, `POST_AUDIT_SNAP_PARITY=1`, `SNAP_DELETED=1`)
- `StronglyPolyLPAndParity.lean` (`1908592a031496c75de4a2ae414089d174caf92c5970fc1d18f3e1a6a8c39c79`, `146,052 B`, `3,025 L`)
- `VerifyAxioms.lean` (`dc9b9d74eacb2b4dbcc71df8bea9cbb13c1cd19b42f0ef28d74f4504a0bdca94`, `1,813 B`, `27 L`)
- `verify_s212_exact.py` (`84668d3fce93fc504a695e1142af5e379d2adea5a41e2f089228e2d592c5f030`, `97,087 B`, `2,081 L`)
- `PREREGISTRATION.md` (`dac7f1fe00d27bbf66db2d6664311781a2f6a8442a34bbd8e3f25b829f0fc2e6`, `12,957 B`, `188 L`)
- `STAGE1_VERDICT.json` (`54b5693c362cacb750b47e9a33ffe9361e0e8e2f5964bd0843b6bcd8f9a8d174`, `10,653 B`, `450 L`; canonical `c85d72de45e17424620bd3d7eb13eb3ac91dc56b150c5a12e3b4cc6287eba7e2`)
- `STAGE1_REPORT.md` (`f3e27547107edae9b0da4c977df8a1c15ebd5857f983c39c3bea19599c71cd97`, `1,233 B`, `10 L`)
- `axiom_audit.log` (`bc16716f5883b61cf01071054c08e3a271dd93712c8f6c0ccd7f40ae9e1b508f`, `1,951 B`, `20 L`)
- `lakefile.toml` (`fb12a24fcd2c35869b2e7502176cf45f3118d39cdad49b9f16be9d6182c22284`, `143 B`, `6 L`)
- `lake-manifest.json` (`caf8d90cab85c8a8c4b5a9cc79ae043c5c2ce3d4c2f6ad102833408edbf11bd7`, `137 B`, `7 L`)
- `lean-toolchain` (`582a63f8f9c5128067b88778c1051cf1464c3ca9d57b9325025c051c29b774a`, `25 B`, `1 L`)

---

## 2. Adjudicated `HIGH` (`0`) & `MED` (`6`) Findings

### `HIGH` Findings (`0`)
None. All `20/20` Lean `4.36.0` proofs compile axiom-free and pass `leanchecker --fresh` + `VerifyAxioms.lean`, and all Pillar 1-3 Python computations are exact-`Fraction` and non-circular.

### `MED` Findings (`6` — Hold Upstream PRs Pending R1 Fixer Pass)

1. **`S212-M1` [`Vibe M1` + `Qwen M1`, Live-Reproduced] — `scan_python_ast_hygiene` (`verify_s212_exact.py:41-57, 266-305`) has an AST bypass surface.**
   - **Evidence:** `BANNED_PYTHON_MODULES` omits `importlib` and `builtins`; `scan_python_ast_hygiene` inspects only `ast.Constant` `float` (not `complex`), `ast.Div`/`ast.Pow`/`ast.Assert`, and `ast.Name` calls (`float`, `round`, literal-dot `Fraction`). Live probes against `scan_python_ast_hygiene` in temporary `.py` files confirmed `x = 1j`, `x = pow(2, -1)`, `import importlib`, `import builtins`, `from fractions import Fraction as F; F('0.5')`, `F: type = Fraction; F('0.5')`, `(F := Fraction)('0.5')`, `Fraction.__new__(Fraction, '0.5')`, `[Fraction][0]('0.5')`, and `(1).__class__.__base__.__subclasses__()` all pass with `0` flags. *(Shipped `verify_s212_exact.py` itself was verified clean: `0` complex literals, `pow`, `getattr`, dunders, `AnnAssign`, or `NamedExpr`.)*
   - **Impact:** The "zero floats / pure-Q AST" hygiene gate can be bypassed by verifier mutations or future edits.
   - **Fix:** Add `importlib`/`builtins` to `BANNED_PYTHON_MODULES`; ban `complex` constants/calls, `pow`, `__import__`, `getattr`, `globals`, `vars`, reflection dunders (`__builtins__`, `__globals__`, `__class__`, `__subclasses__`, `__dict__`, `__truediv__`, `__new__`), `Attribute`/`Subscript` calls, and fixpoint `Fraction` aliases (including `AnnAssign`/`NamedExpr`).

2. **`S212-M2` [`Qwen M2`, Live-Reproduced] — Plain `--check` defaults to `static_lean` (contradicting `PREREGISTRATION.md:30`) and `verify_written_artifacts` strips `verification_scope` in static mode.**
   - **Location:** `PREREGISTRATION.md:30`; `verify_s212_exact.py:1381-1397, 1487-1504, 2061-2068`.
   - **Evidence:** `PREREGISTRATION.md:30` specifies `Live Lean 4.36.0 kernel execution (--live-lean, default on --write and --check; --static-lean available for unit/mutation tests)`, yet `verify_s212_exact.py:2063-2068` routes plain `--check` to `static_lean`. Furthermore, in `static_lean` mode `gate_verification_scope` (`:1395-1396`) only checks `lean_static_verified is True`, and `verify_written_artifacts` (`:1498-1500`) removes `verification_scope` from both `cmp_stored` and `cmp_fresh`. Live probe in an isolated copy confirmed that injecting `private theorem broken_kernel_proof : (1 : Nat) = 2 := rfl` into `StronglyPolyLPAndParity.lean` still passes `python3 -I -B verify_s212_exact.py --check` (`RC=0`, `"status":"PASS"`, `"mode":"static_lean"`) against `STAGE1_VERDICT.json` claiming `lean_verification_mode="live_lean"` / `leanchecker_fresh_executed=true`, whereas `--check --live-lean` fails with `ValueError: LIVE_LEAN_RC:lake_build`.
   - **Fix:** Align `main` with `PREREGISTRATION.md` so `--check` defaults to `live_lean` (or clarify `--static-lean` explicitly in `PREREGISTRATION.md` and emit explicit `live_lean_verified_by_this_run: false` / `stored_scope_preserved` provenance instead of silently stripping `verification_scope`, noting `aletheia audit-check --scripts` runs plain `--check`).

3. **`S212-M3` [`Qwen M3` + `Vibe L3`, Live-Reproduced] — `KG-1`/`KG-4` assert unexecuted/external gates without `gate_verification_scope`, and `validate_lean_module` accepts extra unlisted public Lean theorems.**
   - **Location:** `PREREGISTRATION.md:33-36, 59-67`; `verify_s212_exact.py:460-463, 1412-1449`; `STAGE1_VERDICT.json:12-17, 440-449`; `STAGE1_REPORT.md:5`.
   - **Evidence:**
     - `verify_s212_exact.py:1413` sets `KG-1 = lean_static["zero_axioms_confirmed"] and lean_static["theorem_count"] == 20` even in `static_lean` mode (`leanchecker --fresh` unexecuted).
     - `verify_s212_exact.py:1416` sets `KG-4 = ast_stats["float_consts"] == 0 and r5["killed"] == 20 and hygiene["crlf_count"] == 0`, omitting `divs`/`pows`/`asserts`/`banned_imports`/`banned_calls`/`leak_count`/`pycache_count` from the boolean and omitting any `gate_verification_scope` split separating `in_script_checks` vs `external_cli_gates_required` (`aletheia mutate`, `3x -I`, `audit-check`), while never cross-checking `cfg["kill_gates"].keys()` or `cfg["execution_mode"]`.
     - `validate_lean_module` (`:460-463`) checks `thm in pub_thms` without checking `len(pub_thms) == cfg["lean_spec"]["expected_theorem_count"]` or uniqueness; live probe confirmed appending an unlisted 21st `theorem extra_unlisted_public_thm : True := trivial` passes `validate_lean_module` (`public_theorem_count=21`).
   - **Fix:** Enforce `len(pub_thms) == expected_theorem_count` and no duplicate theorem names in `validate_lean_module`, add explicit `gate_verification_scope` (`in_script_checks` vs `external_cli_gates_required`) plus dynamic `kill_gates`/`execution_mode` checks, gate `KG-1` on live kernel execution (or record mode-conditional status), and include all AST/hygiene counts directly in `KG-4`.

4. **`S212-M4` [`Qwen M4`, Live-Reproduced] — Cochain `8x5` Farkas verdict object (`STAGE1_VERDICT.json:276-304`, `verify_s212_exact.py:1215-1256`) mixes two disjoint pruning traces.**
   - **Evidence:** `build_cross_pollination_bridge_pillar` runs `pruned8 = prune_farkas_caratheodory(A8, b8, y8)` (`pivot_trace` has 2 steps: `supp 6 -> 5 -> 3` with `theta="1"`, `"1"`), and then runs a separate explicit two-step reduction with `z1`/`z2` (`t1=1, t2=1/2`) producing `y2_lean = [0, 0, 2, 2, 0, 0, 0, 0]` (`support=2`). Lines `1253-1255` export `final_support = 2` and `y_pruned` from `y2_lean` alongside `pivot_trace` from `pruned8["steps"]`, creating an internal contradiction in `STAGE1_VERDICT.json:281-303` (`supp_after=3` vs `final_support=2`).
   - **Fix:** Emit `pivot_trace` from the same `z1`/`z2` steps that yield `y2_lean` (`6 -> 5 -> 2`, `theta="1"`, `"1/2"`), or keep `pruned8`'s trace and `y2_lean`'s trace in clearly separated fields.

5. **`S212-M5` [`Vibe L1` + `Qwen M6`, Directly Verified] — Tautological dummy filler conjunct in Theorem 15 (`StronglyPolyLPAndParity.lean:2765`).**
   - **Evidence:** In `parity_coupled_game_fixed_point_dichotomy` (`StronglyPolyLPAndParity.lean:2750-2767`), the 9th conjunct is `(Q.beq (pointEmbed 3 v0 v1) (pointEmbed 3 v0 v1) = true)`, proved by `rfl` (`:2767`). It asserts `x == x = true`, completely disconnected from the coupled 6-vertex fixed-point equations and dichotomy bounds (`3/4`, `1/4`).
   - **Fix:** Remove the reflexive `Q.beq` conjunct or replace it with a substantive bound/interval property on `pointEmbed` (e.g. `Q.le Q.zero (pointEmbed ...)` or `pointEmbed` vs `bigR(6,4)`).

6. **`S212-M6` [`Qwen M5`, Directly Verified] — Scope mismatch between `PREREGISTRATION.md:14` (`|supp(y)| <= rank(A) + 1` formalization) and Lean Theorem 8 (`StronglyPolyLPAndParity.lean:2166-2235`).**
   - **Evidence:** `PREREGISTRATION.md:14` states `"Formalize and verify Sparse Farkas & Constructive Carathéodory Reduction (|supp(y)| <= rank(A) + 1) via exact null-vector conic pivoting..."`, and `STAGE1_REPORT.md:7` states `"Caratheodory pruned |supp(y)| <= rank(A)+1"`. In Lean, Theorem 8 (`caratheodory_conic_pivot_reduction_universal`, `:2166-2179`) proves one universal conic pivot step (`suppCountQ y' < suppCountQ y` given a null vector `z`), while Theorem 18 (`:2966`) verifies `|supp| <= 4` concretely on the `8x5` cochain witness; the general rank bound `|supp(y)| <= rank(A) + 1` via iterated nullspace elimination is verified computationally in Python (`prune_farkas_caratheodory`, `:738-761`) rather than universally in Lean.
   - **Fix:** Either formalize iterated reduction + linear-dependence rank bound in Lean, or narrow `PREREGISTRATION.md` / `STAGE1_REPORT.md` to state accurately that Lean proves the universal conic pivot step + concrete `8x5` witness while Python verifies `|supp(y)| <= rank(A) + 1` across `d <= 16`.

---

## 3. Adjudicated `LOW` Findings (`7`)

1. **`S212-L1` [`Qwen L1`, Live-Reproduced] — Unguarded `.get()` and unvalidated `[[lean_lib]]` table keys (`verify_s212_exact.py:418-431`).**
   - `validate_lake_manifest` (`:430`) calls `lm.get("packages")` without `isinstance(lm, dict)` (live probe with `"[]\n"` raised `AttributeError`); `validate_lakefile_toml` (`:419`) calls `lean_lib[0].get("name")` without `isinstance(lean_lib[0], dict)` (live probe with `lean_lib = [123]` raised `AttributeError`) and allows arbitrary `[[lean_lib]]` keys such as `moreLeanArgs`/`leanOptions` (live probe accepted `moreLeanArgs = ["--fake"]`). *(Shipped `lakefile.toml` and `lake-manifest.json` are clean.)*
2. **`S212-L2` [`Vibe L4` + `Qwen L3`, Live-Reproduced] — Lean static lexer (`:343-397`) and `BANNED_LEAN_TOKENS` (`:59-76`) edge cases.**
   - `strip_lean_comments` does not model Lean `Char` literals (`def c : Char := '"'` raised `ValueError: LEAN_UNCLOSED_STRING`) or raw/interpolated strings (`r#"..."#`, `s!"..."`); `BANNED_LEAN_TOKENS` omits `simp` (despite `StronglyPolyLPAndParity.lean:4` claiming `0 simp`) and `set_option`/`partial`/`unsafe`/`macro`/`elab`. *(Shipped `.lean` files contain `0` `"` characters, `0` `simp`, `0` `set_option`, and pass live `lake build` + `leanchecker --fresh`.)*
3. **`S212-L3` [`Qwen L2` + `Qwen L4`, Live-Reproduced] — Non-strict `==` (`bool`-as-`int`), missing input dimension/relaxation guards, and hardcoded `middle_band_count`.**
   - `verify_lp_pillar_outputs` (`:781`), `verify_parity_pillar_outputs` (`:1036-1037`), and `verify_bridge_pillar_outputs` (`:1145-1150`) use `==` (live probe confirmed `True` accepted for `d=1` in `barrier_quarantine`); `verify_parity_certificate_independent` (`:982`) does not verify `len(owners) == len(prios) == len(adj) == n` (live probe raised `IndexError`); `exact_shortest_paths_q` (`:1117-1130`) lacks a `|V|` relaxation cap / negative-cycle guard; and `ladder_results` (`:1071`) hardcodes `"middle_band_count": 0` instead of counting `1/4 < v < 3/4` directly (guarded earlier at `:996`).
4. **`S212-L4` [`Vibe L2` + `Qwen L5`, Live-Reproduced] — Unclosed file descriptors (`ResourceWarning` under `-Werror`).**
   - Bare `open(...).read()` / `.write()` calls (`:250, 268, 331, 403, 411, 427, 451, 502-503, 532, 539, 1481, 1490`, plus tests) omit `with` blocks and emitted `ResourceWarning` tracebacks on stderr during the `python3 -I -B -W error` check (exit code remained `0`).
5. **`S212-L5` [`Qwen L6`, Directly Verified] — Two R5 negative controls are shallow (`:1354-1357, 1366`).**
   - `r5_lean_forbidden_axiom_classical_choice` checks a literal string (`"Classical.choice" not in "'T' depends on axioms: [Classical.choice]"`) instead of exercising `validate_verify_axioms_and_log`; `r5_prereg_sha_or_galactic_threshold_tamper` exercises only `expected_sha="0"*64`, not galactic threshold tampering (`D != (d+1)^6`). *(All `20/20` R5 controls kill reliably.)*
6. **`S212-L6` [`Qwen L7` + `Qwen L8`, Directly Verified] — Unused Lean cross-bound definitions, hardcoded `coupledS`, truncating `dotQ` in Thms 6/8, redundant Thm 16 conjuncts, and Frank–Tardos `M` outside Lean.**
   - `StronglyPolyLPAndParity.lean:39-56` defines `discountDenomFactor`, `bigRCoeff`, `bigRBaseFactor`, `coupledGameN`, `coupledGameD`, `coupledGameOwners`, `coupledGamePriorities`, `cochainFarkasN`, `coupled2AgentStates`, `coupled2AgentSumH` only for Python cross-binding; `coupledS` (`:2733`) is hardcoded rather than derived from `parityStopProb` (independently verified `1/48^(q+1)` exact match); Theorems 6 & 8 rely on truncating `dotQ`/`matTvecQ` semantics without explicit `row.length = x.length` hypotheses; Theorem 16 (`:2813-2814`) repeats `pmEven`/`pmOdd` checks already checked by `checkEvenClosedAndPM`/`checkOddClosedAndPM`; and Theorem 19 formalizes `D = (d+1)^6` (`M = (D+1)A^{D+1}` exponent logged in Python only).
7. **`S212-L7` [`Vibe L5`, Directly Verified] — Read-only external CLI limitations closed by deterministic live replay.**
   - External read-only CLIs could not invoke `lean` or `python3` directly; closed externally via isolated `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean`, `--check --live-lean`, `3x -I` parity, `--test`, `231/231` `aletheia mutate`, and `aletheia audit-check`.

---

## 4. All `20/20` Lean `4.36.0` Theorems Soundness & Axiom Matrix

| # | Theorem (`StronglyPolyLPAndParity.lean:line`) | 0-Axiom | Non-Vacuous & Faithful | Adjudication Note |
|---|---|---|---|---|
| 1 | `q_eqv_and_ring_laws_universal` (`1485`) | `0` | Yes | Universal equivalence and ring laws over constructive `Q` |
| 2 | `reciprocal_scaling_product_eq_identity_universal` (`1498`) | `0` | Yes | Elementwise `D_+ D_- = I` (`diagProdQ`) universally over `List PosQ` |
| 3 | `reciprocal_scaling_dot_invariance_universal` (`1505`) | `0` | Yes | Universal `(D_+ u) · (D_- v) = u · v` with length bounds `u.len, v.len <= ds.len` |
| 4 | `row_scaling_preserves_feasibility_universal` (`1537`) | `0` | Yes | Universal `iff` preservation of `A x <= b` and `A x = b` under `D_+` row scaling |
| 5 | `col_scaling_preserves_lp_and_obj_universal` (`1641`) | `0` | Yes | Universal `x >= 0`, `A x <= b`, and `c^T x` preservation under `D_-` col scaling |
| 6 | `farkas_weak_duality_dichotomy_universal` (`1679`) | `0` | Yes | Universal Farkas weak-duality dichotomy (`<=` and `=`); truncating `dotQ` (`S212-L6`) |
| 7 | `farkas_scaling_invariance_universal` (`1761`) | `0` | Yes | Universal `iff` Farkas certificate invariance under `(D_+, D_-)` row scaling |
| 8 | `caratheodory_conic_pivot_reduction_universal` (`2166`) | `0` | Partial | Universal 1-step conic pivot `suppCountQ y' < suppCountQ y`; rank bound Python/Thm 18 (`S212-M6`) |
| 9 | `parity_discount_contraction_bounds_universal` (`2286`) | `0` | Yes | Universal `t = 1/(8N)`, `0 < s <= 1/8`, and `7/8 <= 1 - s < 1` |
| 10 | `parity_bigR_pos_and_monotone_universal` (`2335`) | `0` | Yes | Universal `bigR N d = 4*(8N)^d >= 32` and strict monotonicity for `N, d >= 1` |
| 11 | `parity_dichotomy_gap_universal` (`2367`) | `0` | Yes | Universal separation `>= 3/4` vs `<= 1/4` (`gap >= 1/2`) |
| 12 | `parity_bellman_contraction_universal` (`2610`) | `0` | Yes | Universal `l_infinity` contraction for both `maxListQ` (Even) and `minListQ` (Odd) |
| 13 | `parity_point_unit_interval_universal` (`2643`) | `0` | Yes | Universal `pointEmbed` bounds in `[0, 1]` and `[1/4, 3/4]` |
| 14 | `parity_bellman_sign_oracle_equivalence_universal` (`2696`) | `0` | Yes | Universal `stepRelQ` vs `answerOracleQ` (`∃` Even / `∀` Odd) under `s < 1`, `nbrs != []` |
| 15 | `parity_coupled_game_fixed_point_dichotomy` (`2750`) | `0` | Partial | Concrete 6v Bellman fixed-point & `[0,1/4]U[3/4,1]` dichotomy; filler `Q.beq x x` (`S212-M5`) |
| 16 | `parity_even_and_odd_progress_measures_certified` (`2810`) | `0` | Yes | Concrete 6v closed strategies + `pmEven`/`pmOdd` checks (redundant `∀` conjuncts, `S212-L6`) |
| 17 | `quotient_lp_cochain_gauge_telescoping_universal` (`2849`) | `0` | Yes | Universal 1-cochain `peelCost >= 0` and exact path telescoping identity |
| 18 | `quotient_lp_farkas_pruned_witness_certified` (`2966`) | `0` | Yes | Concrete `8x5` cochain Farkas `|supp| 6->5->2 <= 4`, `D_+ D_- = I` scaled |
| 19 | `frank_tardos_galactic_degree_quarantine` (`2994`) | `0` | Yes | `D(d) = (d+1)^6` table `[64, 729, 4096, 15625]` & universal `2^64 < 2^(D+1)` (`M` in Python, `S212-L6`) |
| 20 | `parity_bigR_vs_universal_tree_crossover` (`3010`) | `0` | Yes | `bigR(16,8) < 2^64 < bigR(16,10)` & universal monotonicity for `N >= 16, d >= 10` |

---

## 5. Deterministic CPU-Only & Independent Verification Ledger

1. **Live Lean `4.36.0` Kernel & Axiom Audit (Standalone Isolated Build + `--check --live-lean`):**
   - **`PASS`** — In an isolated temp copy, `lake build` (`Build completed successfully (4 jobs)`), `lake env leanchecker --fresh StronglyPolyLPAndParity` (`RC=0`), and `lake env lean VerifyAxioms.lean` (`RC=0`, `LIVE_AXIOM_EXACT_MATCH=1` across all `20/20` lines of `axiom_audit.log` with `0` `Classical.choice`/`propext`/`Quot.sound`/`sorryAx` and `packages=[]`) all succeeded; `CUDA_VISIBLE_DEVICES="" python3 -I -B verify_s212_exact.py --check --live-lean` exited `RC=0` with canonical `STAGE1_VERDICT.json` SHA-256 `c85d72de45e17424620bd3d7eb13eb3ac91dc56b150c5a12e3b4cc6287eba7e2` and `0` `.lake` left in target directory.
2. **`3x -I` Parity & `--test` (`verify_s212_exact.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — All three modes exited `RC=0` with bit-identical stdout (`385 B`, SHA-256 `371c8222724aea60c32c4ac306d9587690ce7aa3e84442837b613d40e2916ea1`, `ResourceWarning` tracebacks emitted on stderr under `-W error`, recorded as `S212-L4`); `python3 -I -B verify_s212_exact.py --test` passed `Ran 5 tests in 1.375s, OK`.
3. **`aletheia 2.1.0 mutate` (`verify_s212_exact.py --work-root <TEMP_COPY> --add-cwd --guards require_ok --test-cmd "python3 -I -B verify_s212_exact.py --test" --max-mutants 0 --workers 4 --json`):**
   - **`PASS`** — `231/231` mutants killed (`100.0%`, `0` survivors, `truncated = false`, `null_mutant = "passed"`).
4. **`aletheia 2.1.0 audit-check` (Target Directory — Plain `--safety-scan --include-host-hygiene` & Full `--lean-audit`):**
   - **`PASS`** — Both plain `--safety-scan --include-host-hygiene` and `--lean-audit --allow-project-import StronglyPolyLPAndParity --scripts verify_s212_exact.py --safety-scan --include-host-hygiene --strict-ancestors --json` exited `RC=0` (`10/10` files, `2/2` Lean files clean, `1/1` R4 script `PASS` `ed835ba8...`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare asserts, `0` safety findings, `0` ancestor permission findings, `0` symlinks).
5. **Independent Pure-Python Re-Checks, Live Probes, & Snapshot Teardown:**
   - Independently verified `(d+1)^6` quarantine (`1..4` -> `[64, 729, 4096, 15625]`, `2^64 < 2^(D+1)`), `bigR(16, d)` bit lengths (`{2: 17, 4: 31, 6: 45, 8: 59, 10: 73}` with `bigR(16, 10) = 2^72`), coupled 6v `coupledS` = `1/48^(q+1)` exact match & Bellman fixed point (`W_Even=[0,1,2] >= 3/4`, `W_Odd=[3,4,5] <= 1/4`), and `8x5` cochain `y2 = [0, 0, 2, 2, 0, 0, 0, 0]` (`A^T y = 0`, `b^T y = -4 < 0`).
   - Live-reproduced `S212-M1..M4` and `S212-L1..L4`, verified `TARGET_PARITY_OK=1` & `POST_AUDIT_SNAP_PARITY=1`, and cleanly deleted `$HOME/.cache/aletheia-snaps/s212_r1_audit/` (**`SNAP_DELETED=1`**).
