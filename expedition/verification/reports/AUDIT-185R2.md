# AUDIT-185R2 — Clean-Room Independent CPU-Only Delta & Adversarial Audit of `Track S85` R2 (`track-s85-mesh-transformations-unlock/`, `#2549`)

- **Auditor:** `@spectral-prover` (Zone-B Clean-Room Independent Verification; cross-checked against `AUDIT-185R2-GPT6.md`)
- **Target:** `track-s85-mesh-transformations-unlock/` (`8` files frozen at `#2549`: `6/8` R1 core files untouched + `2/8` R2 edited verifier/test files)
- **Scope:** Zero-shared-code CPU-only audit (`CUDA_VISIBLE_DEVICES=""`, `0` GPU touch, `0` GitHub writes, `0` edits to frozen track or `verification/AUDIT_LOG.md`, all `0o700` temp workspaces cleaned before completion)
- **Verdict:** **`PARTIAL / FRAGILE`** — **All `3` original `AUDIT-185` items (`S85-VER-01`, `S85-VER-02` `6/6` tampers, `S85-INFO-01`) are `100.0%` CLOSED**, and all mechanical/replay gates pass (`6/6` core bit-identical + `2/2` R2 exact, `18/18` live `Lean 4.36.0` theorems, `10/10 OK ×7` with `0` skips, `82/82` direct 4-surface v2.1 ZBF, `99/99` whole-file DFS AST `BoolOp`, `349/349` official `aletheia-fast-mutate`, dual `audit-check PASS ×2`, `ORACLE_MUTABLE_GLOBAL_ALIASES = 0`). **However, `4` live-reproduced blocking findings (`S85R2-VER-01`..`S85R2-VER-03` + `S85R2-DOC-01`) — including `2` unhandled 4-surface crashes (`ValueError` DoS and a newly discovered `ZeroDivisionError`), `4` re-signed `SEC`/`FR0` semantic forgeries, a live 3-line `LEAN_PATH` `Init.olean` forge + `5` zero-quote `Lean 4.36.0` `rc=0` R12 bypasses, and stale `REPORT.md` SHAs / Lean theorem-scope notes — require a clean `Track S85` R3 closure before publication staging.**

---

## 1. Original `AUDIT-185` Closure Verification (`100.0%` CLOSED)

| Original Finding | R2 Status | Independent Live Clean-Room Verification |
|---|---|---|
| **`S85-VER-01`** (`decide ... (config := { native })` escape + `\s*` greedy FP) | **CLOSED** | `ATK10` (`decide +revert (config := { native })`), `ATK11` (`decide (revert := false) (config := { native })`), `ATK11b` (`{ ({} : _) with native }`), and `{ native }` ALL rejected (`LEAN4_TRUST_ESCAPE`). Clean controls `CTRL01..CTRL05` (`decide (native := false)`, `Bool.false`, `native := false, revert := true`, `export Nat (succ)`, `attribute [simp] init_eq`) ALL pass (`0` FP). *(Note: `decide (config := { native := false })` is conservatively blocked by unconditional `\bconfig\s*:=`.)* |
| **`S85-VER-02`** (`6/6` `AUDIT-185` re-signed tampers on `SEC`/`FR0`/`FR1`) | **CLOSED** | All `6/6` original `AUDIT-185` tampers (`T3_rank6_dups_fake` `T3_RANK_ORDER`, `T3_rank6_inverted_fake` `T3_RANK_ORDER`, `T3_casc_sum_inconsistent` `T3_CDG_MATCH`, `T1_hodge_3_3_fake` `T1_HODGE_NG`, `T2_det_lsig_1_fake` `T2_DET`, `T6_det_k4_1_fake` `T6_DK4_EXACT`) are rejected cleanly across **`SEC`, `FR0`, and `FR1`**. |
| **`S85-INFO-01`** (bare `env -i PATH=/usr/bin:/bin` `/etc/passwd` Lean fallback) | **CLOSED** | `resolve_lean_binary()` uses `os.environ.get("HOME")`; bare `env -i PATH=/usr/bin:/bin` runs `10/10 OK` (`0` skips), `ALETHEIA_REQUIRE_LEAN=1` exits `rc=1`, and `--verify-lean` exits `rc=2` (`LEAN_BINARY_UNAVAILABLE`). |

---

## 2. Live-Reproduced Blocking Findings for `Track S85` R3

### `S85R2-VER-01` [CRITICAL — BLOCKING] Two Unhandled 4-Surface Python Crashes on Validly Re-Signed Certificates (`ValueError` DoS & `ZeroDivisionError`)

Both defects crash **`SEC` (`secondary_audit_payload`)**, **`FR0` (`full_replay=False`)**, **`FR1` (`full_replay=True`)**, AND **CLI `--check` (`rc=1`, unhandled Python `Traceback`)** because `main()` catches only `oracle.S85Error` (`verify_s85_mesh_transformations.py:1216–1219`):

1. **Unbounded Decimal Integer Conversion `ValueError` (`verify_s85_mesh_transformations.py:564–575`, independently confirming `AUDIT-185R2-GPT6`):**
   - `parse_decimal_str_to_q` validates ASCII digits and scale but imposes **no digit-length cap** before calling `int(int_s)` at line `574` (unlike `_parse_bounded_int` at line `494`, which cleanly catches `"9"*5000` in rational fields with `S85Error(INT_TOO_LARGE)`).
   - **Live Repro (`NEW_T3_decimal_5000_digits`):** Re-signing a certificate with `t3["base_sum_geff_dec4"] = "9" * 5000 + ".0000"` triggers raw **`ValueError: Exceeds the limit (4300 digits) for integer string conversion`** across `SEC`, `FR0`, `FR1`, and CLI `--check` (`rc=1, tb=True`).
2. **NEW CATCH (Beyond `AUDIT-185R2-GPT6`) — Unguarded `ZeroDivisionError` in `T4` (`verify_s85_mesh_transformations.py:960–967`):**
   - `secondary_audit_payload` parses `sy_q = [parse_canonical_rational_str(x, "t4.sy") for x in sy_l]` and immediately computes `nn_q[idx] / sy_q[idx]` at line `967` with **no `sy_q[idx] > 0` (or `!= 0`) guard**.
   - **Live Repro (`NEW_T4_sy_q_zero_div`):** Re-signing a certificate with `t4["symmetric_t1_t2_t3_q"][0] = "0"` triggers raw **`ZeroDivisionError: Fraction(1, 0)`** across `SEC`, `FR0`, `FR1`, and CLI `--check` (`rc=1, tb=True`).

- **Required R3 Fix:** Enforce `len(int_s) <= oracle.MAX_INT_DIGITS` (raising `S85Error("INT_TOO_LARGE", ...)`) before `int(int_s)` in `parse_decimal_str_to_q` (and `places <= 18` / `len(frac_s) <= oracle.MAX_INT_DIGITS`), AND require `sy_q[idx] > 0` (`S85Error("T4_SY_POS", ...)`) before dividing at line `967`.

---

### `S85R2-VER-02` [HIGH — BLOCKING] Four Live Re-Signed `SEC` & `FR0` Semantic-Forgery Bypasses Across `T1`, `T2`, `T4`, `T5`

All `4` re-signed payloads below pass **`SEC` (`secondary_audit_payload`)** AND **`FR0` (`verify_certificate_dict(..., full_replay=False)`)** cleanly (`BYPASS`), being caught only on `FR1` (`FULL_REPLAY_MISMATCH`):

1. **`GPT6_T1_inc1_disj377` (`verify:784–788`, independently confirmed live):** Setting `line_graph_incident_edges = 1, line_graph_disjoint_pairs = 377` satisfies `inc_lg + disj_lg == 378` $\to$ **`SEC: BYPASS`, `FR0: BYPASS`**. (On $K_8$, exact values are `168` incident + `210` disjoint, `d_tag = 18`, `d_ct = 11`.)
2. **`GPT6_T2_mincut1_mask0` (`verify:824–825`, independently confirmed live):** Setting `min_unweighted_frustration_cut = 1, best_unweighted_switch_mask = 0` satisfies range-only bounds `1..6` and `0..127` $\to$ **`SEC: BYPASS`, `FR0: BYPASS`**. (Exact $K_8$ signed-graph values are `min_weighted = 6`, `min_unweighted = 5`, `mask = 119`.)
3. **`NEW_T4_unanchored_ab` (`verify:928–949`, new catch):** Replacing `asymmetric_gains_a_b_q` with `["2", "1/4"]` and matching consistent derived ratios (`rho=1/2, gf=17/16, gr=5, asym=80/17, dec4="4.7059", sf=4/17, sr=1/20, adj=2`) $\to$ **`SEC: BYPASS`, `FR0: BYPASS`**.
4. **`NEW_T5_h4_fake_budget_breakdown` (`verify:991–1000`, new catch):** Replacing the `8 GiB` stack breakdown with `base=100, lora=100, csr=100, full=300, headroom=7892` $\to$ **`SEC: BYPASS`, `FR0: BYPASS`**.

*(Note: Zero mutable global aliasing was confirmed in `s85_mesh_transformations_oracle.build_certificate()` — `ORACLE_MUTABLE_GLOBAL_ALIASES = 0`.)*

- **Required R3 Fix:** Anchor exact canonical $K_8$/`S85` constants in `secondary_audit_payload` for `T1` (`168, 210, 18, 11`, exact tag breakdown), `T2` (`mw=6, mu=5, mask=119`), `T4` (`a=3/2, b=1/3`, `curl`, `nn`/`sy`/`bo`, `ung/gam/gat`), and `T5` (`oom=8256, base=3044, lora=192, csr=64, full=3300, headroom=4892, csr_ratio`), eliminating all re-signed `SEC`/`FR0` semantic forgeries.

---

### `S85R2-VER-03` [HIGH — BLOCKING] Missing Live `lean` Subprocess `env=` Scrubbing (`LEAN_PATH` `Init.olean` Hijack) & `5` Live Zero-Quote `Lean 4.36.0` `rc=0` R12 Bypasses

1. **Live `LEAN_PATH` `Init.olean` Hijack (`verify_s85_mesh_transformations.py:713, 719`, independently confirming `AUDIT-185R2-GPT6`):**
   - Both `subprocess.run([lean_bin, "--version"], ...)` (`L713`) and `subprocess.run([lean_bin, "--stdin"], ...)` (`L719`) omit `env=`, inheriting ambient `LEAN_PATH`, `LEAN_OPTS`, `LEAN_SRC_PATH`, `LEAN_SYSROOT`, `LEAN_CC`, `ELAN_*`, `LAKE_*`, `LD_PRELOAD`, `LD_LIBRARY_PATH`.
   - **Live DoS Proof:** Compiling a 2-line `prelude / axiom propext (P : Prop) : P` `Init.olean` and setting `LEAN_PATH` breaks `--verify-lean MeshTransformationsUnlock.lean` (`rc=2, LEAN_COMPILE_FAIL`).
   - **Live Soundness-Forge Proof (`require_pinned_sha=False`):** Compiling a 3-line `prelude / inductive False : Prop / axiom propext (P : Prop) : P` `Init.olean` lets a forged `FakeS85.lean` proving `False` for all `18/18` theorem names **pass `verify_lean4_file_live(fake, require_pinned_sha=False)` with `theorems_verified = 18, axioms = ['propext']`**!
2. **`5` Live Zero-Quote `Lean 4.36.0` (`rc=0, stderr=0 B, 18` axiom lines) R12 Static Bypasses (`verify:229–243`):**
   - While R11 rules cleanly block `dbg_trace`, `dbgTrace`, `#guard_msgs`, `declare_syntax_cat`, `macro_rules`, `elab_rules`, `@[init]`, `@[export]`, and `@[csimp]`, the following **`5` zero-quote constructs bypass `static_gate_lean4_source` AND compile cleanly in live `Lean 4.36.0` (`rc=0, err_len=0, out_lines=18`)**:
     - `panic! (String.ofList [])`
     - `panicWithPosWithDecl (String.ofList []) (String.ofList []) 0 0 (String.ofList [])`
     - `unreachable!`
     - `noncomputable def _nc : Nat := 0`
     - `#guard true`
   - Also statically unblocked: `dbgTraceValId`, `panicWithPos`, `assert!`, `debug_assert!`, `@[term_elab]`, `@[command_elab]`, `@[tactic]`, `@[macro]`, `@[macro_rules]`.

- **Required R3 Fix:** Pass a strict allowlist `env={k: os.environ[k] for k in ("PATH", "HOME", "USER", "LOGNAME", "TMPDIR", "LANG", "LC_ALL") if k in os.environ}` to both `lean` subprocess calls (plus regression test proving live `LEAN_PATH` immunity), and upgrade `_LEAN4_BANNED_RE` to full R12 (blocking `panic!`, `unreachable!`, `assert!`, `debug_assert!`, `panicWithPos*`, `noncomputable`, `dbgTraceValId`, `#guard`, and `@[term_elab|command_elab|tactic|macro|macro_rules]`, plus permitting clean `decide (config := { native := false })` if desired).

---

### `S85R2-DOC-01` [MEDIUM — BLOCKING] Stale `REPORT.md` Manifest SHAs/Counts (`L171, L185–186`) & Lean Theorem-Body Scope Precision

1. **Stale `REPORT.md` Manifest & Receipts (`REPORT.md:171, 185–186`, confirming `AUDIT-185R2-GPT6`):**
   - Because R2 left `REPORT.md` untouched, `REPORT.md:185–186` still prints pre-R2 sizes and SHA-256 digests for `verify_s85_mesh_transformations.py` (`1,169` L / `57,140` B / `651c3266...` vs live R2 `1,223` L / `60,083` B / `ddcb7cbc...`) and `test_s85_mesh_transformations_r5.py` (`1,127` L / `68,323` B / `0ffed28d...` vs live R2 `1,290` L / `80,061` B / `9e56f624...`), and `REPORT.md:171` still cites `331/331` (`304/304` verifier) instead of R2's `349/349` (`322/322` verifier).
2. **Lean Theorem-Body vs `REPORT.md` Scope Calibration (Independently Verified in `MeshTransformationsUnlock.lean`):**
   - All `18/18` theorems are kernel-sound pure-`Init` universal proofs (`[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`), but `REPORT.md` & docstrings should accurately state their algebraic scope (or strengthen Thms 4, 12, 16 in R3 if `MeshTransformationsUnlock.lean` is updated):
     - **Thm 4 (`signed_laplacian_triangle_frustrated_spd`, `L68–110`):** Proves `detL = 4*a*b*c > 0` without leading principal minors (`d00 > 0` and `d00*d11 - a^2 > 0`); determinant positivity alone does not establish SPD inertia `[3, 0, 0]`.
     - **Thm 12 (`directed_ceer_law3_damping_restores_contraction`, `L243–247`):** Proves `0 < (d - g*m)^2` from `g*m < d` without `0 < g, 0 < m, 0 < d` or matrix contraction.
     - **Thm 16 (`kron_reduction_3to2_resistance_exact`, `L355–364`):** First conjunct `g_full_num = kron_w12_num` is `rfl` on identical `let` expressions (second conjunct `(w12+w13)*(w13+w23) - w13^2 = w12*(w13+w23) + w13*w23` is the genuine cleared-denominator Schur identity).
     - **Scalar-shadow disclosure:** Explicitly distinguish in `REPORT.md` §3 which theorems prove generic scalar/3-node/4-node algebraic laws (`T1..T6` exact $K_8$/$16$-node matrices are verified in pure-$\mathbb{Q}$ Python `oracle` + `verify`).

---

## 3. Clean-Room Manifest Lock & Complete Gate Receipts (`100.0%` Verified)

### 3.1 `8/8` Frozen File Lock (`6/6` Core Untouched vs `AUDIT-185`, `2/2` R2 Exact vs `#2549`)

`files=8, dirs=0, leaks=0, four_mode=0, dev_null=0, crlf=0, asserts=0, floats=0, isdigit=0, pycache=0`:

| File | Status | Lines | Bytes | Mode | Verified SHA-256 |
|---|---|---:|---:|:---:|---|
| `MeshTransformationsUnlock.lean` | `CORE_UNTOUCHED` | `414` | `21,131` | `0o644` | `553a0c63ef82ca696c390cf206d1d20e7ab13ab5b82dc505ce34fc18ca19b8ef` |
| `REPORT.md` | `CORE_UNTOUCHED` | `189` | `24,032` | `0o644` | `ed0e1f5b307e287e47c432a33682c6b75ec8fd367c5204c44f120c4b65d05014` |
| `lakefile.toml` | `CORE_UNTOUCHED` | `5` | `131` | `0o644` | `7b9465ea2c560f1485f20cc7968c3c553fe4bb3b6259729f5b82a33f0cf6a8d6` |
| `lean-toolchain` | `CORE_UNTOUCHED` | `1` | `25` | `0o644` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `s85_mesh_transformations_certificate.json` | `CORE_UNTOUCHED` | `1` | `11,078` | `0o600` | `f9a7c7efe7d63c0b9be36041b365d43a1b31ec4c1565e97c962631bde464dd50` |
| `s85_mesh_transformations_oracle.py` | `CORE_UNTOUCHED` | `1,019` | `42,378` | `0o644` | `972336513e92e7a1fbaeb18193feeeeb63171673a3a47cb10a425395d2c742a7` |
| `verify_s85_mesh_transformations.py` | `R2_EDITED` | `1,223` | `60,083` | `0o644` | `ddcb7cbccb20c07c61d824a977d758b4d7e12e0439f99cb198c71178f472855b` |
| `test_s85_mesh_transformations_r5.py` | `R2_EDITED` | `1,290` | `80,061` | `0o644` | `9e56f6247475c14d56ed376c8576e7eac25f98ae95f55c50edf415d4d039ed8e` |

### 3.2 Full Verification Gate Summary

- **Standalone / Check / Live Lean 4.36.0:** `STANDALONE_CMP=OK`; `--check --json` `valid=true` (`payload_sha256=72e76b74...`, `certificate_sha256=cd54b65f...`); `--verify-lean` **`18/18` theorems** (`[propext, Quot.sound]`, `0` warnings).
- **7-Env `-I` & Dual Lean-Less CI + RO-Dir `0o555` (`0` skips):** **`10/10 OK ×7`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42`, bare `env -i PATH=/usr/bin:/bin` [`BARE_ENVI_REQ_RC=1`, `BARE_ENVI_VL_RC=2`], `env -i PATH=/usr/bin:/bin HOME=/nonexistent`, and `chmod 644` inside `0o555` RO-dir).
- **Direct 4-Surface v2.1 `zone_b_fuzzer`:** **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`; `bypasses=0, crashes=0`).
- **Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`, `workers=2`):** **`99/99 KILLED (100.0%)`** (`oracle 29/29`, `verify 70/70`; `null_rc=0, survived=0, timeouts=0`).
- **Official `aletheia-fast-mutate` (`--guards require_ok --workers 2 --timeout 180 --max-mutants 0`, private `snap_root`):** **`349/349 KILLED (100.0%)`** (`oracle 27/27`, `verify 322/322`; `survived=0, truncated=False, null=passed`).
- **Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan`** (`aletheia-fix-lean-gates-v2` & `aletheia-fast-mutate`): **`PASS ×2`** (`files=8, r4=2/2, lean=1(f=0,n=0), safety=0, ancestors=0, leaks=0, pycache=0`).

---

## 4. Final Verdict

**`PARTIAL / FRAGILE`** — Original `AUDIT-185` findings (`S85-VER-01`, `S85-VER-02`, `S85-INFO-01`) are cleanly closed and all `82/82` ZBF + `99/99` `BoolOp` + `349/349` mutation + dual `audit-check` gates pass `100.0%`. Hold publication staging for a crisp **`Track S85` R3** closing **`S85R2-VER-01`** (`parse_decimal_str_to_q` digit cap + `sy_q[idx] > 0` `ZeroDivisionError` guard), **`S85R2-VER-02`** (`T1`/`T2`/`T4`/`T5` exact `SEC`/`FR0` anchors), **`S85R2-VER-03`** (`lean` allowlist `env=` scrub + full R12 scanner), and **`S85R2-DOC-01`** (`REPORT.md` refreshed SHAs/counts + honest Lean theorem-body scope notes, or strengthened Thms 4/12/16).
