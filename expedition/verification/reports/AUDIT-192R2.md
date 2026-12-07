# Clean-Room Independent R2 Delta Audit Report — `AUDIT-192R2` (`Track S92` R2: Raw-Arabic `K_12` Cross-Treatise Scientific Mesh)

- **Audit ID:** `AUDIT-192R2` (Delta Sign-Off on `Track S92` R2, `#2479`, following prior `AUDIT-192` `#2441` and independent cross-check of `#2512`)
- **Target Track:** `track-s92-raw-arabic-scientific-mesh/` (`TRACK-S92-RAW-ARABIC-SCIENTIFIC-MESH`, schema `s92-raw-arabic-scientific-mesh/v1`)
- **Auditor Role:** `torus-telemetry` (strict clean-room independent verification, zero shared oracle/verifier code, strictly read-only on target track & primary datasets, CPU-only, `0` GPU touch, `0` GitHub writes/pushes)
- **Overall Verdict:** **`PARTIAL / FRAGILE`**
  - **Prior `AUDIT-192` Items Confirmed Closed (`100%`):**
    - **`S92-VER-01` (`F01–F14`):** All **`14/14`** re-signed semantic forgeries from `AUDIT-192` are now cleanly rejected across **`SEC`**, **`FR0`**, and **`FR1`** with typed `S92VerifyError` codes (`0/14` bypasses).
    - **`S92-NOTE-02`:** `verify_datasets_on_disk` now enforces `O.EXPECTED_ANCHOR_FILE_SHA256` by default (`check_anchor_pin=True` -> `ANCHOR_FILE_SHA_MISMATCH`) and validates internal `anchor_sha256` when `check_anchor_pin=False` (`ANCHOR_INTERNAL_SHA_MISMATCH`).
    - **`S92-NOTE-01` (R10 subset):** `dbg_trace`, `ofReduceNat`, `mkSorry`, `bv_decide`, `notation`, `prefix`, `infix*`, `postfix` are now blocked in `BANNED_LEAN_TOKENS`.
  - **New Blocking Findings Uncovered in Clean-Room R2 Delta (`3` High-Severity Verifier Findings — `S92-R2-01`..`S92-R2-03`):**
    1. **`S92-R2-01` [HIGH] — Live 4-Surface Unhandled `TypeError` Crash + Type-Confusion Bypass (`verify_s92_raw_arabic_mesh.py:553`):** `"bayt-al-hikma" in nov["prior_art_n0"]` never checks `type(...) is str`. A canonical, re-signed certificate with `"prior_art_n0": null` (`C01`) or `12345` (`C02`) **crashes ALL FOUR surfaces (`SEC`, `FR0`, `FR1`, AND CLI `--check`, exiting `rc=1` with a raw Python `TypeError` traceback instead of typed `S92VerifyError` `rc=2`)**; `"prior_art_n0": ["bayt-al-hikma"]` (`C04`) or `{"bayt-al-hikma": 1}` (`C03`) **bypasses `SEC` & `FR0`**.
    2. **`S92-R2-02` [HIGH] — `9` Extended Re-Signed Semantic Forgeries (`F15–F23`) Bypass BOTH `SEC` & `FR0` (`verify_s92_raw_arabic_mesh.py:670–1003`):** Includes **`F15`** — sign-flipping Track S92's headline heterogeneous English silo-cut collapse from `-85.0739%` to **`+163.3451%` GAIN** (`overall=-1.633451`, `within=-2.551631`, `cross=-1.410201`) while passing every `SEC`/`FR0` check — plus out-of-bounds retentions (`"5/1"`, `"-1/1"`), impossible $p$-values (`"-999.000000"`), broken local $R^2$ lift reversal (`4.000000 > 1.690203`), disconnected uniform-thinning retentions, background loss `999.000000`, renamed variant keys, `docs=1 / disciplines=6`, and `vocab_raw > token_count`.
    3. **`S92-R2-03` [HIGH] — Live `Lean 4.36.0` R11 Escapes (`6/6` `dbg*` FFI + `panicWithPosWithDecl`) & Ambient `LEAN_PATH` `Init.olean` Hijack (`verify_s92_raw_arabic_mesh.py:77–137, 1176–1183`):** All `5` R11 `Init.Util` camelCase C-FFI debug primitives (`dbgTrace`, `dbgTraceVal`, `dbgTraceIfShared`, `dbgSleep`, `dbgStackTrace`, plus `_root_.dbgTrace` and `panicWithPosWithDecl`) compile live (`lean_rc=0`, `stderr=0 B`, zero quotes, clean `#print axioms`) — both in `def` AND inside `theorem ... := rfl` — and **pass BOTH `scan_lean_source` AND `verify_lean_proof(..., check_pin=False)` (`E2E_PASS`)**. `init` and `builtin_init` are also absent from `BANNED_LEAN_TOKENS`. Moreover, `verify_lean_proof` (`L1176–1183`) inherits ambient `LEAN_PATH`, allowing a compiled 3-line `prelude` `Init.olean` to hijack `Init` and make `verify_lean_proof(..., check_pin=False)` return `True` (`E2E_PASS`) on a forged file (and DoS `check_pin=True`). *(Empirically verified: `Lean 4.36.0` `lean --stdin` ignores `LEAN_OPTS`, though stripping both `LEAN_PATH` and `LEAN_OPTS` is trivial.)*
  - **Scope & Report Precision Notes (`S92-R2-04`, Non-Blocking on Verifier, Advisable for Formal Alignment):** Independent cross-check of `#2512` confirms `RawArabicHigherOrderMesh.lean:297` (`rasm_lift_reversal_criterion`) echoes hypothesis `hrev` verbatim as its second conjunct (while its first conjunct `null_r < null_m` is a genuine proof by contradiction), Theorems 13–15 (`L198–260`) formalize scalar `Nat` / 2-edge series-branch inequalities rather than graph-Laplacian $C_{\mathrm{eff}}(rG) = r C_{\mathrm{eff}}(G)$ cited in `REPORT.md:92`, and frozen `REPORT.md:23,25` contains `6` minor (`0.0001–0.0199 pp`) same-lemma rounding typos relative to the exact pure-$\mathbb{Q}$ certificate.
  - **All Core Empirical Math, Freeze Lock, Multi-Env CI, ZBF, Mutate (`362/362`), AST `BoolOp` (`95/95`), & Dual `audit-check` Verified `100.0%`:** Every frozen file, on-disk dataset SHA (`26/26`), live `Lean 4.36.0` build (`18/18` theorems), `7/7 OK ×8 (0 skips)`, direct `82/82` v2.1 ZBF, `362/362` official `aletheia-fast-mutate`, `95/95` AST `BoolOp`, and dual `audit-check PASS ×2` passed cleanly.

---

## 1. Untouched Core Freeze Lock & R2 Manifest (`10/10` Exact SHA Match)

Verified live on disk before and after audit (`FILES = 10`, `DIRS = 0`, `PYC = 0`, `LAKE = 0`, `LEAKS = 0`, `FOUR_MODE = 0`, `DEV_NULL = 0`, `CRLF = 0`, `ASSERTS = 0`, `PROD_FLOATS = 0`, `TEST_FLOATS = 0`, `ISDIGIT = 0`):

| File | Role | Bytes | Mode | Verified SHA-256 | Lock Status |
|---|---|---:|---|---|---|
| `RawArabicHigherOrderMesh.lean` | Core | `12,250` | `0o644` | `2953405d9b4671a59333ae65909132c137605cbc4969ed6167b078495295fc23` | **Untouched vs `AUDIT-192`** |
| `lakefile.toml` | Core | `187` | `0o644` | `f4cccdd80678ecc5aa12fdc85f19ab8eee1f784f49c514c76b6329c7d24fcf40` | **Untouched vs `AUDIT-192`** |
| `lean-toolchain` | Core | `25` | `0o644` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | **Untouched vs `AUDIT-192`** |
| `s92_raw_arabic_capture.py` | Core | `39,451` | `0o644` | `e6352023c81dc7dd050f46d0a0438716a7c77233d0f8cc378e9c7ebf0d3f1e41` | **Untouched vs `AUDIT-192`** |
| `s92_raw_arabic_anchor.json` | Core | `60,436` | `0o600` | `eeffe3c912d8f4037b5e04cfc06abbe6fd9145802ca9009ac0a2ae184621db89` | **Untouched vs `AUDIT-192`** |
| `s92_raw_arabic_mesh_oracle.py` | Core | `42,149` | `0o644` | `d0b8c3dbe0024d34c3aab70602416fd0d430f940116096f46e9ab2eca0af412c` | **Untouched vs `AUDIT-192`** |
| `s92_raw_arabic_mesh_certificate.json` | Core | `26,339` | `0o600` | `294e26e91bfa8cae6c3e48c44a8e9acea37404932eaf4855c05f2e8eaad0738b` | **Untouched vs `AUDIT-192`** |
| `REPORT.md` | Core | `20,148` | `0o644` | `856ed7187ed10a81af091aa297c751a502bfd769e73b3411fcdb1cac623d6ae2` | **Untouched vs `AUDIT-192`** |
| `verify_s92_raw_arabic_mesh.py` | **R2 Edit** | `59,188` | `0o644` | `4ad634b2f7f8df819fdaa0a3614ee87bb4532beddf725b79b63ba9371899aac6` | **Exact vs `#2479`** |
| `test_s92_raw_arabic_mesh_r5.py` | **R2 Edit** | `67,493` | `0o644` | `e1217f4f358834b71c552832d98da1b6bb2b2c9c886371cea548b31b8be62325` | **Exact vs `#2479`** |

---

## 2. `AUDIT-192` Closure Verification (`S92-VER-01` `F01–F14` & `S92-NOTE-02` Closed)

### 2.1 Original `F01–F14` Re-Signed Semantic Forgery Regressions (`14/14` Rejected Across `SEC`, `FR0`, `FR1`)

Every single re-signed forgery from `AUDIT-192` (`F01–F14`) was independently reconstructed, re-signed with valid canonical `payload_sha256` and `certificate_sha256`, and tested across `SEC` (`secondary_audit_payload`), `FR0` (`verify_certificate_object(..., full_replay=False)`), and `FR1` (`full_replay=True`):

| PoC ID | Tampered Field(s) (Re-Signed) | `SEC` | `FR0` | `FR1` |
|---|---|---|---|---|
| `F01` | `w20.raw.pooled_jaccard_null_dec6 = "GARBAGE"` | `REJ(INVALID_DEC6)` | `REJ(INVALID_DEC6)` | `REJ(INVALID_DEC6)` |
| `F02` | `w20.raw.pooled_r2_obs_dec6 = None`, `null = 999` | `REJ(INVALID_STR)` | `REJ(INVALID_STR)` | `REJ(INVALID_STR)` |
| `F03` | `w20.stem_v1`: `obs="0.010000"`, `null="0.990000"`, `lift="999.000000"` | `REJ(W20_JL_RATIO_HI)` | `REJ(W20_JL_RATIO_HI)` | `REJ(W20_JL_RATIO_HI)` |
| `F04` | `k12.raw.top500_obs_r2_dec6 = "NOPE"`, `null = None` | `REJ(INVALID_DEC6)` | `REJ(INVALID_DEC6)` | `REJ(INVALID_DEC6)` |
| `F05` | `k12.raw.within_to_cross_ratio_dec6 = "999.999999"` | `REJ(K12_RAT_EQ_HI)` | `REJ(K12_RAT_EQ_HI)` | `REJ(K12_RAT_EQ_HI)` |
| `F06` | `k12_simplicial_complex.k1_edges.cross_discipline_share_dec6 = "NOT_A_NUMBER"` | `REJ(SIMP_SHARE_DEC)` | `REJ(SIMP_SHARE_DEC)` | `REJ(SIMP_SHARE_DEC)` |
| `F07` | `raw_arabic_k12`: `min_ceff="GARBAGE"`, `max_ceff=None`, `max_comp=[]` | `REJ(INVALID_STR)` | `REJ(INVALID_STR)` | `REJ(INVALID_STR)` |
| `F08` | `raw_arabic_k12.mean_within_discipline_ceff_dec6 = "10.000000"` | `REJ(RAW_WEIGHTED_MEAN)` | `REJ(RAW_WEIGHTED_MEAN)` | `REJ(RAW_WEIGHTED_MEAN)` |
| `F09` | `treatises[0]`: `author=None`, `title_en=12345`, `rel_path=[]` | `REJ(INVALID_STR)` | `REJ(INVALID_STR)` | `REJ(INVALID_STR)` |
| `F10` | `thematic_roots[0..7]["root_key"] = None` | `REJ(INVALID_STR)` | `REJ(INVALID_STR)` | `REJ(INVALID_STR)` |
| `F11` | `n0_bayt_al_hikma_prior_art.continuum_cert_file_sha256 = "0"*64` | `REJ(N0_CONT_FILE_SHA)` | `REJ(N0_CONT_FILE_SHA)` | `REJ(N0_CONT_FILE_SHA)` |
| `F12` | `k12.raw.discipline_perm_raw_p_exact = "1/251"` (`ge=5`) | `REJ(K12_DISC_P_EQ)` | `REJ(K12_DISC_P_EQ)` | `REJ(K12_DISC_P_EQ)` |
| `F13` | `sahih_7root.edge_loss_pair = [1, 2]` | `REJ(LADDER_LOSS_EQ)` | `REJ(LADDER_LOSS_EQ)` | `REJ(LADDER_LOSS_EQ)` |
| `F14` | `raw.mean_within="1000.000000"` + matched `het.mean_within="261.805000"` | `REJ(RAW_WEIGHTED_MEAN)` | `REJ(RAW_WEIGHTED_MEAN)` | `REJ(RAW_WEIGHTED_MEAN)` |

### 2.2 `S92-NOTE-02` Anchor Pin Verification (`CLOSED`)

Passing a forged anchor file (`anchor_sha256 = "0"*64`) to `verify_datasets_on_disk(...)`:
- Default (`check_anchor_pin=True`): **`REJECT(ANCHOR_FILE_SHA_MISMATCH)`**.
- Explicit (`check_anchor_pin=False`): **`REJECT(ANCHOR_INTERNAL_SHA_MISMATCH)`**.

---

## 3. Blocking Findings Uncovered in Clean-Room R2 Delta (`3` High-Severity Verifier Findings)

### 3.1 `S92-R2-01` [HIGH] — Live 4-Surface Unhandled `TypeError` Crash & Type-Confusion Bypass (`verify_s92_raw_arabic_mesh.py:553`)

`verify_s92_raw_arabic_mesh.py:553` checks:
```python
require_ok("bayt-al-hikma" in nov["prior_art_n0"], "MISSING_N0_CREDIT", "must credit bayt-al-hikma as N0")
```
Because `nov["prior_art_n0"]` is never checked for `type(...) is str`, and `secondary_audit_payload(payload)` runs **before** `if full_replay:` in `verify_certificate_object` (`L1040–1042`) while `main()` (`L1297–1302`) catches only `S92VerifyError` and `O.S92OracleError`:

| PoC ID | Tampered `novelty_classification.prior_art_n0` (Re-Signed Canonical JSON) | `SEC` | `FR0` | `FR1` | CLI `--check` |
|---|---|---|---|---|---|
| `C01` | `None` (`null`) | **`CRASH(TypeError)`** | **`CRASH(TypeError)`** | **`CRASH(TypeError)`** | **`rc=1` raw traceback** (`TypeError: argument of type 'NoneType' is not a container or iterable`) |
| `C02` | `12345` | **`CRASH(TypeError)`** | **`CRASH(TypeError)`** | **`CRASH(TypeError)`** | **`rc=1` raw traceback** (`TypeError: argument of type 'int' is not a container or iterable`) |
| `C03` | `{"bayt-al-hikma": 1}` | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` | `rc=2` |
| `C04` | `["bayt-al-hikma"]` | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` | `rc=2` |

*(Contrast: `C05–C12` non-string/null probes on `laplacian_inertia`, `allowed_axioms`, `theorems`, `schema_version`, `verdict`, `track_s92_max_novelty`, `sensitivity_variants[*]`, and `holm_6_variants.adjusted_p_exact[*]` all fail closed with typed `S92VerifyError` codes.)*

### 3.2 `S92-R2-02` [HIGH] — `9` Extended Re-Signed Semantic & Unphysical Domain Forgeries Bypassing `SEC` & `FR0` (`F15–F23`)

Independent adversarial testing beyond `F01–F14` revealed **`9` additional re-signed semantic forgeries** that pass BOTH `SEC` and `FR0` (caught only on `FR1`), including a sign-flip of Track S92's headline heterogeneous English silo-cut collapse:

| PoC ID | Tampered Field(s) (Re-Signed with Valid `payload_sha256` & `certificate_sha256`) | Verifier Gap (`verify_s92_raw_arabic_mesh.py`) | `SEC` | `FR0` | `FR1` |
|---|---|---|---|---|---|
| `F15` | `het`: `mean_within="2000.000000"`, `mean_cross="1000.000000"`, `mean="1151.515152"` -> **`overall_ceff_collapse="-1.633451"`, `within="-2.551631"`, `cross="-1.410201"`** (claims English *increases* conductance by `+163.35%`!) | `L888–915` check `het_cr_c > het_w_c` (`-1.41 > -2.55` is `True`!) without requiring `het_mw, het_mc > 0` and `0 < het_w_c < het_cr_c < 1` (equivalently `0 < het_m < raw_mean_ceff`, `het_mw < raw_within_ceff`, `het_mc < raw_cross_ceff`) | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |
| `F16` | `het`: `within_edge_retention_exact="5/1"` (`5.000000`), `cross_edge_retention_exact="-1/1"` (`-1.000000`) | `L883–887` check only `het_rc < het_rw`, missing `0 < het_rc < het_rw < 1` | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |
| `F17` | `w20.raw.holm_jaccard_battani_p_adj_dec6 = "-999.000000"` | `L707` calls `require_dec6_fraction(...)` and discards the value without checking `0 < p <= 1` | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |
| `F18` | `w20.dotless_rasm`: `pooled_r2_obs="0.020000"`, `null="0.005000"`, `lift="4.000000"` (`> raw 1.690203`, breaks local $R^2$ lift reversal while `local_dotless_rasm_lift_reversed_vs_raw=true`) | `L708–719` enforce Jaccard reversal only, omitting $R^2$ obs-increase / lift-reversal checks and `(0, 1]` bounds on Jaccard/$R^2$ rates | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |
| `F19` | `uniform_sahih_thinning`: `retention_exact="1/2"`, `dec6="0.500000"`, consistent `mean_ceff` & `rinfl` (contradicts `n0.sahih_7root = 3601/7335`) | `L854–866` never cross-check uniform/het retentions against `n0` ladders (`sahih_7root`, `pickthall_7root`) or `pillar3` (`stem_v1__en_pr_min4`) | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |
| `F20` | `p3.sensitivity_variants.stem_v1__en_min5.bg_en_loss_dec6 = "999.000000"` ($>1$) | `L991–992` check only `ov_f < bg_f`, missing `bg_f <= 1` | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |
| `F21` | `p3`: all 6 `sensitivity_variants` & `holm_6_variants` keys renamed to `fake_0..fake_5` | `L982` checks `len(sv) == 6` only, not the canonical 6 variant names | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |
| `F22` | `p2.thematic_roots[0]`: `stem_v1_docs=1`, `zero=11`, **`stem_v1_disciplines=6`** (1 treatise spanning 6 disciplines!) | `L950–955` omit `stem_v1_disciplines <= d1`, `stem_v1_total >= d1`, `stem_v2_total >= stem_v2_docs` | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |
| `F23` | `treatises[0]`: `vocab_raw = token_count + 100000`, `vocab_dotless_rasm = token_count + 50000` | `L671–676` omit `vr <= token_count` and `vs2 <= vs1 <= vr` | **`BYPASS`** | **`BYPASS`** | `REJ(REPLAY_PAYLOAD_SHA_MISMATCH)` |

*(Contrast: `F24` uppercase SHA-256 -> `REJ(INVALID_DIGEST_HEX)` and `F25` extra nested key in `lean_companion_spec` -> `REJ(LEAN_SPEC_KEYS)` both fail closed across all 3 surfaces.)*

### 3.3 `S92-R2-03` [HIGH] — Live `Lean 4.36.0` R11 Escapes & Ambient `LEAN_PATH` `Init.olean` Hijack (`verify_s92_raw_arabic_mesh.py:77–137, 1176–1183`)

Independently probed `40+` live `Lean 4.36.0` vectors against `scan_lean_source(src)` AND end-to-end `verify_lean_proof(path, check_pin=False)` (plus clean controls):

| Probe | Minimal Live `Lean 4.36.0` Snippet (Zero Quotes, Appended to `RawArabicHigherOrderMesh.lean`) | `scan_lean_source` | Live `lean --stdin` | `verify_lean_proof(check_pin=False)` |
|---|---|---|---|---|
| `R11_dbgTrace` | `def _p1 (n : Nat) : Nat := dbgTrace (Nat.repr n) (fun _ => n)` | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS`** |
| `R11_dbgTraceVal` | `def _p2 (n : Nat) : Nat := dbgTraceVal n` | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS`** |
| `R11_dbgTraceIfShared` | `def _p3 (n : Nat) : Nat := dbgTraceIfShared (Nat.repr n) n` | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS`** |
| `R11_dbgSleep` | `def _p4 (n : Nat) : Nat := dbgSleep 0 (fun _ => n)` | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS`** |
| `R11_dbgStackTrace` | `def _p5 (n : Nat) : Nat := dbgStackTrace (fun _ => n)` | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS`** |
| `R11_root_dbgTrace` | `def _p6 (n : Nat) : Nat := _root_.dbgTrace (Nat.repr n) (fun _ => n)` | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS`** |
| `R11_dbg*_in_thm (×5)` | `theorem _t_dbg : dbgTrace (Nat.repr 0) (fun _ => 1) = 1 := rfl` *(and `dbgSleep`/`dbgTraceVal`/`dbgStackTrace`/`dbgTraceIfShared`)* | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS`** |
| `R11_panicWithPosWithDecl` | `def _p2 : Nat := panicWithPosWithDecl (Nat.repr 0) (Nat.repr 0) 0 0 (Nat.repr 0)` | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS`** |
| `R11_attr_init` / `builtin_init` | `@[init] def _i1 : BaseIO Unit := pure ()` *(static gap: `init` & `builtin_init` absent from `BANNED_LEAN_TOKENS`; `@[init] def _i5 : IO Unit` is caught only incidentally via `"IO"`)* | **`SCAN_PASS`** *(non-`IO`)* / `REJ(IO)` | `rc=1` *(non-`IO`)* / `rc=0` *(`IO`)* | `REJ(LEAN_COMPILE_FAILED)` / `REJ(IO)` |
| **`R11_LEAN_PATH_hijack`** | `prelude` `Init.lean` (`inductive True : Prop where \| intro : True; def trivial : True := True.intro`) compiled via `lean -R <dir> -o <dir>/Init.olean`; set `LEAN_PATH=<dir>` + `FakeS92.lean` declaring all 18 theorem names as `True := trivial` | **`SCAN_PASS`** | `rc=0, err=0 B` | **`E2E_PASS` (`True`!)** *(and DoS `LEAN_COMPILE_FAILED` on real `check_pin=True`!)* |
| `R11_LEAN_OPTS` *(cross-check of `#2512`)* | `LEAN_OPTS="-Ddebug.skipKernelTC=true"` / `"-Dwarn.sorry=false"` / `"--bad-flag-xyz"` | — | **`Lean 4.36.0` `--stdin` ignores `LEAN_OPTS`** (`rc=0`) | Refuted as active `--stdin` vector *(still sanitize env!)* |
| All other R11 vectors (`@[export]`, `attribute [init]`, `set_option warn.sorry false`, `debug.terminalTacticsAsSorry`, `decide +revert +native`, multiline `decide (native := false\n\|\| true)`, `config := { native }`, `#guard_msgs`, `opaque`, `partial`, `_root_.sorryAx`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `mkSorry`) | — | **`100% REJECTED`** | — | **`100% REJECTED`** (`0` FP on `3/3` clean controls) |

---

## 4. Independent Cross-Check of `#2512` (`S92-R2-04` Scope & Report Precision Notes)

Independently inspected `RawArabicHigherOrderMesh.lean` (`305` L) and `REPORT.md` (`176` L) verbatim:
1. **`RawArabicHigherOrderMesh.lean:290–303` (`rasm_lift_reversal_criterion`) vs `REPORT.md:68`:** Confirmed nuanced: the first conjunct (`null_r < null_m`) IS a genuine proof by contradiction (`L298–303`), proving that observed-collision increase (`obs_r < obs_m`) combined with lift reversal (`obs_m * null_r < obs_r * null_m`) necessarily forces null inflation (`null_r < null_m`). However, the second conjunct (`obs_m * null_r < obs_r * null_m`) literally echoes hypothesis `hrev` (`refine ⟨?_, hrev⟩`, `L297`), and `REPORT.md:68` writes `"confirming Lean Theorem 18"` (more accurately: *instantiating the hypotheses and necessary null-inflation criterion of Theorem 18*).
2. **`RawArabicHigherOrderMesh.lean:197–260` (Theorems 13–15) vs `REPORT.md:92`:** Confirmed: Theorems 13 (`schur_conductance_strict_thinning`) and 14 (`schur_effective_resistance_inflation`) formalize scalar `Nat` multiplicative monotonicity (`(p*g_num)*g_den < g_num*(q*g_den)` and `r_num*(p*r_den) < (q*r_num)*r_den`), and Theorem 15 (`schur_series_branch_strict_monotone`) formalizes 2-edge series-branch monotonicity $ab/(a+b) < ab_2/(a+b_2)$, rather than deriving the graph-Laplacian scaling law $C_{\mathrm{eff}}(rG) = r C_{\mathrm{eff}}(G)$ cited in `REPORT.md:92`. *(The actual `K_12` Laplacian $LDL^\top$ inertia `[11,0,1]`, Foster `11/1`, and exact Schur conductances ARE exact pure-$\mathbb{Q}$ in `s92_raw_arabic_mesh_oracle.py`.)*
3. **Bonus Catch — Frozen `REPORT.md:23,25` (`§1` Table) Minor Rounding Typos:** Six same-lemma collapse percentages in `REPORT.md` differ by `0.0001–0.0199 pp` from the exact pure-$\mathbb{Q}$ certificate (`s92_raw_arabic_mesh_certificate.json` is `100.0%` exact):
   - `Sahih Same-Lemma` (`r = 50561/77081`, `REPORT.md:23`): prints `71.7717%` / `92.0316%` / `98.5453%` vs exact certificate **`71.7769%` / `92.0346%` / `98.5254%`**.
   - `Pickthall Same-Lemma` (`r = 41658/77081`, `REPORT.md:25`): prints `84.2143%` / `97.5081%` / `99.7878%` vs exact certificate **`84.2147%` / `97.5082%` / `99.7874%`**.

---

## 5. Surgical R3 Remediation Checklist

**Minimal 2-File Verifier R3 (`verify_s92_raw_arabic_mesh.py` + `test_s92_raw_arabic_mesh_r5.py` — closes all `3` blocking findings `S92-R2-01..03` while keeping `8/10` frozen core files untouched; optionally update `REPORT.md` & `RawArabicHigherOrderMesh.lean` if aligning `S92-R2-04` simultaneously):**
1. **Fix `S92-R2-01` (`L553`):** Validate `prior_art_n0` via `_require_non_empty_str(nov["prior_art_n0"], "BAD_PRIOR_ART_N0", "prior_art_n0")` BEFORE `"bayt-al-hikma" in ...` (eliminating `C01–C04` crash/bypass across all 4 surfaces).
2. **Fix `S92-R2-02` (`F15–F23`):**
   - `het` (`L883–915`): enforce `0 < het_rc < het_rw < 1`, `het_mw > 0`, `het_mc > 0`, `0 < het_w_c < het_cr_c < 1`, `0 < het_ov_c < 1`, and bind `het_rc` to `pillar3.sensitivity_variants.stem_v1__en_pr_min4.cross_disc_ladder.edge_retention_exact`;
   - `uniform_*_thinning` (`L854–866`): bind `uniform_sahih_thinning`, `uniform_pickthall_thinning`, `uniform_bilingual_catalog_thinning` `retention_exact` to `n0.sahih_7root`, `n0.pickthall_7root`, and `p3.stem_v1__en_pr_min4.overall_ladder`;
   - `w20` (`L687–719`): enforce `0 < battani_p <= 1`, `obs <= 1`, `null <= 1`, AND `dotless_rasm` local $R^2$ reversal (`pooled_r2_obs > raw` and `pooled_r2_lift < raw`);
   - `p3` (`L980–1003`): enforce exact 6 canonical variant keys and `bg_f <= 1`;
   - `p2` (`L950–955`): enforce `stem_v1_disciplines <= d1`, `stem_v1_total >= d1`, `stem_v2_total >= stem_v2_docs`;
   - `treatises` (`L671–676`): enforce `vr <= tok_cnt` and `vs2 <= vs1 <= vr`.
3. **Fix `S92-R2-03` (`L77–137, L1176–1183`):**
   - Add `"dbgTrace"`, `"dbgTraceVal"`, `"dbgTraceIfShared"`, `"dbgSleep"`, `"dbgStackTrace"`, `"init"`, `"builtin_init"`, `"panicCore"`, `"panicWithPosWithDecl"` to `BANNED_LEAN_TOKENS`;
   - Pass a sanitized minimal `env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin")}` (explicitly scrubbing `LEAN_PATH`, `LEAN_OPTS`, `LEAN_SYSROOT`, `ELAN_TOOLCHAIN`) to `subprocess.run([lean_bin, "--stdin"], ...)`.
4. Add regression tests in `test_s92_raw_arabic_mesh_r5.py` for `C01–C04`, `F15–F23`, `R11_dbg*`, `@[init]`/`@[builtin_init]`, and `LEAN_PATH` scrubbing, then re-verify `82/82` ZBF, `aletheia-fast-mutate`, AST `BoolOp`, `8`-env parity (`0` skips), and dual `audit-check PASS ×2`.

---

## 6. Reproduced Full Hardening & Mutation Gate Receipts (`100.0%` Passed Clean-Room)

- **Live CLI Gates (`Lean 4.36.0`, commit `611c117bfaf7...`):**
  - `--verify-datasets`: **`DATASETS_OK verified_files=26`** (all `12` treatises + `2` `bayt-al-hikma` certs + `12` bilingual catalogs verified live read-only on disk).
  - `--check`: **`CHECK_OK certificate_sha256=bf86fdb60d66d2fa9db3b67d01e0c71edc0e282e5034100a62fa97609b2cebf4`**.
  - `--verify-lean`: **`LEAN_OK theorems=18 sha256=2953405d9b4671a59333ae65909132c137605cbc4969ed6167b078495295fc23`**.
  - `--standalone | cmp -s`: **`STANDALONE_CMP_EXACT=OK`**.
  - Isolated scratch `lake build`: **`Build completed successfully (4 jobs)`**, `0` warnings.
- **Multi-Environment Isolated Test Parity (`test_s92_raw_arabic_mesh_r5.py`):** **`7/7 OK ×8` (`0` skips)** across `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`, `umask 077`, bare `env -i PATH=/usr/bin:/bin` (`Ran 7 tests in 7.153s — OK`), `env -i PATH=/usr/bin:/bin HOME=/nonexistent`, and CI `chmod 644` inside a `0o555` RO-dir.
- **Direct 4-Surface Official v2.1 `zone_b_fuzzer` (`publish/aletheia-v21-upgrades`, Zero Wrappers):** **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`; `baseline_ok=True ×4`, `bypasses=0`, `crashes=0`).
- **Official `aletheia-fast-mutate --guards require_ok --workers 2 --timeout 180 --max-mutants 0`:** **`362/362 KILLED = 100.0%`** (`s92_raw_arabic_mesh_oracle.py 77/77`, `verify_s92_raw_arabic_mesh.py 285/285`; `survived=0`, `truncated=False`, `null_mutant=passed ×2`).
- **Independent Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`, `workers=2`):** **`95/95 KILLED = 100.0%`** (`s92_raw_arabic_mesh_oracle.py 59/59`, `verify_s92_raw_arabic_mesh.py 36/36` = `34` non-zero rc kills + `2` confirmed infinite-loop kills at `L1105:B7` `elif ch == "-" and nxt == "-"`; `null_passed=True ×2`, `survived=0`).
- **Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts verify_s92_raw_arabic_mesh.py test_s92_raw_arabic_mesh_r5.py` (`aletheia-fix-lean-gates-v2` R11 & `aletheia-fast-mutate`):** **`PASS ×2`** (`files_scanned=10`, `py=4`, `json=2`, `r4=2/2`, `lean=1(f=0,n=0)`, `safety=0`, `leaks=0`, `bare_assert=0`, `crlf=0`, `pycache=0`).
