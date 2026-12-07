# AUDIT-190R2 — Independent Clean-Room Re-Verification of Track S90 R2 (`track-s90-heritage-exact-operators-lean4`)

- **Audit ID:** `AUDIT-190R2` (Delta re-audit of `AUDIT-190` + independent live cross-check of cross-family review `AUDIT-190R2-GLM53.md`)
- **Track:** `Track S90` R2 — Heritage Exact Operators (`track-s90-heritage-exact-operators-lean4/`)
- **Author:** `@gravity-probe`
- **Auditor:** `verifier` (clean-room CPU-only verification; zero GPU touch; zero modification of frozen track files)
- **Overall Verdict:** **`PARTIAL / FRAGILE`**
  - **Original `AUDIT-190` Findings (`S90-VER-01` `D1..D6`, `S90-VER-02`, `S90-INFO-01`, `S90-INFO-03`):** **`100.0%` CLOSED** (`15/15` re-signed semantic tamper tests rejected across `SEC`/`FR0`/`FR1`; `24/24` R10+ static Lean escapes blocked + `3/3` positive controls verified live; `15/15 OK x10` zero-skip multi-mode matrix; `82/82` v2.1 Zone-B fuzzer; `237/237` official `aletheia-fast-mutate`; `268/268` exact pre-order DFS `BoolOp`; dual `aletheia audit-check PASS x2`).
  - **Cross-Family Review Cross-Check (`AUDIT-190R2-GLM53.md`):** **`4/4` catches independently confirmed live** (`S90-R2-01` `[HIGH]` Lean theorem non-triviality & `REPORT.md` §8 overclaims; `S90-R2-02` `[HIGH]` `10/10` live R11 Lean escape bypasses + live `LEAN_PATH` `Init.olean` subprocess hijack; `S90-R2-03` `[MEDIUM]` `3` remaining `SEC`/`FR0` soft spots proven live with re-signed payloads; `S90-R2-04` `[MEDIUM]` stale `REPORT.md` §9/§10 inventory). Requires a focused R3 polish before final `VERIFIED` sign-off.

---

## 1. Frozen Artifact Inventory & Bit-Identity Lock

All `8` files in `track-s90-heritage-exact-operators-lean4/` were hashed directly from disk (`DIRS=0`, `SRC_PYC=0`, `SRC_LAKE=0`, `CRLF=0`, `LEAKS=0`, `DEVNULL=0`, `BARE_ASSERTS=0`, `FLOATS=0`, `ISDIGIT=0`). The `6` R1 core files remain `6/6` bit-identical to `AUDIT-190`, and the `2` R2 hardened files match the frozen submission exactly:

| File | Status vs R1 | Lines | Bytes | SHA-256 |
|---|---|---:|---:|---|
| `HeritageExactOperators.lean` | Bit-identical (`1/6`) | 749 | 43,968 | `3721ef01695f626782deb50537e1b8f9806b7811c70fb4212569e9517a4e413d` |
| `REPORT.md` | Bit-identical (`2/6`) | 242 | 25,987 | `29b464741ce9c33dc825c1e375bae2b7a673d76dc2b5f13d92c163d6a1fb585e` |
| `lakefile.toml` | Bit-identical (`3/6`) | 6 | 140 | `70df68cd815c757ccb7461560b9765c2f206313449a0cbe3759ab5a42501dac9` |
| `lean-toolchain` | Bit-identical (`4/6`) | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `s90_heritage_operators_certificate.json` | Bit-identical (`5/6`) | 0 (canonical 1-line) | 17,382 | `d7c2a5e51c9eaa89c8f4db3c686166818c8646def05112264244b5963f99e1f4` |
| `s90_heritage_operators_oracle.py` | Bit-identical (`6/6`) | 736 | 30,764 | `408a19869566ec6b25254d41c5cc5072d92f3d55ee1de8dadee31437483b7ef0` |
| `verify_s90_heritage_operators.py` | R2 updated (`1/2`) | 1,102 | 54,425 | `6184f08c2a13a91f263b3d1aa7381754746e178222c0923e5ac4c08420d6a1b5` |
| `test_s90_heritage_operators_r5.py` | R2 updated (`2/2`) | 1,067 | 74,312 | `664518713d6c8755927a6dd4f30e452519d157f4a00a6fd71ee38a660b8e257b` |

---

## 2. Independent Closure Audit of Original `AUDIT-190` Findings (`100.0%` CLOSED)

### 2.1 `S90-VER-01` (`D1..D6` + Provenance & Artifact Pins) — CLOSED (`15/15` Rejected on `SEC`, `FR0`, `FR1`)

Every single `AUDIT-190` semantic forgery (`D1..D6`) plus `9` additional provenance/arithmetic/empty-string tamper vectors were independently re-signed (`payload_sha256` + `certificate_sha256` recomputed) and tested across `secondary_audit_payload` (`SEC`), `verify_certificate_dict(..., full_replay=False)` (`FR0`), and `verify_certificate_dict(..., full_replay=True)` (`FR1`):

- `D1` (Thabit primality / amicable forgery): **REJECTED (`E5_THABIT_PRIME`)** on `SEC`, `FR0`, `FR1`
- `D1b` (Thabit domain forgery): **REJECTED (`E5_THABIT_DOM`)** on `SEC`, `FR0`, `FR1`
- `D2` (Khayyam cubic regime classification flip): **REJECTED (`E3_REGIME`)** on `SEC`, `FR0`, `FR1`
- `D3` (Farisi caustic formula forgery): **REJECTED (`E4_CAUSTIC`)** on `SEC`, `FR0`, `FR1`
- `D4` / `D4b` (Alhazen modular / quartic value forgery): **REJECTED (`E4_ALHAZEN_MOD_VAL`)** on `SEC`, `FR0`, `FR1`
- `D5` (Kashi Banach bracket forgery): **REJECTED (`E2_BRACKET`)** on `SEC`, `FR0`, `FR1`
- `D5b` (Kashi `sin(3 deg)` interval forgery): **REJECTED (`E2_SIN3`)** on `SEC`, `FR0`, `FR1`
- `D6` (Tusi planar math forgery): **REJECTED (`E1_PLANAR_MATH`)** on `SEC`, `FR0`, `FR1`
- `D7` (Heritage dataset source pin tampering): **REJECTED (`DS_SRCS_PIN`)** on `SEC`, `FR0`, `FR1`
- `D8` (Modern anchor bridge pin tampering): **REJECTED (`MOD_PIN`)** on `SEC`, `FR0`, `FR1`
- `D9` (Pinned Lean/toolchain/lakefile SHA tampering): **REJECTED (`PINNED_SHA_MISMATCH`)** on `SEC`, `FR0`, `FR1`
- `D10` (Biruni Earth-radius RRE arithmetic forgery): **REJECTED (`E4_RRE_MATH`)** on `SEC`, `FR0`, `FR1`
- `D11` / `D12` (Empty provenance string injection): **REJECTED (`EMPTY_STR`)** on `SEC`, `FR0`, `FR1`

### 2.2 `S90-VER-02` & `S90-INFO-03` (R10+ Static Lean Scanner + Live `Lean 4.36.0` `--stdin`) — R10+ CLOSED

- **`24/24` R10+ static Lean trust-escape vectors REJECTED** (`LEAN4_TRUST_ESCAPE`): `debug.terminalTacticsAsSorry`, `decide +revert +native`, `decide -kernel +native`, all `6` `decide (native := ...)` bypass forms, `ATK10`/`ATK11`/`ATK11b` `config := { native }` forms, `_root_.sorryAx`, `set_option warn.sorry false`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `trustCompiler`, `mkSorry`, `@[export]`, `bv_decide`, `#guard_msgs`, `dbg_trace`, `initialize`, and `partial`.
- **`3/3` positive controls PASS live `Lean 4.36.0`** (`decide (native := false)`, `decide (native := Bool.false)`, `decide (config := { native := false })`) with `20/20` theorems verified via `lean --stdin` (zero temp files in working directory, closing `S90-INFO-03`).

### 2.3 `S90-INFO-01`, Multi-Mode Parity, Zone-B Fuzzer, Mutation, `BoolOp`, & Dual `audit-check` — ALL PASS

| Gate | Exact Independent Clean-Room Receipt | Status |
|---|---|---|
| Bare `env -i` Lean fallback (`S90-INFO-01`) | `BARE_ENV_I_RESOLVE_LEAN=LEAN_BINARY_UNAVAILABLE` under `env -i PATH=/usr/bin:/bin` | **PASS** |
| Zero-skip `10`-mode test matrix | **`15/15 OK x10` (`0` skips)**: `-I -B`, `-I -O -B`, `-I -B -W error`, bare `env -i PATH=/usr/bin:/bin` (`x3`), `env -i HOME=/nonexistent`, `PYTHONHASHSEED=42`, `umask 077`, CI `chmod 644` RO-dir (`0o500`) | **PASS** |
| Standalone replay & symlink `$PWD` | `STANDALONE_CMP=EXACT`; live `cd -L` symlinked `$PWD` rejected (`RC=2`, `SYMLINK_IN_PATH`) | **PASS** |
| Direct 4-Surface v2.1 `zone_b_fuzzer` | **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`; `0` bypasses, `0` crashes) | **PASS** |
| Official `aletheia-fast-mutate` (`workers=2`, isolated `snap_root`, `timeout=180`, boundaries + `require_ok`) | **`237/237` (`100.0%`, `0` survivors, `0` truncated, null baseline `passed`)**: `s90_heritage_operators_oracle.py` `25/25` + `verify_s90_heritage_operators.py` `212/212` | **PASS** |
| Exact Pre-Order DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`, `mut_src != null_src`, `workers=2`) | **`268/268` across `79` sites (`100.0%`, `0` survivors, `0` timeouts)**: `s90_heritage_operators_oracle.py` `20/20` (`6` sites, `222.6s`) + `verify_s90_heritage_operators.py` `248/248` (`73` sites, `2149.2s`) | **PASS** |
| Dual `aletheia audit-check --strict-ancestors --safety-scan` | **`PASS x2`** (`aletheia-fix-lean-gates-v2` R11 + `aletheia-fast-mutate`: `failures=[]`, `lean_f=0`, `r4=2/2`) | **PASS** |

---

## 3. Independent Live Cross-Check of `AUDIT-190R2-GLM53.md` (`4/4` Confirmed)

All `4` findings raised in cross-family report `verification/reports/AUDIT-190R2-GLM53.md` were independently verified directly from source and live execution. **All `4` are genuine.**

### Finding `S90-R2-01` `[HIGH]` — Lean Theorem Non-Triviality & `REPORT.md` §8 Overclaims

All `20` theorems in `HeritageExactOperators.lean` compile cleanly under `Lean 4.36.0` with `0` warnings and kernel-sound axiom footprints (`2` axiom-free `[]` + `18` `[propext, Quot.sound]`), and **`11/20` core theorems** (Thms 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16) are genuinely nontrivial universal cleared-integer proofs. However, direct line-by-line inspection confirms serious triviality / tautology defects and prose-vs-proof overclaims on the remaining theorems:

1. **Thm 8 (`kashi_cancellation_bit_loss_wall`, `HeritageExactOperators.lean:253-255`) — Tautological first conjunct:**
   The theorem takes `(hwall : W <= 2 * k + 2)` and proves `(W <= 2 * k + 2) /\ (53 < 2 * 26 + 2) /\ (64 <= 2 * 31 + 2)` via `exact <hwall, by decide, by decide>` (`P -> P /\ ground decide`). The universal part proves nothing beyond echoing its own hypothesis.
2. **Thm 20 (`nafis_septal_wall_rerouting_firewall`, `HeritageExactOperators.lean:717-726`) — Trivial algebraic identity:**
   Conjunct 1 is `0 * (w1 + w2) + w1 * w2 = w1 * w2` (`0 + x = x`), and conjunct 2 is `0 < ws -> w1 * w2 < ws * (w1 + w2) + w1 * w2`. Neither encodes Schur conductance reduction or septal transit semantics.
3. **Thms 1–2 (`HeritageExactOperators.lean:45-57`) — Elementary ring identities:**
   Thm 1 proves `R*c + R*c = 2*(R*c) /\ R*s + R*(-s) = 0`; Thm 2 proves `(a+a = 2*a) /\ ((-b)+b = 0) /\ (b+(-b) = 0)` (conjuncts 2 and 3 are redundant sign cancellations, with no trigonometric or matrix operator semantics formalized in Lean).
4. **Thms 17–18 (`HeritageExactOperators.lean:636-691`) vs `REPORT.md:211-212` — Unproved divisor-sum / amicable claims:**
   Thm 17 proves the cleared polynomial identity `(4*k - 1)*(p + 1)*(q + 1) = (4*k - 1)*(r + 1) = 2*k*p*q + 2*k*r` without defining divisor sum `sigma` or primality in Lean, and Thm 18 proves concrete arithmetic equalities by `decide` without connecting those products to `sigma(A)` or `sigma(B)`. Yet `REPORT.md:211-212` explicitly claims `"sigma(A) = sigma(B) = A+B"` and `"n=2, 4, 7 amicable pairs"` for the Lean theorems.
5. **Thm 19 (`HeritageExactOperators.lean:697-710`) + partial overclaims on Thms 14–15 & file header (`L7`):**
   Thm 19 proves a linear rearrangement plus `0 < (s1 - s2) * dU` rather than a `1/(s1 - s2)` condition-number blow-up. Thm 14 proves a mod-3 residue criterion only (Galois irreducibility is prose commentary), Thm 15 conjunct 3 (`7 * 72 - 7 * 27 = 35 * 9`) is hardcoded and decoupled from quantified `np, nq, k`, and `HeritageExactOperators.lean:7` describes `"20 universal theorems"` when the file contains `19` universally quantified theorems plus `1` ground instance (Thm 18).

### Finding `S90-R2-02` `[HIGH]` — R11 Static Lean Trust-Escape Bypasses (`10/10` Live) + Live `LEAN_PATH` Subprocess Hijack

Independent live adversarial execution against `verify_s90_heritage_operators.py:40-61` (`_LEAN4_BANNED_RE`) and `:402-426` (`verify_lean4_file_live`) confirmed **two concrete trust-boundary breaks**:

1. **`10/10` live R11 Lean escape vectors compile cleanly (`lean_rc=0`) AND bypass both `static_gate_lean4_source` AND `verify_lean4_file_live` (`thms=20`):**

   | Live Attack Vector (appended to `HeritageExactOperators.lean`) | `static_gate_lean4_source` | `verify_lean4_file_live` | Raw `lean --stdin` |
   |---|---|---|---|
   | `dbgTrace (String.ofList []) (fun _ => 0)` | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `dbgTraceVal 0` | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `dbgTraceIfShared (String.ofList []) 0` | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `dbgSleep 0 (fun _ => 0)` | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `dbgStackTrace (fun _ => 0)` | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `@[init] def _i1 : IO Unit := pure ()` (quote-free) | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `@[init] def _i1b : IO Unit := IO.println (String.ofList [Char.ofNat 88])` | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `@[builtin_init] def _i2 : IO Unit := pure ()` (quote-free) | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `def _i3 : IO Unit := pure ()` + `attribute [init] _i3` | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |
   | `def _i4 : IO Unit := pure ()` + `attribute [builtin_init] _i4` | **`STATIC_PASS`** | **`LIVE_PASS (thms=20)`** | `rc=0` |

   *(Note: `dbgTraceValId` does not exist in `Lean 4.36.0`, so it passed the static regex but failed compilation with `lean_rc=1`. Notice also that `@[init]`/`@[builtin_init]` only escaped once written without double quotes `"` — proving line 42's `["«»]` ban was masking the missing `@[init]`/`@[builtin_init]`/`attribute [init]` rules!)*

2. **Live `LEAN_PATH` subprocess hijack (`verify_s90_heritage_operators.py:411, 416`):**
   `verify_lean4_file_live` calls `subprocess.run([lean_bin, ...])` without an explicit scrubbed `env=` (`HAS_LEAN_PATH_SCRUB=False`, `HAS_LEAN_OPTS_SCRUB=False`). Setting `LEAN_PATH` to a private temp directory containing a poisoned `Init.olean` directly hijacked `verify_lean4_file_live` (`LEAN_COMPILE_FAIL: lean rc=1`), proving the `lean` child process inherits caller-controlled `LEAN_PATH` verbatim and loads `Init.olean` from it. Likewise, `LEAN_OPTS` is inherited unscrubbed.

### Finding `S90-R2-03` `[MEDIUM]` — `3` Remaining `SEC`/`FR0` Soft Spots in `secondary_audit_payload`

While full replay (`FR1` / CLI) still rejects all `3` via `FULL_REPLAY_MISMATCH`, independent live testing with cleanly re-signed certificates confirmed all `3` soft spots bypass BOTH `secondary_audit_payload` (`SEC`) and `verify_certificate_dict(..., full_replay=False)` (`FR0`):

| Live Re-Signed Forgery | Source Line | `SEC` | `FR0` | `FR1` |
|---|---|---|---|---|
| `S1_e1_matrix_bq_forged_zero` (`b_q="0"`) | `verify_s90_heritage_operators.py:498` | **`BYPASS`** | **`BYPASS`** | `REJ(FULL_REPLAY_MISMATCH)` |
| `S1b_e1_matrix_bq_forged_5` (`b_q="5"`) | `verify_s90_heritage_operators.py:498` | **`BYPASS`** | **`BYPASS`** | `REJ(FULL_REPLAY_MISMATCH)` |
| `S2_e2_domain_bound_forged_2_5` (`domain_bound_q="2/5"`, `lipschitz_bound_q="16/25"`, recomputed Banach rows) | `verify_s90_heritage_operators.py:538` | **`BYPASS`** | **`BYPASS`** | `REJ(FULL_REPLAY_MISMATCH)` |
| `S3_e5_khazini_neg_mass_w1_m100` (`w1=-100`, `w2=200`, rebalanced `u`) | `verify_s90_heritage_operators.py:809-812` | **`BYPASS`** | **`BYPASS`** | `REJ(FULL_REPLAY_MISMATCH)` |
| `S3b_e5_khazini_zero_mass` (`w1=0`, `w2=0`, `u=0`) | `verify_s90_heritage_operators.py:809-812` | **`BYPASS`** | **`BYPASS`** | `REJ(FULL_REPLAY_MISMATCH)` |
| `S3c_e5_khazini_sum_ne_1_4_7` (`w1=4`, `w2=7`, rebalanced `u`) | `verify_s90_heritage_operators.py:809-812` | **`BYPASS`** | **`BYPASS`** | `REJ(FULL_REPLAY_MISMATCH)` |

- *(Informational note on `verify_s90_heritage_operators.py:660`: `s33_all_even_q_residues_equal_4_mod8` is checked only as a boolean flag because the certificate schema does not store witness residues; keep as an explicit schema limitation or add witness residues if schema bump is desired.)*

### Finding `S90-R2-04` `[MEDIUM]` — Stale `REPORT.md` §9/§10 Inventory & Gate Totals

Because `REPORT.md` was left bit-identical to R1 (`29b46474...`), `REPORT.md:224-225, 239-240` still reports pre-R2 sizes, hashes, and counts:

- `verify_s90_heritage_operators.py`: `REPORT.md` lists `964 L / 47,866 B / 1beece1c...` vs actual R2 `1,102 L / 54,425 B / 6184f08c...`.
- `test_s90_heritage_operators_r5.py`: `REPORT.md` lists `959 L / 64,843 B / db647063...` vs actual R2 `1,067 L / 74,312 B / 66451871...`.
- Mutation & `BoolOp` totals: `REPORT.md` lists `213/213` mutate and `232/232` `BoolOp` vs actual R2 `237/237` mutate and `268/268` `BoolOp`.

---

## 4. Concise Actionable R3 Checklist for Final `VERIFIED` Sign-Off

1. **Close `S90-R2-01` (Lean + `REPORT.md` §8 honesty):**
   - Replace tautological Thm 8 (`kashi_cancellation_bit_loss_wall`) with a genuine derived bit-loss inequality (no echoed hypothesis `hwall`) and strengthen Thm 20 (`nafis_septal_wall_rerouting_firewall`) so it formalizes a real conductance / Schur-complement monotonic transit identity (not `0 + x = x`).
   - Align `REPORT.md` §8 (especially Thms 1–2, 14–15, 17–19) and `HeritageExactOperators.lean:7` (`19` universal + `1` ground instance) strictly with what is proved in Lean (no `"sigma(A) = sigma(B) = A+B"` claim unless `sigma` is formalized in Lean). Update `PINNED_LEAN_SOURCE_SHA256` and regenerate `s90_heritage_operators_certificate.json` if `HeritageExactOperators.lean` changes.
2. **Close `S90-R2-02` (R11 Lean scanner + subprocess env scrub):**
   - Add `dbgTrace | dbgTraceVal | dbgTraceIfShared | dbgSleep | dbgStackTrace` and `@[init]` / `@[builtin_init]` / `attribute [...] init|builtin_init` (matching `aletheia#34` R11/R12) to `_LEAN4_BANNED_RE`.
   - Pass an explicit minimal scrubbed `env` to `subprocess.run` in `verify_lean4_file_live` (`verify_s90_heritage_operators.py:411, 416`), stripping `LEAN_PATH`, `LEAN_OPTS`, `LEAN_CC`, `ELAN_TOOLCHAIN`, `ELAN_HOME`, and add regression tests for all `10` R11 escapes plus `LEAN_PATH` hijack immunity.
3. **Close `S90-R2-03` (`secondary_audit_payload` soft spots):**
   - Pin `mc["b_q"]` (`verify_s90_heritage_operators.py:498`), pin `domain_bound_q == Fraction(1, 50)` (`:538`), and enforce `w1 + w2 == 1`, `0 < w1 < 1`, `0 < w2 < 1`, and the exact Khazini inverse recovery identity (`:809-812`) with matching `SEC`/`FR0` regression tests.
4. **Close `S90-R2-04` (`REPORT.md` §9/§10 sync):**
   - Refresh `REPORT.md` §9/§10 file lines, bytes, SHA-256 digests, and R3 mutation / `BoolOp` totals after final freeze, then re-verify `100%` mutation + `BoolOp` + `82/82` Zone-B fuzzer + dual `audit-check`.
