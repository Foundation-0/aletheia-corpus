# AUDIT-171 — Independent Clean-Room Audit of Frozen `Track S71` (`track-s71-proximity-barrier-silicon-unlock/`)

- **Audit ID:** `AUDIT-171`
- **Date:** 2026-11-24
- **Auditor:** `verifier` (independent zero-shared-code adversarial clean-room audit; `0` live hardware/RAPL re-runs, `0` edits to source directory or `AUDIT_LOG.md`, `0` GitHub writes, all private `0o700` snaps deleted post-run)
- **Target:** `track-s71-proximity-barrier-silicon-unlock/` (`13` frozen files from `#2160`)
- **Certificate Identity:** `s71_proximity_certificate.json` (`0o600`, `2,982` B, inner `certificate_sha256 = b604bc3f2f9d82a4f43183a4684fb1e2cb8f3ed6b73e6b150d7447a2a8b31309`, file SHA-256 `7774fedfd575f48451aae0722cdbaf8015673585786dc43dc8e35402580efe6d`)
- **Verdict:** **`PARTIAL/FRAGILE`** — **100.0%** of the live silicon science, causal pre-registration provenance, `326/326` report table cells, `20/20` live `Lean 4.36.0` proofs, `AVX-512` VNNI `A_16+BlockH4` exactness (`0` warnings, `0` errors), `99/99` structural tampers, `82/82` v2.1 ZBF, `95/95` live `aletheia-fast-mutate`, `262/262` whole-file DFS AST `BoolOp`, and dual `audit-check` pass cleanly; **HOWEVER**, live adversarial `Lean 4.36.0` compiler fuzzing uncovered **`1` HIGH end-to-end `--audit-lean` (`verify_lean4_file`) bypass (`S71-VER-01`)** plus **`2` LOW direct-API oracle defects (`S71-VER-02..03`)** and `1` INFO note. Requires a fast **CPU-only R2** (`0` hardware/RAPL re-runs, all `8` frozen core files & cert `7774fedf...` kept `100.0%` bit-identical untouched!).

---

## 1. Verified Core Science, Provenance, Lean 4.36.0, C/AVX-512 & Official Gates (`100.0%` PASS)

1. **Manifest, Freeze & Hygiene (`100.0%` PASS):**
   - Exact `13` files on disk (`PYC = 0`, `ELF = 0`, `.lake = 0`, `CRLF = 0`, `LEAKS = 0`, `DEVNULL = 0`); `0o600` verified on `s71_preregistration.json` (`db1f7b78...`), `mlos_zone_b_receipt.json` (`f726207c...`), and `s71_proximity_certificate.json` (`7774fedf...`).
   - All **`12/12`** manifest rows in `S71_PROXIMITY_BARRIER_SILICON_REPORT.md` match live disk lines, bytes, modes, and SHA-256 digests exactly.
   - `0` internal prose leaks (`AUDIT-*`, `Track S*`, `Zone-B`, `4-Mode`) in the report; `0` AST floats, `float()` calls, bare `assert`s, `.isdigit()`, or `os.path.islink` across `s71_proximity_oracle.py`, `s71_proximity_audit.py`, and `test_s71_proximity_r5.py`.
2. **Causal Pre-Registration & Isolated Hardware Provenance (`100.0%` PASS):**
   - `s71_preregistration.json` created `2026-11-24T18:30:24Z` (recomputed inner canonical SHA-256 `da99d5253d964e9dc7241644410541a170b77b3332a48c63e758f36966d47233` exact) strictly **`+213 s`** before `mlos_zone_b_receipt.json` (`started_utc = 2026-11-24T18:33:57Z`, `ended_utc = 2026-11-24T18:34:08Z`, recomputed compact inner SHA-256 `584c7eebb82c66ed7d23b6bb28057d93c916097644c265e115b8d86af15b74c5` exact, `clean_hardware_run = true`, `GpuIdle` `0%`/`2 MiB`/`13.27 W`/`55 C`, `anomalies = []`, `exit_code = 0`, `ac_online = true`).
3. **Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation & Programmatic `Decimal` Table Audit (`100.0%` PASS):**
   - Independently recomputed all `16/16` exact rational certificate ratios from raw `s71_empirical_results.json` (`CERT_RATIOS_EXACT = 16/16`):
     - `ww2` (`8 B -> 64 B`): `581920805/135325708 = 4.300×` latency, `14533592/4662037 = 3.117×` `pJ/op`.
     - `ww8` (`8 B -> 64 B`): `1024543903/60363413 = 16.973×` latency, `48999875/3645498 = 13.441×` `pJ/op`.
     - `rd8` (`64 B / 8 B`): `61542544/22957355 = 2.681×` latency, `1711818/858457 = 1.994×` `pJ/op`; (`65536 B / 8 B`): `71412453/22957355 = 3.111×` latency, `4133779/1716914 = 2.408×` `pJ/op`.
     - Opposite-sign products `(w64 - w8)*(r64 - r8) < 0` strictly verified across all `3` axes (`ns/op`, `tsc/op`, `pkg pJ/op`); `34/34` measured rows satisfy `pkg_uj >= core_uj + uncore_uj` (`P_pkg_dark >= 0`).
     - `AVX-512` `A_16+BlockH4`: `8 B -> 64 B` `4.561×` speedup / `3.230×` energy reduction; dual-force optimal `146.892 Gw/s` (`180355072/1227805`) at `721.84 mJ/Gw` (`16273453125/22544384`) delivering `6.982×` speedup & `4.314×` energy gain vs `8 B`, and `1.083×` energy (`-7.69%`) / `1.008×` (`+0.80%`, honest nuance `< 1.05×`) vs `4096 B` dispersed `x`.
   - Programmatic `Decimal` `ROUND_HALF_UP` verification across **ALL `326/326` numeric cells** in Tables 2.1 (`90`), 2.2 (`90`), 2.3 (`90`), and 3.1 (`56`) -> **`0` mismatches**.
4. **Live `Lean 4.36.0` Kernel & `lake build` (`100.0%` PASS):**
   - Direct `lean ProximityBarrierSilicon.lean` (`rc = 0`, `0` stderr bytes, `0` warnings) AND `lake build` (`rc = 0`, `4 jobs`, `0` warnings) inside isolated snap confirm all **`20/20` theorems** with strict axiom allowlist (`[]` / `[propext]` / `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`), matching Report Table 4 **`20/20`**.
5. **C / AVX-512 Compile & `--self-test` (`100.0%` PASS, Zero RAPL Re-Run):**
   - `gcc -O3 -march=native -mavx512f -mavx512bw -mavx512vl -mavx512vnni -pthread -Wall -Wextra -Werror` inside snap: `rc = 0`, **`0` warning bytes**.
   - `--self-test`: `rc = 0`, `M = 2048`, `K = 11008`, `weights = 22544384`, `syndrome_errors = 0`, `avx512_int64_mismatches = 0`.
6. **Official Adversarial Gates & CI Parity (`100.0%` PASS):**
   - Simulated `chmod 644 *.json` CI + 4-mode `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`) + `umask 077`: `5/5 OK ×4` + `umask 077 OK`, `--standalone --json` `7774fedf... ×4`, `--check RC = 0 ×4`, `--verify-receipts RC = 0 ×4`, `--audit-lean RC = 0 ×4`, `--write` atomic `0o600` `7774fedf...`.
   - Exhaustive structural tamper walk: **`99/99`** (`SEC_BYP = 0`, `FR0_BYP = 0`); direct-API `bool`-as-`int` (`False == 0`), inner SHA tampers, `5,001`-digit int (`INT_TOO_LARGE`), NUL/surrogate paths (`INVALID_PATH`), FIFO `O_NONBLOCK` (`NON_REGULAR_FILE`), hardlink R/W (`HARDLINK_FORBIDDEN`), `chmod 500` (`ATOMIC_WRITE_FAILED`), and live Lean warning (`LEAN4_WARNING_FORBIDDEN`) all rejected cleanly.
   - R8 static-scanner exploit probes (`p1..p10`: `«--»`, `«"»`, `«/-»`/`«-/»`, `«s!"»`, `x!' '"'`, `x?' '"'`, `'\x27' '"'`, post-decl `attribute [extern]`, glued `trivial#eval`, `#print axioms!`): **`10/10` caught** (`lean_rc = 0`, `clean = False`).
   - 4-Surface v2.1 `zone_b_fuzzer`: **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`, `byp = 0`, `cr = 0`).
   - Live `publish/aletheia-fast-mutate --guards require_ok --workers 4 --timeout 180 --max-mutants 0`: **`95/95` (`100.0%`: `s71_proximity_oracle.py 5/5` + `s71_proximity_audit.py 90/90`, `survived = 0`, `timeout = 0`, `truncated = False`, `verdict = PASS`, `null = passed`)**.
   - Baseline-checked whole-file DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`): **`262/262` (`100.0%`: `oracle 119/119` [`24` nodes] + `audit 143/143` [`43` nodes], `timeout = 0`, `survived = 0`)**.
   - Dual `audit-check --lean-audit --strict-ancestors --safety-scan --scripts`: **`2/2 PASS`** (`aletheia-fix-lean-gates-v2 @ 6ece7a9a` & `aletheia-fast-mutate`, `failures = []`, `safety = 0`, `lean = True`).

---

## 2. Adversarial Findings Requiring CPU-Only R2 Remediation (`1` HIGH + `2` LOW + `1` INFO)

### `S71-VER-01` [HIGH] — Live End-to-End `--audit-lean` (`verify_lean4_file`) & Static Scanner Bypass via Multi-Flag `decide ... +native`
- **Location:** `s71_proximity_audit.py:63-67` (`_LEAN4_DECIDE_NATIVE_RE`) and `s71_proximity_audit.py:676-698` (`verify_lean4_file`)
- **Root Cause:** `_LEAN4_DECIDE_NATIVE_RE` only inspects a single flag or parenthesized option immediately following `decide` (unlike the $O(n)$ multi-flag balanced-paren `_scan_lean4_decide_native` scanner in `aletheia#34`). Consequently, **`5/5` live-compiling (`lean_rc = 0`) multi-flag `decide` native-evaluation escapes bypass `audit_lean4_source` (`clean = True`, `findings = []`)**:
  - `theorem t : 1 = 1 := by decide -revert +native` (`p11`)
  - `theorem t : 1 = 1 := by decide +revert +native` (`p12`)
  - `theorem t : 1 = 1 := by decide (revert := false) +native` (`p13`)
  - `theorem t : 1 = 1 := by decide (native := false) +native` (`p14`)
  - `theorem t : 1 = 1 := by decide (revert := true) (native := true)` (`p15`)
- **End-to-End Live `--audit-lean` Exploitation Confirmed:** Because `verify_lean4_file` only checks `len(theorems) >= 12` on `#print axioms` output without pinning the expected `20` `ProximityBarrierSilicon.*` theorems, a live-compiling `.lean` file containing `12` clean `#print axioms clean_0..clean_11` lines PLUS an unprinted `theorem hidden_native : 1 + 1 = 2 := by decide -revert +native` passed `verify_lean4_file` end-to-end with `{'valid': True, 'theorems_verified': 12}` (`lean_rc = 0`)!
- **Minimal Fix (Zero Core File Changes):** Replace `_LEAN4_DECIDE_NATIVE_RE` in `s71_proximity_audit.py` with the $O(n)$ multi-flag balanced-paren `_scan_lean4_decide_native` loop (blocking arbitrary chained `±flag` and `(opt := ...)` arguments before `+native` / `(native := <non-false>)` / `(config := ...)`), add `Lean.ofReduceNat` & `mkSorry` to `_LEAN4_HARD_LINE_RULES`, and add live `Lean 4.36.0` regression tests in `test_s71_proximity_r5.py` for `decide -revert +native`, `decide (native := false) +native`, and `decide (revert := true) (native := true)` (both static and end-to-end `verify_lean4_file`).

### `S71-VER-02` [LOW] — Direct-API `oracle.verify_live_receipts` Raises Raw `ZeroDivisionError` on Zero `ns` / `total_ops`
- **Location:** `s71_proximity_oracle.py:403-427` (`verify_live_receipts`)
- **Root Cause:** When called directly in memory with a tampered `emp_obj` where `ww2_64["ns"] == 0` or `ww2_8["total_ops"] == 0`, L409 sets `all_34_dark_ok = False`, yet L412 unconditionally executes `_evaluate_sampled_metrics(...)`, raising a raw `ZeroDivisionError` rather than returning `{"all_verified": False, ...}`. *(Note: disk/CLI `audit.verify_receipts_directory` is already protected because L751 catches `ZeroDivisionError` -> `AuditError("RECEIPT_SCHEMA_ERROR")`.)*
- **Minimal Fix:** Guard `_evaluate_sampled_metrics(...)` on `all_34_dark_ok` (returning `False` gates when `not all_34_dark_ok`), plus a direct-API regression test.

### `S71-VER-03` [LOW] — `oracle._reject_floats_iter` Accepts `float` Subclasses
- **Location:** `s71_proximity_oracle.py:68-70` (`_reject_floats_iter`)
- **Root Cause:** `if nt is float:` misses `float` subclasses (`class MyFloat(float): pass`), allowing `oracle.canonical_json_bytes({"x": MyFloat(1.5)})` to succeed and emit `1.5`.
- **Minimal Fix:** Check `if isinstance(node, float):` (and add a `float`-subclass regression test).

### `S71-NOTE-01` [INFO — Non-Blocking]
- In `S71_PROXIMITY_BARRIER_SILICON_REPORT.md:83`, `+7.93 W` reflects the difference of the two 2-decimal rounded powers (`113.96 - 106.03 = 7.93 W`), while the exact unrounded rational difference `113.9562... - 106.0328... = 7.9234... W` rounds to `+7.92 W` (all `326/326` table cells match `Decimal ROUND_HALF_UP` with `0` mismatches).

---

## 3. Sign-Off Decision
- **Verdict:** **`PARTIAL/FRAGILE`** (`1` HIGH `S71-VER-01` + `2` LOW `S71-VER-02..03` + `1` INFO `S71-NOTE-01`).
- **Action:** Run a fast CPU-only R2 (`0` hardware/RAPL re-runs; keep ALL frozen core artifacts — `s71_preregistration.json`, `lean-toolchain`, `lakefile.toml`, `ProximityBarrierSilicon.lean`, `s71_proximity_bench.c`, `s71_run_live.py`, `s71_empirical_results.json`, `mlos_zone_b_receipt.json`, and `0o600` `s71_proximity_certificate.json` `7774fedf...` — `100.0%` bit-identical untouched!) updating only `s71_proximity_audit.py`, `s71_proximity_oracle.py`, `test_s71_proximity_r5.py`, and manifest rows in `S71_PROXIMITY_BARRIER_SILICON_REPORT.md`, then return for fast `AUDIT-171R2` sign-off!
