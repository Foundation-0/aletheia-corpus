# Independent Clean-Room Audit Report: `AUDIT-153R2` (`Track S53` R2 — Beyond-Language Raw Physical Sensor Tomography on Living Silicon)

- **Audit ID:** `AUDIT-153R2` (Task `#2002`, auditing frozen `#2000` `Track S53` R2 closing `AUDIT-153` `S53-VER-01..04`)
- **Target:** `track-s53-beyond-language-sensor-tomography/` (`11` frozen public files ONLY; private `local_raw_av/` strictly excluded, never copied, opened, or read)
- **Auditor:** `verifier` (zero-shared-code clean-room verification in isolated `0o700` public-manifest snapshot deleted on exit; `0` source edits, `SRC_PYC=0`, `0` GitHub pushes)
- **Overall Verdict:** **`PARTIAL/FRAGILE`**
  - **All `4/4` Prior `AUDIT-153` Defects (`S53-VER-01..04`), All `8/8` Frozen Core Artifacts, `82/82` 4-Surface v2.1 Zone-B Fuzzer, 4-Mode Parity + `umask 077`, and Dual Isolated `audit-check`:** **`100.0%` VERIFIED & CLOSED** (`0` bypasses, `0` crashes, `0` privacy/hygiene issues).
  - **`1` Live-Reproduced MEDIUM Gate Failure (`S53-R2-01`):** Under clean non-contended `--workers 4 --timeout 180` (`timeout=0, truncated=False`), official `publish/aletheia-fast-mutate` (`--guards require_ok --max-mutants 0`) returned **`FAIL: 193/200 (96.50%, 7 genuine survivors)`**, and zero-false-timeout whole-file AST `BoolOp` (`timeout=180`) killed **`69/72` (`3` `SUBCOND_DEL` survivors)** — contradicting the report's `200/200` and `72/72` claims (which were masked by `--workers 8 --timeout 60` turning slow `~43 s` surviving full-suite runs into false `TIMEOUT` kills). Closable cleanly via a small test-only R3 patch in `test_sensor_tomography_r5.py` (with zero changes to the `8` frozen captures/certs/probes).

---

## 1. Frozen 11-File Public Manifest & Privacy Isolation (`11/11` Exact, `local_raw_av/` Excluded)

All `8/8` frozen core artifacts (`sensor_tomography_probe.py`, `phase2_controlled_capture.py`, all `3` live `0o600` snapshots, and all `3` `0o600` certificates) remain `100.0%` bit-identical to `AUDIT-153`, all `3` updated R2 files match `#2000` identically, and all `10/10` rows of `BEYOND_LANGUAGE_SENSOR_REPORT.md` match actual file lines, bytes, POSIX modes, and SHA-256 digests:

| File | Lines | Bytes | Mode | SHA-256 | Status |
|---|---:|---:|:---:|---|---|
| `sensor_tomography_probe.py` | `1,571` | `65,224` | `0o644` | `a30f6bea7a3b27c1bf98aa1d1a4bdb21f734e869b1eb8fc506aff9300b590002` | Frozen untouched |
| `phase2_controlled_capture.py` | `534` | `21,068` | `0o644` | `b379124b7771611aedfad9f6a87258c3fcae44ab1102c0864a760e2645b0c319` | Frozen untouched |
| `pre_rapl_baseline_snapshot.json` | `1` | `56,524` | `0o600` | `510a9a76a876e7b359203514cc09190147ef21a30a774b5176cdc8a1e0cd9b71` | Frozen untouched |
| `pre_rapl_baseline_certificate.json` | `1` | `18,065` | `0o600` | `ac191f235fec87357ee7a73987483ab5d1019721245cae1c1c6b2a7a1d44a8d4` | Frozen untouched |
| `raw_sensor_snapshot.json` | `1` | `65,599` | `0o600` | `35704929e5579ea89f6a0289ac3fa044e4dcd07a7c82e022284359704ae62bf5` | Frozen untouched |
| `sensor_tomography_certificate.json` | `1` | `21,873` | `0o600` | `b127d37b3f94a64bd8afbcb39f386d42e9f2ffcc6e542d86a8203909afdbdac7` | Frozen untouched |
| `phase2_controlled_snapshot.json` | `1` | `97,968` | `0o600` | `130a7ab018ed5e3291903bf7c2f7027172caa880cf44f77c6f876ce5122422dc` | Frozen untouched |
| `phase2_controlled_certificate.json` | `1` | `28,213` | `0o600` | `6379283a41723d96637c83a7217e099da477baddc9715ef68dcbb55913c47338` | Frozen untouched |
| `sensor_tomography_audit.py` | `1,202` | `54,604` | `0o644` | `8532380e5e0ae6332310b817fdeae502e21116aedaaaa8e8cfffd86fc561e33a` | R2 exact |
| `test_sensor_tomography_r5.py` | `876` | `53,835` | `0o644` | `1da1aa016b206d15d032bfd8f465c599038f5ae3003acf7a0a80d8baf3f531ef` | R2 exact |
| `BEYOND_LANGUAGE_SENSOR_REPORT.md` | `171` | `22,186` | `0o644` | `f4d072d5e7644d966140c6aa8c8cdad908943d35a785ae1f6db496bd17f84d36` | R2 exact (`10/10` rows) |

- **Static & AST Hygiene:** `0` home-path leaks, `0` CRLF, `0` ELF binaries, `0` null-device paths, `0` off-PR tags in markdown, `0` `local_raw_av` references in JSONs, `0` bare `assert`s / AST floats / `float()` / `.isdigit()` in `sensor_tomography_audit.py` and `test_sensor_tomography_r5.py`, `SRC_PYC=0`.

---

## 2. Adversarial Closure of All `4/4` `AUDIT-153` Findings (`S53-VER-01..04` — `100.0%` CLOSED)

1. **`S53-VER-01` [HIGH] CLOSED (`6/6` re-signed Phase 1B forgeries killed on BOTH direct `verify_certificate_dict` AND live CLI `FR0`):**
   - Forged `physical_partition_schur["mean_unexplained_variance_eta_q"] = "0"`, `mean_raw_offdiag_r2_q = "1"`, dropped `physical_partition_schur = None`, arbitrary `[0, 1]`/`[2, 3]` partition indices, dropped `landauer_thermodynamic_bridge = None`, and forged `blind_partition_schur["mean_raw_offdiag_r2_q"] = "1"` all rejected cleanly (`rc=2`, identical typed codes, `0` bypasses).
2. **`S53-VER-02` [HIGH] CLOSED (`82/82` v2.1 4-Surface Fuzzer + `11/11` Type-Smuggling Kills):**
   - Official upgraded v2.1 `zone_b_fuzzer`: **`82/82 PASS`** (`25/25 CLI + 19/19 VCD_CERT + 19/19 VCD_RAW + 19/19 VCD_PAYLOAD`, `bypasses=0, crashes=0`).
   - Direct adversarial type probes (`11/11` killed, `0` bypasses): same-value runtime float (`36.0`), `EvilInt`, `EvilStr`, `EvilDict`, `EvilList`, `canonical_json_bytes` on `NaN` and `Inf`, JSON unicode-escape lone surrogate `\\ud800`, and re-signed `bool`-in-`int` smuggling (`schur_inertia = [16, True, False]`, `s38_qfree_reversible_bits = False`, `blind_r2_labels` bools).
3. **`S53-VER-03` [MED] CLOSED (`2/2` Live CLI Hardlink Kills):**
   - Live CLI `--check` AND `--raw` on `st_nlink == 2` hardlinks both return `rc=2` with structured JSON `{"code": "HARDLINK_FORBIDDEN"}`.
4. **`S53-VER-04` [LOW] CLOSED (`9/9` re-signed Phase 2 forgeries killed on BOTH direct API AND live CLI):**
   - Forged `blind_cluster_gauge_ari_q = "0"`, `schur_gauge_exact_match = False`, Phase 2 `tau=12` `mean_asymmetry_a2_q = "0"`, deleted `by_lag["12"]`, forged `split_half_replication_exact` (`top10_arrow_sign_matches`, `split_half_cluster_ari_q`, dropped `None`), and off-grid IAAFT `p_mean_r2_q = "1/1000000"` / `p_mean_a2_q = "1/1000000"` all rejected cleanly (`rc=2`, `0` bypasses).
5. **Additional Edge & Determinism Checks (`100%` PASS):**
   - `main(123)` -> `rc=2 INVALID_ARGV`; symlinked `$PWD` -> `rc=2 SYMLINK_FORBIDDEN`; degenerate `d_dyn=0` and `d_dyn=1` raw snapshots -> typed `SensorAuditError(INERTIA_MISMATCH)` (`0` raw crashes).
   - **4-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`) + `umask 077`:**
     - `--self-test`: `45b643d7b564cec3d98d752ba5f673a8dfec7c15c30c97b697d70fa35d4a0159` ×4
     - `--check pre_rapl_baseline_certificate.json`: `00841415bbdcf860c9f4dffa438e2bb8ff46fc14692ed991ff5815f13883ff7b` ×4
     - `--check sensor_tomography_certificate.json`: `2daaae02d5ad48fdf5e8517c9f0adf8e698f1caec0967ebfd4dab83a61871779` ×4
     - `--check phase2_controlled_certificate.json`: `20c9cefe662426c8d9caa5ea88b45131efe90ee099605ee072ee3b895ad87d4a` ×4
     - `test_sensor_tomography_r5.py`: **`8/8 OK` ×4** (`30.81–37.62 s`) + **`umask 077` `8/8 OK`** (`33.43 s`).
   - **Dual Isolated 11-File `aletheia audit-check --strict-ancestors --safety-scan --scripts` (`aletheia-v21-upgrades` & `aletheia-v2`):** **`PASS` ×2** (`11` files, `4` py, `6` json, `2/2` R4 scripts passed, `0` findings, `0` failures).

---

## 3. Blocking Finding (`1` MEDIUM) & Informational Note

### `S53-R2-01` [MEDIUM — Blocking] Live Mutation Gate `FAIL` (`193/200`, `7` Genuine Survivors) & Whole-File AST `BoolOp` `69/72` (`3` Survivors)
- **Root Cause of Prior False `200/200` / `72/72`:** A full passing run of `test_sensor_tomography_r5.py` (including `test_07` replaying all `3` live frozen captures) takes `~31–44 s` single-threaded. Under `--workers 8 --timeout 60`, surviving mutants that run through `test_07` exceed `60 s` under CPU contention and get misclassified as `TIMEOUT` kills.
- **Clean-Room Live `publish/aletheia-fast-mutate` (`--guards require_ok --test-cmd "python3 -I -B test_sensor_tomography_r5.py -f" --max-mutants 0 --workers 4 --timeout 180`):** **`FAIL: 193/200` (`96.50%`, `survived=7`, `timeout=0`, `truncated=False`, `null_mutant=passed`)**:
  1. `M042` (`L188`, `guard_except_reject`, `except OSError:` in `_open_dir_chain` opening base dir)
  2. `M047` (`L223`, `guard_else_reject`, `if path.is_absolute(): ... else:` in `_split_path_parts` — relative-path branch and `_verify_logical_pwd` are untested in `test_sensor_tomography_r5.py`)
  3. `M048` (`L228`, `guard_except_reject`, `except OSError:` deleted-CWD `os.getcwd()` handler in `_split_path_parts`)
  4. `M061` (`L261`, `guard_require_call`, `require_ok(st.st_size <= max_bytes, ...)` — masked by streaming cap `L269` because `test_05` never asserts `os.read` is not called when `st.st_size > max_bytes`)
  5. `M065` (`L282`, `guard_except_reject`, `except UnicodeDecodeError:` in `parse_strict_json_bytes` — invalid UTF-8 bytes untested)
  6. `M076` (`L338`, `guard_except_reject`, `except (ValueError, RecursionError):` in `parse_strict_json_bytes` — malformed JSON syntax untested)
  7. `M129` (`L753`, `guard_require_call`, `require_ok(gauge_ari == 1, ...)` — masked by `L749`/`L877` because no test mocks `_indep_ari_q` returning `< 1` with matching cert field)
- **Clean-Room Whole-File AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`, `4` threads, `timeout=180`):** **`69/72` (`95.83%`, `timeout=3` genuine infinite loops, `3` `SUBCOND_DEL` survivors)**:
  1. `L136` (`_require_exact_int_list`: `SUBCOND_DEL 0` dropping `type(val) is list` — no test passes a `tuple`/`str` of exact matching length)
  2. `L651` (`verify_certificate_dict`: `SUBCOND_DEL 0` dropping `type(gt_ch) is list` — masked by `L654` raising the same `INVALID_CHANNELS` code on string elements)
  3. `L1041` (`split_half_replication_exact`: `SUBCOND_DEL 0` dropping `r[1] != 0` — no test covers a zero-direction tie where `dm_1 == dm_2 == 0`)
- **Required R3 Fix (Test-Only + Report Refresh; Zero Edits to `8` Frozen Core Files):** Add targeted unit tests in `test_sensor_tomography_r5.py` covering `M042/M047/M048/M061/M065/M076/M129` and the `3` `BoolOp` conditions (for `L651`, either assert `type(gt_ch) is list` with distinct code or simplify `L651`/`L654`), re-verify with `--workers 4 --timeout 180` (confirming `timeout=0` on `mutate` and `0` survivors on both `mutate` and `BoolOp`), and refresh the `2`–`3` manifest rows in `BEYOND_LANGUAGE_SENSOR_REPORT.md`.

### `S53-R2-NOTE-01` [LOW — Non-Blocking Informational] Unpinned Auxiliary Diagnostic Certificate Leaves
- Re-signed edits to `cluster_permutation_null["p_ari_q"]`, `qfree_vs_mfree_separation["cross_to_within_a2_ratio_q"]`, `physical_partition_schur["dark_mode_compression_factor_q"]` / `max_residual_offdiag_rho2_q`, `iaaft_null_sampled["available"] = False`, or an injected extra top-level payload key remain accepted (`valid=True`). Optional to tighten before public `Foundation-0/aletheia` staging; all headline algebraic invariants and all `4/4` `S53-VER-01..04` items are verified.
