# Independent Clean-Room Audit Report — `AUDIT-165` (`Track S65`: Two-Way Competing-Potential Barrier Turnover & Endoreversible Silicon Compute Unlocks)

- **Audit ID:** `AUDIT-165`
- **Auditor:** `gravity-probe` (independent clean-room audit; zero shared code with `Track S65` for all mathematical, Lean 4, and hardware telemetry recomputations; `0` live hardware capture re-runs; `0` GitHub writes)
- **Date:** `2026-11-24`
- **Target Bundle (strictly read-only):** `track-s65-two-way-barrier-and-jensen-compute-unlock/` (`11` files, `0o600` certificate `two_way_transfer_certificate.json`, SHA-256 `ea0e5ae60e175e73b6694a936f464a84db60aca8c82b433d4933add58d827f0d`)
- **Pinned Digests (`two_way_transfer_certificate.json`, `0o600`, `14,042` B):**
  - `file_sha256` / `--standalone --json`: `ea0e5ae60e175e73b6694a936f464a84db60aca8c82b433d4933add58d827f0d`
  - `payload_sha256`: `fdbd198cc8ef0adaeaff4d0667798447d59ee9a366ae4b93cc9b8d3cc0efe456`
  - `certificate_sha256`: `bf53497d93a249d3d384a64b8eb855328df83761ab5178932b59dff2965971c0`
- **Overall Verdict:** **`VERIFIED`** (`0` HIGH, `0` MEDIUM; `1` non-blocking LOW defense-in-depth note `S65-AUD-01` + `1` INFO rounding note `S65-AUD-02`). Every mathematical proof, Lean 4.36.0 kernel theorem & strict axiom allowlist check, static Lean 4 escape defense, live silicon hardware telemetry ratio, frozen `0.36B -> 0.5B -> 1.5B` cross-receipt check, adversarial tamper sweep (`2,406/2,406`), Zone-B fuzzer (`82/82`), live parallel mutation suite (`253/253`), whole-file AST `BoolOp` suite (`192/192`), 4-mode isolated parity + `umask 077`, and dual `audit-check` passed `100.0%`.

---

## 1. Frozen 11-File Manifest & Static Hygiene Verification

All `11/11` files in `track-s65-two-way-barrier-and-jensen-compute-unlock/` match `TWO_WAY_TRANSFER_REPORT.md` §3 byte-for-byte with `SRC_PYC = 0`, `SRC_LAKE = 0`, `SRC_ELF = 0`, `0` CRLF, `0` leaks, `0` null-device refs, `0` bare `assert`s, `0` AST float literals, and `0` `.isdigit()` calls:

| File | Lines | Bytes | Mode | Verified SHA-256 | Hygiene |
| :--- | ---: | ---: | :---: | :--- | :--- |
| `lean-toolchain` | `1` | `25` | `0o644` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | `leanprover/lean4:v4.36.0`, `0` CRLF |
| `lakefile.toml` | `6` | `116` | `0o644` | `e108788f37b5015a164064cf7cd044b7263cae956697e81bb24f4d3b59af2ed9` | Pure-Init, `0` external deps |
| `TwoWayTransfer.lean` | `615` | `33,865` | `0o644` | `ba45f37bf96dab5e580df20aa0c656fdfceb59c69f83d2509ff4f89c226d46ca` | `0` imports, `0` `sorry`/`axiom`/`native_decide`/`unsafe`/`partial` |
| `two_way_silicon_probe.c` | `401` | `14,918` | `0o644` | `ef1fe7b327fb72320022f59dbf02cdf5c4cef4f30af48ac66620d6a49997f559` | Pure C11/pthreads RAPL reader; `0` floats/audio/camera/display/GPU |
| `two_way_silicon_live_results.json` | `33` | `6,550` | `0o600` | `6bf858811bf7b9119790cc006270d8be93f464385627939d0297ecd4fa36f671` | Pure-integer live telemetry (`0` floats) |
| `mlos_zone_b_receipt.json` | `93` | `2,642` | `0o600` | `bf13ff15117b3e58746b2aefe0cc7477052e82f784be4f7d44c3b8310ad9a91e` | `clean_hardware_run=true`, `anomalies=[]`, `exit_code=0`, GPU `P8` / `2 MiB` |
| `two_way_transfer_oracle.py` | `1,013` | `42,495` | `0o644` | `a5c0639aeb49b6ef554f01a7b04d9561ff4f2d974365a7a9e5df81134325ef15` | `0` bare `assert`, `0` AST floats, `0` `.isdigit()` |
| `two_way_transfer_audit.py` | `1,000` | `45,369` | `0o644` | `5fccd441ff08dbc1fffe5149bd27d36a21feea4c686810edf1b53777cb2208ba` | `0` bare `assert`, `0` AST floats, `0` `.isdigit()` |
| `test_two_way_transfer_r5.py` | `963` | `61,491` | `0o644` | `fff08f50819cffd3488996dc1b1f345a929eb043ae731707301787de8b7bed06` | `0` bare `assert`, `0` AST floats, `0` `.isdigit()` |
| `two_way_transfer_certificate.json` | `1` | `14,042` | `0o600` | `ea0e5ae60e175e73b6694a936f464a84db60aca8c82b433d4933add58d827f0d` | Exact canonical compact ASCII JSON + LF |
| `TWO_WAY_TRANSFER_REPORT.md` | `97` | `13,353` | `0o644` | `7b8944bc29738582553c99a1fe8a660d9c919fca5b1f6af969b97f4adaec217c` | `0` CRLF, `0` leaks, `0` null-device refs |

---

## 2. Live `Lean 4.36.0` Kernel, Non-Vacuousness, Static Lexer & Strict Axiom Allowlist Audit

- **Standalone Kernel & Clean-Copy `lake build`:** Live `Lean 4.36.0` (`x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release`) compiled `TwoWayTransfer.lean` with `RC = 0`, `0` warnings, `0` stderr, and `0` imports. Clean-copy `lake build` succeeded (`Build completed successfully (4 jobs)`, `RC = 0`, `.lake/` removed cleanly).
- **Exact `#print axioms` Footprint (`10/10` Verified):**
  - `8/10` universal parametric `∀` theorems over unbounded `Int` depend strictly on `[propext, Quot.sound]` (`0` `Classical.choice`!).
  - `2/10` exact witnesses (`qwen_smollm_scale_flip_exact_witness`, `measured_silicon_efficiency_witness`) depend on zero axioms `[]`.
- **Live Non-Vacuousness Proof (`RC = 0`):** Instantiated all `8/8` universal `∀` theorems with concrete positive integer witnesses in a clean-room Lean 4.36.0 file checking all hypotheses simultaneously (`NONVAC_8_UNIVERSAL_LIVE_LEAN_RC = 0`).
- **All `15/15` Canonical Lean 4 Escapes + `S59-AUD-01` Live Double-Layer Check:**
  - `two_way_transfer_oracle.static_lean4_source_check` blocked **`15/15`** canonical escapes (`12/12` `#1976` `decide +native`/`DecideConfig`/guillemet/indirect/field-punning + `3/3` `#2004` `EvilChar`/`EvilRaw`/`EvilInterp`).
  - Live end-to-end `run_live_lean_module` and `parse_print_axioms_output` enforce the strict allowlist `STANDARD_LEAN4_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}`: both live `Lean 4.36.0` `by native_decide` (`<thm>._native.native_decide.ax_1_1`) and custom `axiom backdoor : False` (`[backdoor]`) are rejected at **BOTH** the static gate (`LEAN4_NATIVE_DECIDE` / `LEAN4_AXIOM`) AND, even with the static gate bypassed, at the live `#print axioms` allowlist (`FORBIDDEN_LEAN_AXIOM`).

---

## 3. Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation (Hardware & Frozen LLM Receipts)

An independent clean-room Python 3 script (importing zero code from `Track S65`) recomputed every certificate digest, telemetry ratio, and cross-track frozen LLM trajectory:

- **Privacy & Ring-0 Provenance:** Confirmed `privacy_locks = {audio_capture_accessed: false, camera_accessed: false, display_modified: false}`, `mlos_zone_b_receipt.json` (`bf13ff15...`, `clean_hardware_run = true`, `anomalies = []`, `exit_code = 0`, GPU `P8` / `2 MiB` KMD baseline at start & end), and `two_way_silicon_probe.c` source inspection (pure C11/pthreads `intel-rapl` sysfs reads, deterministic order-invariant checksums, interleaved opposite-order trials).
- **Live Silicon Idle & Vendor-Scale Obstruction:** Recomputed `idle_pkg = 64.574 W` vs. `idle_psys = 4.435 W` (`psys < pkg` confirms uncalibrated platform scale on `psys`, handled strictly via dimensionless scale-invariant ratios).
- **Live Experiment A (`W_A = 4,800` blocks = `5,033,164,800` exact ops, `4T`, checksum `b2da26c4ad818ec3` conserved `10/10`):**
  - Summed `pkg_uj` match Lean Theorem 10 integers exactly: `race_free = 76,941,453`, `burst1 = 190,394,716`, `paced40 = 203,802,822`, `burst4 = 204,815,028`, `paced100 = 206,299,216`.
  - Exact ratios: `burst1/race = 2.474540x`, `paced40/race = 2.648804x`, `burst4/race = 2.661959x`, `paced100/race = 2.681249x`; C-state wakeup overhead inside fixed `1500 ms` window: `paced40 = +7.04%`, `paced100 = +8.35%`.
- **Live Experiment B (`W_B = 3,360` blocks = `3,523,215,360` exact ops, `p in {1,2,4,6,8,12,16}`, checksum `a0f68ce8e7c05f78` conserved `14/14`):**
  - Strict monotone `pkg_uj` descent (`18,374,038 < 21,150,275 < 30,154,708 < 36,267,729 < 52,765,001 < 61,111,966 < 140,185,065`) and wall sums (`234,885`, `418,082`, `2,007,374`) match Lean Theorem 10 identically.
  - Exact ratios: `1T/8T = 4.649x`, `1T/16T = 7.630x`, `8T/16T = 1.641x`, dimensionless `psys` `1T/8T = 4.738x`, `1T/16T = 8.020x`.
- **Frozen `0.36B -> 0.5B -> 1.5B` LLM Receipts (`18/18` Exact `Fraction` Matches):** Independently cross-checked against BOTH frozen empirical JSON receipts on disk (`42ad90b1...` for `SmolLM2-360M` & `Qwen2.5-0.5B`, and `9155e1b6...` for `Qwen2.5-1.5B`): WikiText-2 `H16` `+22.51% -> +9.69% -> -3.37%` (`Block-H2 -8.82%`), Python `H16` `+23.32% -> +4.05% -> -4.71%` with strict sub-barrier band at `0.5B` (`Block-H2 -0.46% < 0 < +4.05%`).

---

## 4. Adversarial, Parity, Mutation, BoolOp & Official Gate Results

All executed inside isolated `0o700` snapshots (subsequently deleted, `GP_SNAPS = 0`):

| Gate / Probe | Result | Exact Evidence |
| :--- | :---: | :--- |
| **4-Mode Isolated Parity + `umask 077`** | **PASS** | `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`: `0`-arg `f0376670...` ×4, `--standalone --json` `ea0e5ae6...` ×4, `--check` `7923b5cb...` ×4, `12/12 OK` ×5, `umask 077 OK` |
| **v2.1 4-Surface Zone-B Fuzzer** | **PASS** | **`82/82`** (`25 CLI + 19 FR1 + 19 FR0 + 19 SEC`, `bypasses = 0`, `crashes = 0`, `baseline_ok = True` ×4) |
| **Exhaustive Re-Signed Tamper Sweep** | **PASS** | **`2,406/2,406` killed (`0` survivors)**: `1,954` leaf tampers (bool/int/str/float/subclass/`bool`-in-`int`) on direct `SEC` & re-signed `FR0` + `452` container extra-key/del-key/list-pop/list-dup tampers |
| **Hostile CLI / IO / `$PWD` / Zero-Div Probes** | **PASS** | `--write --json` (`rc=2`, no file created), `main(123)` (`rc=2`), `chmod 500` dir (`TwoWayTransferError`), `st_nlink=2` read & write (`HARDLINK_FORBIDDEN`), `verify_live_lean=0/1/"true"` (`INVALID_BOOL_TYPE`), `wall_us`/`pkg_uj`/`psys_uj=0` (`INT_OUT_OF_RANGE`, zero `ZeroDivisionError`), surrogate/NUL `$PWD` (`INVALID_UTF8_SURROGATE`/`NUL_BYTE_FORBIDDEN`) |
| **Live `aletheia-fast-mutate` (`--guards require_ok`)** | **PASS** | `oracle.py` **`93/93` (`100.0%`)** + `audit.py` **`160/160` (`100.0%`)** = **`253/253` (`100.0%`, `survived = 0`, `truncated = False`, `null_mutant = passed`)** |
| **Whole-File DFS AST `BoolOp`** | **PASS** | `oracle.py` **`139/139` (`100.0%`)** + `audit.py` **`53/53` (`100.0%`)** = **`192/192` (`100.0%`, `survivors = []`)** |
| **Dual `aletheia audit-check --lean-audit`** | **PASS ×2** | Both `aletheia-v2` and `aletheia-fix-lean-gates-v2`: `11` files, `2/2` R4, `1/1` Lean clean, `0` findings/notices/safety/ancestors/leaks/CRLF/pyc |

---

## 5. Non-Blocking Notes (Recommended if Later Staged to External PR)

- **`S65-AUD-01` (LOW — Non-Blocking Defense-in-Depth):** `two_way_transfer_audit.py:427-428` (`write_regular_bytes_safe`) loops `while written < len(view): written += os.write(fd, view[written:])` without checking `n > 0`. While POSIX guarantees non-zero progress on regular files, adding `require_ok(n > 0, "FILE_WRITE_ERROR", ...)` prevents a theoretical spin loop under fault-injected short writes.
- **`S65-AUD-02` (INFO — 1-ULP Prose Rounding):** `TWO_WAY_TRANSFER_REPORT.md:37,43` prints `2.474×` for `190,394,716 / 76,941,453 = 2.474540...×` (truncated rather than half-up rounded to `2.475×`). The pinned exact rational in `two_way_transfer_certificate.json` and the Lean Theorem 10 bound (`> 2.47×`) are both exact.
