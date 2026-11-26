# External & Deterministic Delta-3 Audit Report — `quotient-lp-bounds` (`S154` Exact Farkas & Delsarte, `#4134`)

- **Audit ID / Priority Item:** `AUDIT-QUOTIENT-LP-S154-DELTA3` (`#4134`)
- **Repository / Branch / Commit:** `publish/quotient-lp-bounds-exact-farkas-delsarte` (`feat/exact-farkas-delsarte-certificate-bench`, `HEAD = df74659f7663d8d8096ff64bfc00da4a47dc566e`, parent `4f6ce213bdfeceb1f7346d4bfe30dda56907fb1f`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `7` changed/added study & test files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator (from Delta-2 `muse 1.4.25` / `muse-wonder-full-1.0`): **`claude 2.1.332`** (`Read,Grep,Glob`, read-only archive snapshot, `5,969 B` / `57` lines, `RC=0`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `SHA256SUMS -c`, `aletheia audit-check`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `discover -s tests`, `284/284` dual `aletheia mutate`, `66/66` whole-file AST `BoolOp`, live `symlink`/`FIFO (read)`/`depth=33`/`4400-digit` probes, and live `--write <fifo>` hang reproduction (`timeout 2 -> RC=124`)
- **Overall Verdict:** **`NEEDS-FIX`** (`HIGH 0 · MED 1 · LOW 7` — prior Delta-2 HIGH/MED findings closed, 1 new blocking `MED` live-reproduced)

---

## 1. Audited Artifact SHA-256 Manifest (`7` Files, Repo == Archive)

| File | SHA-256 |
|---|---|
| `studies/exact_farkas_delsarte_bench/README.md` | `3748473499750b26824a0da2d5010cc42f18ecc08114494c970a254a5f776448` |
| `studies/exact_farkas_delsarte_bench/REPORT.md` | `cd28bee896a090c520f30b8332139b33968a25e6c6838f089082ea7d062ab62f` |
| `studies/exact_farkas_delsarte_bench/exact_farkas_delsarte_certificate.json` | `29d44be839d5df2f392805133265e8c07799c217a43cdd665bc8f97dc433dca5` |
| `studies/exact_farkas_delsarte_bench/test_exact_farkas_delsarte_r5.py` | `09981614afabda1a5cc9ec11bbf147faf42baa295d0858982e025760ed1c4e05` |
| `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py` | `9e2bebb4f0a28a99116b1b119b380f5ab6c453a14dc86d975b6db113d8242668` |
| `studies/exact_farkas_delsarte_bench/wallclock_benchmark_receipt.json` | `0b82f05db8ab0d68d61ef2d7e66efeaa0639cde85b9edac572699290afc6324f` |
| `tests/test_exact_farkas_delsarte_bench.py` | `9eac753be76eaa5c7f7027f60fb7c685a033454e031fd4af83c717dbc88f3ada` |

---

## 2. Deterministic, Mutation, & Live Probe Matrix

| Gate | Scope / Command | Observed Result |
|---|---|---|
| Mergeability & `SHA256SUMS` | `git merge-tree --write-tree origin/main HEAD`; `sha256sum -c SHA256SUMS` | **`RC=0`**; **`7/7 OK`** (existing repo artifacts untouched) |
| `aletheia audit-check` | `studies/exact_farkas_delsarte_bench` (`6` files, `2/2` R4, `--strict-ancestors --safety-scan --strict-unseeded`) | **`PASS`** (`passed: True`, `0` leaks/syntax/bare-asserts/safety/path findings) |
| `3× -I` CLI & Test Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`--check exact_farkas_delsarte_certificate.json --require-pinned`, `test_exact_farkas_delsarte_r5.py`, `discover -s tests`) | Bit-identical stdout SHA-256 `a4e10a0204d4e85ca532f72a8558afc01e47974e77153ae699f050e6f007cab1` ×3; R5 **`7/7 OK ×3`** (`10.751s`, `11.072s`, `10.371s`); `discover -s tests` **`27/27 OK`** (`13.096s`) |
| Dual `aletheia mutate` | `verify_exact_farkas_delsarte.py` (`--max-mutants 0 --timeout 180` in `default` & `--guards require_ok`) | **`284/284 = 100.0%` KILLED** (`default`) & **`284/284 = 100.0%` KILLED** (`require_ok`), `0` survived, `null_mutant=passed`, `truncated=False` |
| Whole-File AST `BoolOp` | All `And`/`Or` swaps across `verify_exact_farkas_delsarte.py` | **`66/66 = 100.0%` KILLED** (`0` survived) |
| Read & JSON Live Probes | `SYMLINK`, `FIFO (read)`, `depth=33`, `4400-digit` int | All exit **`RC=2`** (`SYMLINK_FORBIDDEN`, `NOT_REGULAR_FILE`, `JSON_MAX_DEPTH_EXCEEDED`, `JSON_INT_DIGIT_LIMIT`) |
| Live FIFO Write Probe (**MED-1**) | `timeout 2 verify_exact_farkas_delsarte.py --write out.fifo` (no reader) | **`RC=124` (hung until 2s SIGTERM timeout)** — live-confirmed |

---

## 3. Closure of Prior Delta-2 Findings + New Blocking MED-1

### Prior Delta-2 Findings
- **Prior HIGH-1 (`load_strict_json` / read I/O & depth):** **Closed on read path**, one write gap remains (**MED-1** below). Reads open with `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` (`verify_exact_farkas_delsarte.py:41`), verify `S_ISREG` (`:541`), enforce 1 MiB cap (`:544-550`), run pre-`json.loads` `_check_json_raw_depth` (`:576-596` at `:616`), enforce `MAX_INT_DIGITS` (`:256,:599-602`), and self-hash via `O_NOFOLLOW` (`:1307`).
- **Prior HIGH-2 (`verify_ast_purity` closed allowlist):** **Closed (`NONE` + `2 LOW`)**. Enforces import allowlists (`:97-118`), `FloorDiv`/`Mod` bans (`:423-424`), `type(x) is` (`:375-376`), restricted `__mro__` generator (`:377-397`), `Fraction`/`pow` rules, and `132` snippet + `1` non-string R5 controls (`r5.py:156-291`).
- **Prior MED-3 (ReDoS / energy policy regex):** **Closed (`NONE`)**. Bounded linear-time regexes (`:149-161`) catch `'energy: 12'`, `'power = 45'`, `'rapluj'` across `93` bad (`r5.py:299-317`) and `54` clean values (`:318-330`, e.g. `'j = 3'`, `'3 w/o pinning'`) with timed ReDoS test (`:336-348`).
- **Prior MED-4 (`REPORT.md` / `README.md` accuracy):** **Closed for math/imports/benchmark parity (`1` doc tie-in to MED-1)**. All timing ratios (`sum = 497,382,822 + 64,974,476 = 562,357,298 ns`), Krawtchouk dual, Quotient LP (`535/4`), Farkas (`-32/113`), local cones, and `53-TET` comma (`3^53 - 2^84`) verified exact.

### New Blocking Finding (`1 MED`, Live-Reproduced)
- **MED-1 (Write-Only FIFO Hang & Doc Mismatch):**
  - **Locations:** `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py:42` (`_WRITE_NOFOLLOW_FLAGS = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW`) & `:560-573` (`write_regular_bytes_nofollow`), `test_exact_farkas_delsarte_r5.py:442-454`, and `studies/exact_farkas_delsarte_bench/REPORT.md:15, :77`.
  - **Root Cause:** `_WRITE_NOFOLLOW_FLAGS` omits `os.O_NONBLOCK`. Opening a FIFO with `O_WRONLY` and no active reader blocks inside the `os.open(...)` syscall at `:563` before `stat.S_ISREG(os.fstat(fd).st_mode)` at `:565` can reject it (`--write` or `--benchmark` to a FIFO hangs indefinitely; `timeout 2 ... --write out.fifo` exited `RC=124`). Meanwhile `REPORT.md:15` and `:77` state that write paths refuse FIFOs via `O_NOFOLLOW | O_NONBLOCK`, and R5 (`:452-453`) tests only `/dev/null` on the write path.
  - **Required Fixes:**
    1. Add `os.O_NONBLOCK` to `_WRITE_NOFOLLOW_FLAGS` (`:42`) — note POSIX/Linux `open(..., O_WRONLY | O_NONBLOCK | O_NOFOLLOW)` fails immediately with `ENXIO` if a FIFO has no reader, or reaches `S_ISREG` refusal cleanly if a reader exists — and handle/map `OSError` cleanly to `NOT_REGULAR_FILE` / structured `RC=2`.
    2. Add R5 regression tests asserting `write_regular_bytes_nofollow` (and CLI `--write` / `--benchmark`) fail closed (`RC=2`, sub-second) when targeting both an unread FIFO and a directory (without hanging).
    3. Re-verify `REPORT.md:15, :77` accuracy after the fix.

### Non-Blocking Low Observations (`7 LOW`)
1. `json.loads` AST check (`:457-463`) requires bare `ast.Name` bindings for `parse_float=`/`parse_constant=` rather than restricting them specifically to `_reject_float`/`_reject_non_finite` (accurately described in `REPORT.md:14`).
2. Module attribute allowlisting covers `math`, `sys`, `time`, `json`, `os` specifically (remaining allowlisted modules rely on runtime/return checks).
3. `README.md:11` mentions `parse_float=` without mentioning `parse_constant=`.
4. `test_exact_farkas_delsarte_r5.py:145-146,:151-154` assert counter fields (`0`) unconditionally returned by `verify_ast_purity` (`:482-488`), while real coverage rests on the `132` negative snippets.
5. `BENCH_ENERGY_STATUS_BAD` test naming (`:961,:1020`) triggers `JSON_ALLOWLIST_SMUGGLE` cleanly under the closed allowlist.
6. `O_NOFOLLOW` applies to the final component (`open` without full-ancestor `dir_fd` walk), and `--write` truncates directly rather than write-temp-rename.
7. CI `verify.yml:29` and `SHA256SUMS` pin existing repo files/artifacts (sub-process timeout `120s`, job timeout `5m`; live R5 completed in `10.4s–11.1s`).

---

## 4. Verdict

**`NEEDS-FIX`** — Prior Delta-2 HIGH/MED findings are closed (`284/284` dual `mutate`, `66/66 BoolOp`, `audit-check PASS`, `3× -I` parity), **but `MED-1` blocks merge/ship:** add `os.O_NONBLOCK` to `_WRITE_NOFOLLOW_FLAGS` (`:42`), add unread-FIFO & directory write R5 tests, and keep `REPORT.md:15, :77` aligned.
