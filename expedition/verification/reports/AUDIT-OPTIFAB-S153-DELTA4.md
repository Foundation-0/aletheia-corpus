# External & Deterministic Delta-4 Audit — `optifab` `S153` Biomimetic × Historical Mechanics (`#4111`)

- **Timestamp (UTC):** `2026-11-26T20:03:00Z`
- **Target Repo & Branch / Commit:** `publish/optifab-biomimetic-historical-mechanics` (`feat/biomimetic-historical-exact-mechanics @ 7928950994aa678dd9bcb732b043aa105257fdec`, parent `9cb16c701d349a9b4ac58b3465aa15c9b68279e0`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `5` study files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator (from Delta-3 `claude 2.1.332` / `hermes v0.23.4`): `muse 1.4.25` (`muse-wonder-full-1.0`, read-only archive snapshot, `7,155 B`, `RC=0` — completing U4, U5/Machin, and `CLI/main()` review; paired with partial fast run `3,540 B` confirming prior Delta-3 findings `NONE` across U1–U3)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `aletheia audit-check`, `3× -I` parity, `4/4` R5 suite, `159/159` dual `aletheia mutate`, `50/50` `BoolOp`, and direct live short-`os.write` + closed-pipe `BrokenPipeError` reproductions
- **Overall Verdict:** **`NEEDS-FIX`** (`HIGH 0 · MED 2`, both live-reproduced)

---

## 1. Audited Artifact SHA-256 Manifest (`5` Files, Repo == Archive)

| File | SHA-256 |
|---|---|
| `studies/biomimetic-historical-exact-mechanics/README.md` | `ac8e088e7317aceb88a1db98c5eab048787463e42685043b03bb18a7f08202bb` |
| `studies/biomimetic-historical-exact-mechanics/REPORT.md` | `d7a8c8b4fd762fc8d28fec5f1b4517cfc3a260929b8d9e101f38d84b21cbca2f` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py` | `5fa002e3c779186729d9327957c8c268fa77a1c5eed74863711f0e55dc9b60acc` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_certificate.json` | `6c62691a8bc3fa5f0c67630febc4461f3c1ced4e36cc3d47df3ce6d32e8640e4` |
| `studies/biomimetic-historical-exact-mechanics/test_biomimetic_historical_mechanics_r5.py` | `21429a085154d0c6935339f33f7cb7731d2b1135c03220fbf52766fbe324289a` |

---

## 2. Deterministic & Mutation Baseline (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts biomimetic_historical_mechanics_audit.py test_biomimetic_historical_mechanics_r5.py` | **`PASS`** (`passed: True`, `0` CRLF / pycache / leaks / bare asserts / safety findings, `2/2` R4 passed) |
| `3× -I` CLI & R5 Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`--standalone`, `--check --expected-source-sha256`, `test_biomimetic_historical_mechanics_r5.py`) | Bit-identical stdout SHA-256 `6c62691a8bc3fa5f0c67630febc4461f3c1ced4e36cc3d47df3ce6d32e8640e4` (`--standalone`) & `f6f8ca977d2620a68b7596042744903d399faa24698ed47811b582c9dd09b3e3` (`--check`); **`4/4 OK ×3`** (`10.607s`, `9.440s`, `9.000s`) |
| Dual `aletheia mutate` | `mutate studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py --max-mutants 0 --timeout 60 --workers 4` (`default` & `--guards require_ok`) | **`159/159 = 100.0%` KILLED** (`default`) & **`159/159 = 100.0%` KILLED** (`require_ok`), `0` survived, `null_mutant=passed`, `truncated=False` |
| Whole-File AST `BoolOp` Sweep | Direct `and <-> or` sweep across `biomimetic_historical_mechanics_audit.py` | **`50/50 = 100.0%` KILLED** (`0` survived) |

---

## 3. Confirmed Findings Blocking Ship (`0 HIGH · 2 MED`)

1. **[MED-1] `write_certificate_file` ignores partial `os.write()` return count (`studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py:2095-2108`, `test_...r5.py:226-227`):**
   - `os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | O_NOFOLLOW | O_NONBLOCK, 0o644)` truncates any existing target file and calls `os.write(fd, raw_bytes)` once without looping over short writes or verifying total bytes written (`n == len(raw_bytes)`).
   - `test_biomimetic_historical_mechanics_r5.py:226-227` mocks only `os.write` raising `OSError("disk full")`, leaving partial `os.write` untested.
   - **Live Repro:** Monkeypatching `os.write` on `/dev/shm/cr_optifab_d4/...` to write `10` bytes (`b[:10]`) caused `write_certificate_file(out_p)` to return normally (`RC=0` equivalent) while leaving a corrupt `10`-byte file (`b'{\n  "certi'`) instead of the `7,695`-byte certificate (`OPTI_MED1_SHORT_WRITE_RETURNED_CLEAN: wrote=10B vs orig=7695B`).
   - **Fix:** Loop `while view:` advancing offset and raising `MechanicsAuditError("WRITE_ERR", ...)` if `os.write` returns `<= 0`, plus add an R5 short-write unit test (avoiding silent truncation on `O_TRUNC` / checking short-write rejection).

2. **[MED-2] Unflushed stdout + unguarded `sys.stderr.write` violate the structured `RC=2` no-traceback contract on closed/broken pipes (`studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py:2126-2150`):**
   - `main()` writes JSON to `sys.stdout` (`:2132, :2138, :2142`) and immediately returns `0` without calling `sys.stdout.flush()` inside `try`. Buffered stdout flushes after `main()` returns `0` to `raise SystemExit(...)`, bypassing the `except OSError` handler (`:2144`). Moreover, `:2145` writes `sys.stderr.write(...)` outside nested protection.
   - **Live Repro:** Running `biomimetic_historical_mechanics_audit.py --standalone` with stdout connected to a closed pipe (`r, w = os.pipe(); os.close(r)`) exited **`RC=120`** with stderr `"Exception ignored while flushing sys.stdout:\nBrokenPipeError: [Errno 32] Broken pipe\n"`. When both `sys.stdout` and `sys.stderr` raise `BrokenPipeError`, `main()` also exits **`RC=120`**.
   - **Fix:** Flush `sys.stdout` inside `try` before `return 0`, map `BrokenPipeError`/`OSError` on `stdout` cleanly (redirect/neutralize or `return 2` safely while guarding `sys.stderr.write`), and add closed-pipe `--standalone`/`--check`/`--write` R5 subprocess tests.

- **Non-Blocking Low Observations (`4 LOW` from `muse-wonder-full-1.0`):** (1) `REPORT.md:77` labels compression control `w_e < 0` while `audit.py:1701` keeps `w_sp = +1`; (2) `REPORT.md:80` cites internal `U1` 2x2 comparands (`audit.py:1207`); (3) `audit.py:447` does not assert `PI_LO < PI_HI` explicitly (`test_r5.py:667` pins digits externally); (4) `OverflowError` absent in `:2144` & `parse_args()` outside `try` at `:2125`.

---

## 4. Verdict

**`NEEDS-FIX`** — Delta-3 closures across `parse_int`, energy regex, ancestor symlinks, U1–U5 math, `159/159` dual mutation, `50/50 BoolOp`, and `audit-check` all pass, but live-confirmed **MED-1** (`os.write` partial short-write silent corruption) and **MED-2** (closed-pipe `BrokenPipeError` `RC=120`) block ship.
