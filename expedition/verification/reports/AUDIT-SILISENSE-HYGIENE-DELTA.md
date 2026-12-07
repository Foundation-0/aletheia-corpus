# External & Deterministic Delta Audit — `silisense` Issues `#3`/`#7`/`#9` Hygiene & Receipt Pins (`#4099`)

- **Timestamp (UTC):** `2026-11-26T19:43:00Z`
- **Target Repo & Commit:** `publish/silisense-issue3-7-9-hygiene` (`fix/issue-3-7-9-hygiene-and-pins @ 16b045f3e4e3c19717a1b651c90d69e64c643339`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `4` changed files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator: `hermes v0.23.4` (`-t file --ignore-rules`, read-only archive snapshot, `8,944 B`, `RC=0` — disjoint from `#4036` `claude 2.1.332`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `make audit-hygiene`, `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`, `3× -I` `tests/run_all.py` & `silisense/readme_pins.py --json`, `aletheia mutate`, live `--silikernels-root` check, and live FIFO/symlink/UTF-8/`4400`-digit/`PYTHONINTMAXSTRDIGITS=0` probes
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 4 non-blocking notes`)

---

## 1. Audited Artifact SHA-256 Manifest (`4` Changed Files)

| File | SHA-256 |
|---|---|
| `Makefile` | `5107fcb10841557478c942daab627b122e687f9abbd7082b858252063fdff669` |
| `README.md` | `34fb6d20a0e2b97908d5493ca1ffa8e8b303ddda38e5cbd1d0f50be0e54f2f3b` |
| `silisense/readme_pins.py` | `a17b6d1a8221aaa195d5f4613a189f7f54b5601cf9f7999cd405ff1fbfe72830` |
| `tests/test_readme_receipt_pins_r5.py` | `fc02d3ce32cf2cd125d2d310a9d261bae7a7ab3792d6f3da463322625a632fa1` |

---

## 2. Deterministic, Mutation, & Live Verification Matrix (`PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| Full `3× -I` Repository Suite | `python3 {-I -B, -I -O -B, -I -B -W error} tests/run_all.py` | Bit-identical stdout SHA-256 `a8ff0574f9b1f3405738939730e7e3951be78d48487c8d19b3a66b1423dd6bb8` (`3/3` modes) |
| `make audit-hygiene` | Hygiene R5 + `readme_pins.py` + `test_readme_receipt_pins_r5.py` (`3/3 OK`, `0.677s`) | **`PASS`** (`pins=8`) |
| `3× -I` Pin Verifier Parity | `python3 {-I -B, -I -O -B, -I -B -W error} silisense/readme_pins.py --json` | Bit-identical stdout SHA-256 `101f9f737cb9a25d7c7457a6d54e955aac4ce0d189a01490c36f93088ac87471` (`3/3` modes) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts silisense/readme_pins.py tests/test_readme_receipt_pins_r5.py` | **`PASS`** (`passed: True`) |
| `aletheia mutate` | Mutation sweep on `silisense/readme_pins.py` | **`67/67 = 100.0%` KILLED** (`0` survived, `passed: True`) |
| Live Companion Check | `--silikernels-root` against live `silikernels-h19d-smem-canary` (`b3712675...`) | **`PASS`** (`6709ebd4...`) |
| Hardening & Negative Probes | FIFO (`ERR_NOT_REGULAR_FILE`), intra-repo symlink (`ERR_SYMLINK_FORBIDDEN`), `65`-digit / `4400`-digit companion JSON (`ERR_BAD_DECIMAL`), bad UTF-8 README (`ERR_BAD_README`) & companion (`ERR_RECEIPT_PARSE`) | All fail closed with structured `SiliSenseError` / `RC=2`, zero tracebacks |

---

## 3. Closure of Prior `#4036` Findings

1. **Prior HIGH #1 (Unique bullet + anchored regex):** Closed via `_extract_unique_bullet` (`silisense/readme_pins.py:383-388`) and context-anchored backtick patterns (`:453-497`). HTML comment decoys on the bullet line, duplicate bullets, swapped V1/V2/V3 numbers, and appended-digit tampering (`= 27.40791`) all fail closed (`ERR_README_SECTION`). Exact-Q speedups (`249.32 / 27.4079` -> `9.097` 3dp / `9.0966` 4dp; `249.3671 / 27.4079` -> `9.098×`) match `README.md:58`.
2. **Prior MED #2 (`dir_fd` `O_NOFOLLOW` traversal, full 64-hex pin, `git` sanitization):** Closed via `_read_rel_bytes_under_root_nofollow` (`:135-185`), `PINNED_ZONE_B_FULL_SHA256` (`:47-50,:354-379`), and `_run_git` / `_verify_git_pin_if_repo` (`:285-316`) stripping `GIT_*` env vars and refusing symlinked `.git`.
3. **Prior MED #3 (Digit/depth/byte caps & UTF-8 handling):** Closed via `MAX_DEC_DIGITS = 64` pre-`int()` enforcement (`:40,:188-191,:236,:268-276`), iterative `_check_json_depth <= 64` (`:194-206`), `MAX_FILE_BYTES = 4 MiB` (`:39,:104,:109`), and `ERR_RECEIPT_PARSE` / `ERR_BAD_README` (`RC=2`).
4. **Prior LOW #4 (Energy regex, `Makefile`, R5 non-vacuity):** Closed across `_FORBIDDEN_README_ENERGY_RE` (`:76-83`, live `README.md` clean including `:60` disclaimer), phony `make audit-hygiene` (`Makefile:3,26-29`), and non-vacuous mutation-killing tests (`test_readme_receipt_pins_r5.py:120-510`).

---

## 4. Non-Blocking Observations (`LOW 4`)

1. **`silisense/readme_pins.py:387`:** Checks `<!--` / `-->` on the matched single bullet line rather than across a multi-line `<!--\n...\n-->` block (no wrong numeric pin accepted).
2. **`README.md:58`:** Explanatory parenthetical prose (`249.32 / 27.4079 = 9.0966 at 4 dp`) is outside the 8 machine-checked bullet regexes; non-pin diagnostic integers (`16/16`, `1/1`, `512`, `256`) remain outside pin scope.
3. **`silisense/readme_pins.py:304-307`:** Rejects symlinked `.git` directly and does not special-case regular-file `.git` gitdir pointers or `HOME` git config, though receipt bytes are independently pinned via SHA-256.
4. **`silisense/readme_pins.py:530-539`:** `main()` catches `SiliSenseError`, leaving hypothetical `MemoryError` or `finally: os.close` `OSError` to fail closed at exit code `1`.

---

## 5. Verdict

**`PASS`** — All prior blocking findings verified closed (`0 HIGH`, `0 MED`), `100%` `67/67` mutation kill rate, bit-identical `3× -I` `tests/run_all.py` + `readme_pins.py`, live `silikernels` companion check clean, and disjoint `hermes v0.23.4` audit `PASS`. Ready for shipping (`#4099`).
