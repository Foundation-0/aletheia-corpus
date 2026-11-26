# Cross-Architecture External Delta Audit Report — `AUDIT-SILISENSE-S128-DELTA5` (`Moissanite-Labs/silisense`, `HEAD @ e4c0e031`)

- **Audit ID / Queue Item:** `AUDIT-SILISENSE-S128-DELTA5` (`#3738` / `#3746`; `2`-file delta from `80c3ded84aed`)
- **Repository / Commit:** `Moissanite-Labs/silisense` (`isPrivate == false` verified), `e4c0e031678d6c9d824eed333c2036dc3208c953` (`+1` DCO commit on live `origin/main @ b1914770e44dc9fc4a83827a1737f6b5af7177f8`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:56:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`, `--disabled-tools bash write_file edit`) -> **`PASS`** (verified `CLI_IO_ERROR` catch ordering after `SiliSenseValueError`, strict-int/bool-rejecting `PROBE_META` cross-checks with `PROBE_REQUIRED_KEYS` intact, and negative CLI/probe tests at `tests/test_contention_sentinel_r5.py:980-995, 1068-1082`)
  2. **Direct Router Verification:** Live CLI reproduction of all `4` negative I/O cases (all returning `exit code 2` structured JSON `CLI_IO_ERROR` with `0` tracebacks), 3-mode `-I` `tests/run_all.py`, `aletheia v1.4.0 mutate silisense/contention.py`, staging `aletheia v1.4.0 audit-check --strict-ancestors --strict-unseeded --scripts`, live `/dev/shm` `git merge-tree`, and 5-file SHA-256 verification.

---

## 1. Overall Verdict: **PASS** — CLI error envelope and `PROBE_META` receipt cross-checks verified closed

### Closed Items (`80c3ded84aed..e4c0e031678d` — `2` files, `+58 / -1` lines)
1. **CLI Error Envelope (`silisense/contention.py:1552-1556`):**
   - Added explicit `except (OSError, UnicodeDecodeError, json.JSONDecodeError)` handler immediately after `except SiliSenseValueError` (`:1547-1551`), returning `{"code": "CLI_IO_ERROR", "message": ..., "status": "ERROR"}` on `stderr` with `exit code 2`.
   - Direct CLI verification: missing `--verify-probe` file -> `RC=2`, malformed JSON (`{bad`) -> `RC=2`, non-UTF-8 bytes (`b"\xff\xfe"`) -> `RC=2`, and missing parent dir `--run-live-probe` -> `RC=2` (all structured JSON `CLI_IO_ERROR`, zero raw tracebacks).
   - Covered in `tests/test_contention_sentinel_r5.py:1068-1084`. *(Minor note: `docs/HOST_CONTENTION_CONTROL.md:19` describes structured exit-`2` JSON for invalid CLI args and could optionally name `CLI_IO_ERROR` as well; non-blocking.)*
2. **`PROBE_META` Cross-Checks (`silisense/contention.py:1474-1490`):**
   - Validates `_is_strict_int(cpu_count) and cpu_count >= 1`, `_is_strict_int(n_repeats_per_band)` equal to both `len(quiet["repeat_values_q"])` and `len(contended["repeat_values_q"])`, and `_is_strict_int(synthetic_burner_workers) and synthetic_burner_workers >= 0` (`PROBE_META`).
   - Exercised by `8` re-signed negative cases at `tests/test_contention_sentinel_r5.py:980-997`.

---

## 2. Re-Executed Gates & Verified Manifest

| Gate | Result |
|---|---|
| Upstream & diff hygiene | `HEAD^1 == live/main == b1914770...`; `DIRTY=0`, `PYC=0` |
| Live upstream `merge-tree` (`/dev/shm` scratch clone) | `live/main` (`f464d90e...`), `live/pr-6` (`18ebcf97...`): **`2/2 RC=0`** |
| `tests/run_all.py` (3-mode `-I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **`24/24 PASS, skipped=0` ×3** (`summary_sha256 = 4bb184148e334be371f8d428e421fe73ce71b529e888261f950e0c3fe4076fcd`) |
| `aletheia v1.4.0 mutate silisense/contention.py` | **`150/150 = 100.0%` (`survived = 0`)** |
| Staging `aletheia v1.4.0 audit-check --strict-ancestors --strict-unseeded --scripts tests/test_contention_sentinel_r5.py` | **`0` findings** (`r4_scripts_passed: 1`, `ancestor_permission_findings_count: 0`) |

### SHA-256 Manifest (matches author)
- `README.md`: `10ec9e96fae7d82cee05178673411400bedaf727f7030c607be8916539048f19`
- `docs/HOST_CONTENTION_CONTROL.md`: `39fa8fb4e7bcb55599e8d496536d3fc41ea3bdb20320d53167d192eeb8492db6`
- `silisense/__init__.py`: `5e7677efe1b1a835ce98b258009895a602c4599f7c109f8c82e176852fead07e`
- `silisense/contention.py`: `0f918cbd58a33c43f6112f9eefde4b9d0207340fd436f1cd6c0dbaace98bb8fc`
- `tests/test_contention_sentinel_r5.py`: `c458b296214c9c5e1396accd086306ea7e77844aedaf4371df6f97b1ce38afae`
