# Cross-Architecture External Delta Audit Report — `AUDIT-SILISENSE-S128-DELTA4` (`Moissanite-Labs/silisense`, `HEAD @ 80c3ded8`)

- **Audit ID / Queue Item:** `AUDIT-SILISENSE-S128-DELTA4` (`#3729`; `HEAD` vs `live/main @ b1914770e44dc9fc4a83827a1737f6b5af7177f8`)
- **Repository / Commit:** `Moissanite-Labs/silisense` (`isPrivate == false` verified), `80c3ded84aed76cdaf3ab1010b29257eade19b6a` (`feat(contention): add HostContentionSentinel control-variable metrology, receipt binding, and pure-Q band stratification`)
- **Timestamp (UTC):** `2026-11-26T12:43:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`, `--disabled-tools bash write_file search_replace`) -> **`NEEDS_FIX`**
  2. **Direct Router Verification:** Live CLI `--verify-probe` reproduction (`FileNotFoundError`, `UnicodeDecodeError`, `json.JSONDecodeError`), isolated `tests/run_all.py` ×3 `-I`, `aletheia v1.4.0 mutate`, `aletheia v1.4.0 audit-check`, synthetic energy-bypass/allowlist stress harness (`61` bad / `50` good), `PROBE_KEYS` extra/missing key tests, live upstream `/dev/shm` `git merge-tree`, and SHA-256 verification.

---

## 1. Overall Verdict: **NEEDS_FIX** (`1` blocking CLI error-envelope defect + `2` minor hardening/documentation notes)

### Blocker (Reproduced Directly)
1. **Uncaught `FileNotFoundError` / `UnicodeDecodeError` / `json.JSONDecodeError` in `silisense/contention.py:1501-1534` (`main()`):**
   - `main()` wraps `--verify-probe` (`with open(args.verify_probe, "r", encoding="utf-8") as handle: doc = json.load(handle)` at `:1503-1504`) and `--run-live-probe` (`open(args.run_live_probe, "w", encoding="utf-8")` at `:1524`) inside `try ... except SiliSenseValueError as exc:` (`:1530-1534`).
   - Direct CLI checks on `silisense/contention.py`:
     - `--verify-probe /nonexistent/bad.json` -> uncaught `FileNotFoundError` traceback (`exit code 1`, no structured JSON envelope).
     - `--verify-probe` on malformed JSON (`{bad`) -> uncaught `json.decoder.JSONDecodeError` traceback (`exit code 1`).
     - `--verify-probe` on non-UTF-8 bytes (`b"\xff\xfe"`) -> uncaught `UnicodeDecodeError` traceback (`exit code 1`).
     - `--run-live-probe` to an unwritable path / missing parent directory similarly raises an uncaught `OSError` at `:1524`.
   - Catching `(OSError, UnicodeDecodeError, json.JSONDecodeError)` (or wrapping file I/O and `json.load` via `SiliSenseValueError`) aligns CLI behavior with `--repeats 2` (`stderr` JSON `{"status": "ERROR", ...}`, `exit 2`) and `docs/HOST_CONTENTION_CONTROL.md:19`, with dedicated negative CLI tests.

### Secondary Findings (Verified from Reviewer & Direct Code Read)
- **Probe top-level scalar cross-checks (`silisense/contention.py:1451-1488`):** `verify_live_probe` validates `_PROBE_REQUIRED_KEYS` (`:1460-1464`), `probe_sha256` (`:1465-1471`), `verify_bound_receipt(quiet)` / `verify_bound_receipt(contended)`, `compare_bound_receipts`, `stratify_receipts`, and `band_separation_verified` (`:1472-1488`), which leaves `cpu_count`, `n_repeats_per_band`, and `synthetic_burner_workers` checked by `probe_sha256` integrity only rather than cross-checked against the embedded receipts (`n_repeats_per_band` vs repeat counts / `burners` consistency). (Low severity unless inconsistent re-signed probes should be rejected.)
- **Unit-first underscore free-text note & float wording (`silisense/contention.py:184-198`, `:753-755`):** Free-text string values like `{"note": "W_45"}` are not matched by `_FORBIDDEN_ENERGY_VALUE_RE` (`:191` requires `:`/`=`), though dict keys (`{"w_45": 1}`) are blocked. Also note telemetry receipts retain derived float summary fields alongside exact pure-$\mathbb{Q}$ fractions (`iqr_q`, `mad_q`, ratios checked to `1e-5` tolerance).

---

## 2. Passing Core Gates (Already Strong)

| Gate | Result |
|---|---|
| Upstream & PR visibility / hygiene | `Moissanite-Labs/silisense` (`isPrivate == false`); `HEAD^1 == live/main == b1914770...`; `DIRTY=0`, `PYC=0` |
| Live upstream `merge-tree` (`/dev/shm` scratch clone) | `live/main` (`f8d9206a...`), `live/pr6` (`35fc9dd1...`): **`2/2 RC=0`** |
| `tests/run_all.py` (3-mode `-I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **`24/24 PASS` ×3** (`4bb18414...`) |
| `aletheia v1.4.0 audit-check` | **`PASS`** (`28` files, `1/1` R4, `0` leaks/errors) |
| `aletheia v1.4.0 mutate silisense/contention.py` | **`147/147 = 100.0%` (`0` survived)** |
| Energy guard & `PROBE_KEYS` stress harness | **`61/61` bad rejected / `50/50` good accepted**, `SILI_DICT_KEYS_MISSED=[]`; `PROBE_KEYS` extra & missing rejected; `0` hardcoded home-directory paths |
| Docs parity (`docs/HOST_CONTENTION_CONTROL.md:17-19`) | Accurately documents `COMPARE_THRESHOLD_MISMATCH`, `PROBE_KEYS`, out-of-scope units/tokens, and `PASS` vs `VERIFIED_NO_BAND_SEPARATION` |

### SHA-256 Manifest
- `silisense/contention.py`: `ff4c03063bf2bd5611c6e11859f8d991c09e5b11b74d50bf15b13ec041668f58`
- `silisense/errors.py`: `1a6e9a8a0e54bdd4591cf2bbf7d7c25b77dbc0142c7636eba80f7d9720781be9`
- `docs/HOST_CONTENTION_CONTROL.md`: `39fa8fb4e7bcb55599e8d496536d3fc41ea3bdb20320d53167d192eeb8492db6`
- `README.md`: `10ec9e96fae7d82cee05178673411400bedaf727f7030c607be8916539048f19`
- `tests/test_contention_sentinel_r5.py`: `a14e08ecaebadc1d662373332001646cd54a49447c650ff9d88df1a18e5756ea`
