# External & Deterministic R2 Delta Audit — `Foundation-0/aletheion#16` (`6640b6d6`)

- **Target Repository:** `Foundation-0/aletheion` (`isPrivate == false`, branch `feat/hyperspheric-exoskeleton-v1` -> PR `#16` R2)
- **Commit Audited:** `6640b6d6e86ef98f667fd2ec5466fce9ce1b572f`
- **External Provenance:** Dual read-only external diff audits (`claude 2.1.332` `sonnet` + `vibe 3.1.4` `deepseek-v4-1-flash-1017` fallback after `zai-glm-5-3-flash-vibe-free` unavailable) paired with live `/dev/shm` `3× -I` parity, whole-file `BoolOp` & `mutate` sweeps, and direct Python reproducers
- **Verdict:** **`NEEDS-FIX`**

---

## 1. PR File Manifest (`6640b6d6e86e`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `bin/aletheion_exoskeleton_plugins.py` | 584 | 24434 | `ca23375d698570da864e67cd166d4e0ab0267b31c63dd6533b3fa7341f8786b8` |
| `bin/aletheion_hysteresis_governor.py` | 589 | 23218 | `4f59bf20b12c8d5f4ef99b4eea66912b34199b05c5f4ae816f80467376314fdd` |
| `bin/hyperspheric-hud.py` | 736 | 31388 | `f33adc39394c3eca854591cff260c17ebfeb05cb4f69cbde49e473fa87cc7d8e` |
| `docs/HYPERSPHERIC_EXOSKELETON.md` | 62 | 9683 | `416f521e107b064de1f273585535ffcdb25e58cb75df542b84f627d066d893fd` |
| `tests/test_hyperspheric_exoskeleton_r5.py` | 1387 | 73578 | `8777ba7c946a66ebe67a3acbd311cbed69692c15309fcd3b4050643cf0341a1e` |

- **Total PR Delta:** `3,358` lines / `162,301` bytes (`5` files); `git merge-tree --write-tree HEAD origin/main` exits `RC=0`.

---

## 2. Deterministic Checks & R1 Closures Confirmed Live

- **3-Mode Isolated Test Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `tests/test_hyperspheric_exoskeleton_r5.py` passed **`7 / 7 OK` ×3** (`0.806s`, `0.806s`, `0.814s`).
- **Mutation & `BoolOp` Coverage:**
  - `aletheia mutate` on `bin/aletheion_hysteresis_governor.py`: **`59 / 59 = 100.0%` KILLED** (`0` survivors, `null_mutant: "passed"`, `truncated: false`).
  - Whole-file `ast.BoolOp` inversion across all three `bin/` modules: **`65 / 65 = 100.0%` KILLED** (`bin/aletheion_hysteresis_governor.py` `22/22`, `bin/hyperspheric-hud.py` `18/18`, `bin/aletheion_exoskeleton_plugins.py` `25/25`).
- **R1 Hardening Verified Closed:**
  - FIFO non-blocking open + `fstat` `S_ISREG` refuses FIFOs with `UNSAFE_PATH` before `set_blocking(True)` or `ftruncate`.
  - `_write_text_safe` opens without `O_TRUNC`, uses `O_NOFOLLOW`, truncates only post-`S_ISREG`, and leaves symlink targets intact (`MUST_SURVIVE`).
  - `inspect_rag_sqlite_hook` refuses URI metacharacters (`?`, `#`, `%` -> `[UNSAFE_PATH]`), percent-encodes via `urllib.parse.quote`, sets `PRAGMA query_only = ON`, and checks `st_dev`/`st_ino`.
- **External Claim Disproved Live:** Both external reviews claimed `len(trace_c) >= 1` was removed in `aletheion_hysteresis_governor.py`, allowing empty traces through. Live execution proved `gov.simulate_hysteresis_vs_bangbang([])` calls `petra_stepped_filter_q` (`bin/aletheion_hysteresis_governor.py:254-260`) which enforces `EMPTY_TRACE` and raises `ThermalGovError [EMPTY_TRACE] Trace must be non-empty list/tuple`.

---

## 3. Blocking Findings (Live-Reproduced)

### Finding 1 (HIGH): `_FORBIDDEN_COMPACT_KEY_RE` Blocks Benign Keys via Substring Match
- **Locations:** `bin/hyperspheric-hud.py:105-110, 205-218`; `bin/aletheion_hysteresis_governor.py:108-113, 207-220`
- **Details:** `_check_policy_key_value` strips underscores/camelCase boundaries into `collapsed` and runs unanchored substring search `_FORBIDDEN_COMPACT_KEY_RE.search(collapsed)` (`tokperw`, `tokperj`, `nvmlw`, `rapl`, etc.).
- **Live Reproduction:** Calling both `gov.validate_json_tree_no_floats({k: 1})` and `hud.validate_no_floats_or_energy_claims({k: 1})` rejected all `6/6` benign telemetry keys (`FORBIDDEN_ENERGY_KEY`):
  - `tokens_per_window`, `tokens_per_worker`, `tokens_per_job`, `nvml_warnings`, `wrapLimit`, `scrapLog`.
- **Required Fix:** Switch key matching from compact substring search to token/segment-exact matching (plus explicit safe short-name exclusions and regression cases for the benign corpus).

### Finding 2 (MED): `_FORBIDDEN_VALUE_RE` Bypassed by Real Energy/Power Strings While False-Flagging Benign Shorthand
- **Locations:** `bin/aletheion_hysteresis_governor.py:114-134, 223-225`; `bin/hyperspheric-hud.py:111-131, 221-223`
- **Live Reproduction (Missed = Allowed as Safe):**
  - `"nvmlDeviceGetPowerManagementLimit = 220"` (trailing `(?![a-z0-9])` after `power` prevents matching `PowerManagementLimit`)
  - `"nvmlDeviceGetTotalEnergyConsumption"` (`total` sits between `get` and `energy`)
  - `"nvidia-smi --query-gpu=timestamp,name,pci.bus_id,driver_version,pstate,temperature.gpu,power.draw"` (`[^;\n]{0,60}` window exceeded before `power.draw`)
  - `"J per generated token"`, `"joules_per_token"`, `"tok_per_mwh"` (underscore and intermediate modifier missed in value branch)
- **Live Reproduction (False-Positive Flagged):**
  - `"w/ tokens"`, `"W = 4"`, `"wattage design review"` all raised `FORBIDDEN_ENERGY_VAL` in both `gov` and `hud`.
- **Also Note:** No string-length cap bounds linear regex scanning over arbitrarily large string payloads.

### Finding 3 (MED): Ancestor `is_symlink()` Blocks Legitimate Symlinked Layouts While Remaining TOCTOU; SQLite Hook Re-Opens by Pathname
- **Locations:** `bin/aletheion_hysteresis_governor.py:482-545`; `bin/hyperspheric-hud.py:252-273, 405-472`; `bin/aletheion_exoskeleton_plugins.py:523-560`
- **Live Reproduction & Mechanics:**
  - `/dev/shm/...` is refused (`_FORBIDDEN_SYS_PREFIXES` blocks `/dev` broadly), failing `gov._check_safe_path(Path("/dev/shm/..."))` with `UNSAFE_PATH`.
  - Any path whose ancestor is a symlink (`symdir/cert.json`) fails `for parent in abs_path.parents: require_ok(not parent.is_symlink(), ...)` with `UNSAFE_PATH` (breaking macOS `/tmp -> private/tmp`, `/home -> /mnt/...`, etc.), while an ancestor directory swap between the `is_symlink()` loop and `os.open()` is TOCTOU (`O_NOFOLLOW` only guards the leaf).
  - `inspect_rag_sqlite_hook` (`bin/hyperspheric-hud.py:419-424`) opens `sqlite3.connect(uri)` by pathname rather than reading bounded bytes from the validated `fd` / `conn.deserialize()`, and directories passed as `--rag-db` now raise `UNSAFE_PATH` instead of `missing_db` due to `.exists()`.
  - `_write_text_safe` (`bin/aletheion_hysteresis_governor.py:525-545`) performs in-place `ftruncate` without temp-file `fsync` + `os.replace` or `st_nlink == 1` hardlink check, and `_FORBIDDEN_SYS_PREFIXES` / `_check_safe_path` are triplicated across all three modules.
  - Also `_check_safe_path` / SQLite `quote()` can surface unhandled `OSError`/`UnicodeEncodeError` tracebacks instead of `UNSAFE_PATH`/`BAD_RAG_SQLITE` on unreadable cwd or surrogate paths.
