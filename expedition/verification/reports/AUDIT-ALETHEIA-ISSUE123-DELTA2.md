# External & Deterministic Delta Audit — `aletheia` Issue `#123` Zone-B S121 Verifier (`#3977`, Queue `#6`)

- **Queue ID / Board Ref:** `#3977` (Queue `#6`, `AUDIT-ALETHEIA-ISSUE123-DELTA2`)
- **Commit / Branch:** `publish/aletheia-issue123-s121-s127-followups` (`bf796460fc27f958550cb799c4bd12f246341879`, clean merge-tree with `origin/main`, `A123 MERGE_RC=0`)
- **External Reviewer:** `grok 1.0.92` (`grok-4.7-build-fast`, low reasoning, read-only `read_file,grep,list_dir`)
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Inventory (`4` Modified Files)

| File | SHA-256 |
|---|---|
| `studies/tracks_s121_s124_s127/README.md` | `b0e82a16b10bccc0eb8de1110ba9c8f36e9e27fe8896e0eaa90122d8e0c94a2c` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/mlos_zone_b_w11_loopcd_platosphere.json` | `3ee24c5ae3f2bca8083bd9abb2946c9667275ac12ec667e83877d780a0f318bb` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py` | `104937e050b8da78aacf7c992c07baf6579b2af01b9e8f10ea35ceaa59e37490` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/test_w11_live_loopcd_platosphere_r5.py` | `24e35f6e7d5bb942e6b1ea3a011b7ebc296aba3628eaf992d788062758cf3482` |

---

## 2. Deterministic & Mutation Verification Executed

| Check | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **PASS** | `A123 MERGE_RC=0` |
| `aletheia audit-check studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere --safety-scan --json` | **PASS** | `passed=true`, `status="PASS"`, `leak_count=0`, `safety_findings_count=0` |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check-zone-b --json` | **PASS** | Identical stdout SHA-256 `cb7403bc0fdec3669d7080a28138684b99814dfed65c8391f47a69e89c624f47` |
| `test_w11_live_loopcd_platosphere_r5.py` | **PASS** | `Ran 4 tests in 3.155s OK` |
| `aletheia mutate run_w11_live_loopcd_platosphere.py` | **PASS** | `41/41` killed (`100.0%`, `0` survived, `null_mutant: passed`, `truncated: false`) |
| Whole-file AST `BoolOp` flip sweep | **PASS** | `39/39` killed (`100.0%`, `0` survived) |
| Live adversarial `--check-zone-b --json` probes (`sym`, `NaN`) | **FAIL** | See blocking findings below (`big4400` exits `RC=2 RESULTS_JSON_INVALID`) |

---

## 3. Blocking Findings (Live-Reproduced & External Verified)

1. **[HIGH] Zone-B Loader Dereferences Symlinks Without `O_NOFOLLOW`, `O_NONBLOCK`, `S_ISREG`, or Size Cap (`run_w11_live_loopcd_platosphere.py:66-67, :361-369, :388-396, :416-428`):**
   - `_load_json_dict` (`:361-369`) uses `path.read_text()` after `Path.is_file()` (`:416`), and companion prereg/profile reads (`_sha256_file` `:66-67`, `:388-396`) use `read_bytes()`. Neither uses `os.open(..., O_RDONLY | O_NOFOLLOW | O_NONBLOCK)` + `fstat` `S_ISREG` + byte cap, so leaf symlinks pass, FIFOs block, and unbounded reads occur.
   - Live repro: replacing `w11_live_loopcd_platosphere_results.json` with a symlink under `--check-zone-b --json` returned **`RC=0`** (`"passed": true`).
2. **[HIGH] `NaN` / `Infinity` Accepted by `_load_json_dict`, Crashing `--check-zone-b` with `RC=1` Traceback (`run_w11_live_loopcd_platosphere.py:365, :424, :432, :1546-1560`):**
   - `json.loads` (`:365`) omits `parse_constant`, so `NaN`, `Infinity`, and `-Infinity` are parsed into Python floats; receipt hashing (`:432`) also omits `allow_nan=False`.
   - Live repro: injecting `{"nan_probe": NaN, ...}` into `w11_live_loopcd_platosphere_results.json` bypassed `_load_json_dict` and crashed `_canonical_json_bytes` (`:424`) with an unhandled **`RC=1` traceback** instead of structured `Wave11ProbeError` (`RC=2`).
3. **[HIGH] Silent Duplicate-Key Collapse in `_load_json_dict` (`run_w11_live_loopcd_platosphere.py:365, :429-459` — via `grok 1.0.92`):**
   - `_load_json_dict` omits `object_pairs_hook`, allowing duplicate JSON keys (`dict` keeps last key silently).
   - Live note: placing a second non-hashed duplicate key last is overwritten before checking; structured duplicate-key rejection is absent and untested.
4. **[MED] No Explicit JSON Integer-Digit Cap & Traceback-Leaking Non-`Wave11ProbeError` Exceptions (`:365-367, :1546-1560` — via `grok 1.0.92`):**
   - Relies on interpreter-wide `sys.get_int_max_str_digits()` instead of an explicit `parse_int` cap (`4400`-digit returns `RC=2` under default Python limits, zero guard if process limit differs), `RecursionError` on deeply nested JSON escapes `main()` (`RC=1` traceback), and interpolating raw `OSError` text (`:367`) can expose symlink target strings on errors.
5. **[LOW] Missing Negative R5 Coverage (`test_w11_live_loopcd_platosphere_r5.py`):**
   - R5 tests do not cover symlinks, FIFOs, byte caps, `NaN`/`Infinity`, duplicate JSON keys, deeply nested objects, or digit limits.

---

## 4. Required Fixes Before Ready

- Harden `_load_json_dict`, `_sha256_file`, and companion Zone-B file reads with `O_NOFOLLOW | O_NONBLOCK`, ancestor symlink checks, `fstat` `S_ISREG`, and a strict byte cap (`RC=2` without leaking raw target paths).
- Enforce `object_pairs_hook` (rejecting duplicate keys), `parse_constant` (rejecting `NaN`/`Infinity`/`-Infinity`), explicit `parse_int` digit cap, depth guard (`RecursionError` -> `Wave11ProbeError`), and `allow_nan=False` at `:432`, returning structured `RC=2` across `--check-zone-b --json` plus negative R5 tests for each vector.
