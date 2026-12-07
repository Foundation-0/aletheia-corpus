# External & Deterministic Verification Report — `AUDIT-ALETHEIA-ISSUE123-DELTA`

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-ISSUE123-DELTA` (`#4043`)
- **Repository / Branch / Commit:** `publish/aletheia-issue123-s121-s127-followups` (`HEAD = 34ddf3ca4b4501bbae0e15cd1f139a66cf58471f`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:23:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`muse 1.4.25` (`muse-wonder-full-1.0`, `--reasoning-effort high`)** (`10,916 B`), independently verified via `tests/test_lean_r13b_r5.py`, `test_w11_live_loopcd_platosphere_r5.py`, `3× -I` `run_w11_live_loopcd_platosphere.py --check --json`, and live axiom/receipt/JSON repro probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`7` Diff Files)

| File | SHA-256 |
|---|---|
| `aletheia/audit_check.py` | `ad8d25db72a2d93d91a4483877866de1fa3bf2adfdd4ce786607c910e27dfab1` |
| `aletheia/lean_r13b.py` | `1f2f89c90ae7bc8522bfb5a5f1b04a6d6c421c79ff4fb6c3003e514a02ab46b6` |
| `studies/tracks_s121_s124_s127/README.md` | `fe0c5ac2aefe220fb5cd1297a18102ff1ffb86193ab125f4d1dc0ba4a499cb9e` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/mlos_zone_b_w11_loopcd_platosphere.json` | `3ee24c5ae3f2bca8083bd9abb2946c9667275ac12ec667e83877d780a0f318bb` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py` | `dcf6dfb87d0e0aaa596024aa10801907f69d24ba8bf197f67e8c18be8118433f` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/test_w11_live_loopcd_platosphere_r5.py` | `57fa5ffca5728d07abd6e64c15d7446046236c044e0ebb7a4e28f16513c0c5d6` |
| `tests/test_lean_r13b_r5.py` | `a9f6ff15c4b1ac1dcc76938b323dbf121c796483e42fe2a03ce15412a7f1daed` |

---

## 2. Deterministic Verification

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `run_w11_live_loopcd_platosphere.py --check --json` produced bit-identical output (`SHA-256 = cb7403bc0fdec3669d7080a28138684b99814dfed65c8391f47a69e89c624f47`).
- **Test Suites (`14/14` combined):** `tests/test_lean_r13b_r5.py` passed (`Ran 10 tests in 0.382s — OK`), `test_w11_live_loopcd_platosphere_r5.py` passed (`Ran 4 tests in 4.772s — OK`), combined `unittest` passed (`Ran 14 tests in 4.495s — OK`).

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): Same-Line `allowed_axioms` Exemption Bypasses Unapproved `axiom` on Same Line
- **Location:** `aletheia/audit_check.py:1353-1364`
- **Live Reproduction:** When `allowed_axioms` is non-empty, `re.search` matches only the first `axiom <allowed>` on a line and executes `continue`, skipping subsequent `axiom` tokens on the same line. Calling `audit_lean4_source("axiom AllowedAx : True; axiom EvilAx : False\n", allowed_axioms=frozenset({"AllowedAx"}))` returned **`findings: []`** (`notices: ['LEAN4_DOCUMENTED_CONDITIONAL_AXIOM']` only).

### Finding 2 (HIGH): Coherent Receipt/Results Re-Signing Passes Arbitrary GPU & Hardware-Flag Tampering
- **Location:** `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py:503-545`
- **Live Reproduction:** `verify_w11_zone_b_bundle` checks internal unkeyed self-hashes and minimal bindings (`bound_results_*`, `bound_prereg_sha256`, `profile_sha256`, `git_head`, `energy_power_status`) without pinning committed `results`/`receipt` SHA-256s in `README.md` or verifying fields such as `gpu_name`, `clean_hardware_run`, `schema`, gates, or `anomalies`. Setting `gpu_name = 'FAKE_GPU_9999'` and `clean_hardware_run = False` and recomputing internal hashes exited **`RC=0`** (`PASS S121_ZONE_B receipt_sha256=a8c44447...`).

### Finding 3 (HIGH): Time-of-Check/Use & Uncapped Reads in `lean_r13b.py` and `audit_check.py`
- **Locations:** `aletheia/lean_r13b.py:448-456` (plus `:574-595, :1250-1269` reported); `aletheia/audit_check.py`
- **Details:** `audit_lean4_axiom_log` (`lean_r13b.py:448-456`) calls `os.lstat(path)` -> `S_ISREG` and separately opens via `path.read_bytes()` with no `O_NOFOLLOW | O_NONBLOCK` and no file-size cap (allowing post-`lstat` symlink/FIFO swaps and unbounded memory reads, unlike W11's `O_NOFOLLOW | O_NONBLOCK` helper at `run_w11_live_loopcd_platosphere.py:70-100`).

### Finding 4 (MED/LOW): W11 Float-Overflow Crash on `_canonical_json_bytes`, Parent-Symlink Scope, & Git Env Handling
- **Locations:** `run_w11_live_loopcd_platosphere.py:78-100, :414-444, :507, :1630`
- **Live Reproduction & Details:**
  1. `_parse_json_dict_bytes` (`:414-444`) omits `parse_float`: feeding `b'{"x": 1e999}'` returned **`{'x': inf}`**, and `_canonical_json_bytes` (`:507`) then raised uncaught **`ValueError: Out of range float values are not JSON compliant: inf`** (`_check_json_depth` at `:443` is also outside `try`, and `main()` at `:1630` catches only `Wave11ProbeError`).
  2. `_read_regular_file_bytes` (`:78`) checks only explicit `check_parents` (not ancestors above `track_dir`), `git` subprocess helpers lack ambient `GIT_*` env sanitization (`audit_check.py:1673-1683` properly clears `_GIT_LOCAL_ENV_VARS`) and `TimeoutExpired` handling, and `run_stdlib_selftest` docstring overclaims closed-form algebra relative to the offline split checks.
