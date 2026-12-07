# AUDIT-SILISENSE-CLAUDE: Airlock Security, Real-Host RAPL, Governor, Bridge & Packaging Audit

- **Audit ID:** `AUDIT-SILISENSE-REPO-EXT` (`#3165` — Verifier 2)
- **Date (UTC):** `2026-11-25`
- **Target:** `Projects/silisense/` -> `Moissanite-Labs/silisense` (`v0.1.0`, `HEAD == 21783a0e65782f9253a6af7bd8c4a94e41a63ed1`, `22` tracked files)
- **Provenance:** `claude 2.1.332 -p --strict-mcp-config --effort medium --tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk`, strictly read-only on repo (`0` repo writes, `0` sensor opens, `0` `nvidia-smi`, `0` GPU runtime), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt. *(Note: `tests/run_all.py` created and deleted a mock directory fixture via `tempfile.TemporaryDirectory()` during `test_airlock_and_frame64_r5.py`, and exercised the sibling `Projects/holosphere` telemetry module via subprocess.)*
- **Final Verdict:** **`NEEDS_FIX`** — `11/11 OK` passes under `python3 -I -B`, yet **5 blocking defects** (`D1` CI `--no-build-isolation` `setuptools` risk, `D2` synthetic tests emitting `"CONFIRMED"` + unverified Track S113 citation, `D3` `RaplSysfsReader.discover()` skipping symlinks -> returns `[]` on real Linux `/sys/class/powercap`!, `D4` `profile_sha256()` `int` vs `float` cooldown mismatch, `D5` unnormalized camera-ban bypass via `/dev/./video0`, `/dev//video0`, `/dev/char/81:0`, and symlinks) plus governor/bridge fail-open edge cases must be fixed before public release.

---

## Verdict

**NEEDS_FIX**

Under `python3 -I -B` (local Python 3.14.8), `tests/run_all.py` passed: 11 tests run, 0 failures, 0 errors, 0 skipped. The CPU preflight also ran. Five issues should be fixed before this goes public.

---

## Public Release, Packaging & Law-4 Calibration Review

### Blockers

- **D1 — CI install step will probably fail on 3.12 and 3.13.** `.github/workflows/ci.yml:24` runs `pip install --no-build-isolation --no-deps -e .`. With `--no-build-isolation`, pip requires `setuptools>=68` (`pyproject.toml:2`) pre-installed; Python 3.12+ runners do not guarantee bundled setuptools (`python3 -I -B -c 'import setuptools'` failed locally with `ModuleNotFoundError`). Meanwhile `tests/run_all.py:14-16` and `silisense/benchmarks/prereg_s115_suite.py:14-16` add the repo root to `sys.path` directly. Fix: remove the editable install or install `"setuptools>=68"` explicitly.
- **D2 — Synthetic results are labelled `"CONFIRMED"`.** `make bench-cpu` prints `"H15a_verdict": "CONFIRMED"`, `"H15b_verdict": "CONFIRMED"`, and `"H15c_verdict": "CONFIRMED"`, without indicating synthetic CPU generation (`prereg_s115_suite.py:93-106`; `tests/test_governor_autotuner_bridge_r5.py:78,90-92`). Effects are planted in test inputs: `H15a` sets `target_mean_gpu_w=98.0` vs `91.0` (`prereg_s115_suite.py:41-42`); `H15b` aligns `precursor_wave` (`governor.py:327-330`) exactly inside the damping window (`:350`). `README.md:5` (`"verified ... observables"`) and `README.md:16` (`"experiments proved ... <= 2.36 ppm"`) also cite external Track S113 results not reproduced inside this repo. Fix: label synthetic verdict outputs clearly (`*_synthetic_preflight_verdict` / `"SYNTHETIC_PASS"`, `"evidence_class": "cpu_synthetic"`) and qualify `README.md:16` explicitly as externally reported prior work.
- **D3 — Real Linux RAPL reader returns `[]` (`silisense/airlock.py:156-157`).** `discover()` skips any `intel-rapl:*` entry that is a symlink. On this host, `ls -l /sys/class/powercap` shows **every `intel-rapl:*` entry is a symlink** into `../../devices/virtual/powercap/...`, so `discover()` returns `[]` on real Linux hardware and the `pkg_w`/`core_w`/`psys_w` channels described in `README.md:13` never load (`tests/test_airlock_and_frame64_r5.py:72-87` constructs non-symlink directories). Fix: inspect target directory carefully (`is_dir()` + realpath confinement under `/sys/devices/virtual/powercap` / `/sys/class/powercap` without escaping sysfs) and test symlinked sysfs layout.
- **D4 — `profile_sha256()` is not canonical across `int` vs `float` cooldown (`holosphere_bridge.py:138, 144-152`).** `validate()` checks numeric type without normalizing stored field type, so `HoloSphereTuningProfile(inter_step_cooldown_ms=5)` and `5.0` (and `from_dict({"inter_step_cooldown_ms": 0})` vs default `0.0`) yield different JSON and **different `profile_sha256()` hashes** (`sha float==int: False`), violating `"SHA256-Exact"` (`README.md:38`, `holosphere_bridge.py:3,121`). Normalize `float(cooldown)` in `__post_init__` / `to_dict` and add an `int` parity test.
- **D5 — Camera ban is a raw regex bypassable by path aliasing (`silisense/airlock.py:46-52, 30-33`).** `validate_endpoint_path` checks the unnormalized string without resolving `.`, `//`, symlinks, or device nodes. Observed probe output: **`ALLOWED`** for `/dev/./video0`, `/dev//video0`, and `/dev/char/81:0` (Linux V4L2 major `81`), and any symlink pointing to `/dev/video0` bypasses regex matching. Fix: normalize (`os.path.normpath`) AND resolve (`Path.resolve(strict=False)`), block `/dev/char/81:*`, and verify `os.stat` major number / device paths before opening.

### Nits

- **N1 — Internal references in public files:** `pyproject.toml:8` (`"Track S115 / HoloSphere sibling"`), `README.md:3` link to `Moissanite-Labs/holosphere` (verify both repos publish together), `README.md:5,16`, `airlock.py:6,51`, `lenses.py:1,5,184` (`Track S113`, `S20c`, `S115`), `governor.py:99` (`TransitionBounds.lean` not in repo), `holosphere_bridge.py:3-6` (`WeftAuditShell`).
- **N2 — Author metadata mismatch:** Commit `21783a0` uses a corporate email author/committer, `LICENSE:3` states `"Moissanite Labs"`, and `pyproject.toml` has no `authors` field.
- **N3 — External repo dependency in test:** `tests/test_governor_autotuner_bridge_r5.py:165-183` invokes `../holosphere` in a subprocess whenever present on disk.
- **N4 — Narrow hygiene test (`tests/test_repo_hygiene_r5.py:60-70`):** scans only for unix-home prefix strings and `AUDIT-` tags (not corporate emails, org/repo slugs, `/Users/`), uses `rglob` over untracked files, and `read_text` fails on binary files.
- **N5 — `Makefile:30-32` `clean`:** `find .` traverses `.venv` and lacks `-path ./.git -prune`.
- **N6 — CI hygiene:** `.github/workflows/ci.yml` pins actions by tag (`@v4`, `@v5`) rather than commit SHA; Python `3.11-3.13` not locally tested here (`3.14.8` tested).
- **N7 — `Makefile:10`:** says `"0 path leaks"` while backing check covers N4 scope only.

---

## Airlock, Governor & Bridge Technical Findings

### Airlock and errors

- **Mode 2 audio gate works (`airlock.py:69, 87-106, 121-126`):** rejects `bool`, non-finite, or outside `(0, 300]`; enforces ASCII token `>= 8` chars; backward clock fails closed; raised `ERR_AUDIO_WINDOW_EXPIRED` at `1.5 s` on a `1.0 s` window in live probe.
- **`pi_authorization_token` leaks into `repr(g)` (`airlock.py:69`):** missing `field(repr=False)`.
- **`nvidia-smi` unhandled failures (`airlock.py:241-254`):** uses safe list-argv + timeout without `shell=True`, but `TimeoutExpired` / `FileNotFoundError` / empty stdout (`IndexError` `:248`) / `[N/A]` (`ValueError` `:252-254`) raise raw exceptions rather than typed `HardwareExitCode`; single-GPU only; `clocks_event_reasons.*` (`:243`) fails on older drivers expecting `clocks_throttle_reasons.*`.
- **RAPL & Exit Codes (`airlock.py:186, 197-198`, `errors.py:12-18, 35`):** `energy_uj` root-only `PermissionError` unguarded; wraparound handles single wrap only; `THERMAL_STOP`, `OOM`, `MEM_PRESSURE`, `CALIBRATE_FAIL`, `INFRA_ERROR` (`75..81`) are unused by name while raw exceptions bypass them.

### Governor

- **`floor_to_exact_f32` (`governor.py:15-24`):** rejects `0.0`, `-1.0`, `inf`, `nan` (`ERR_BAD_DYADIC_ALPHA`); however `1e-46`/`1e-45` underflow to `0.0` (breaking `> 0`), `3.5e38`/`1e39` raise raw `OverflowError`, and `True` (`bool`) is accepted and returns `1.0` (mitigated in current callers `[0.5, 1]`).
- **`f*tau < 1/6` lock (`governor.py:27-40`):** conservative and correct; docstring `"iff"` holds up to `f*tau <= 1/2`.
- **`L^{5/3}` & Choke (`governor.py:43-71`):** excess norm rejects non-finite inputs, but `lyapunov_telescoping_choke(u_thresh=nan)` fails open (returned `1.0`).
- **Contract-4 latch (`governor.py:110-141`):** missing keys raise `KeyError`; `z_iaaft = NaN` fails open (`open_pathology=False`).
- **`PrecursorThrottleGovernor` (`governor.py:183-203`):** `ema_alpha` unvalidated (probe accepted `-5.0` and `NaN`, failing open into `_mu`/`_var`), `z_trigger=inf` accepted, `step("x")` raises raw `TypeError`.

### Bridge

- **Pure stdlib (`holosphere_bridge.py`):** zero `torch`, `holosphere`, or `numpy` imports (`probe == False`).
- **Validation gaps (`holosphere_bridge.py:36, 71, 108, 113, 132, 168, 173, 227`):** unhashable `backend` raises raw `TypeError` (`:71, 132`); `from_dict` coerces with `str()` instead of checking type (`:108, 113, 168, 173`); huge numeric inputs (`step_ms=10**400`) raise `OverflowError` (`:36`) and `seq_len=10**30` lacks upper bound; cooldown output stays bounded `<= 250 ms` (`:227`).

---

## Exact Inspections Performed

All checks were read-only and CPU-only (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`, `0` hardware opens, `0` GPU runtime; `tests/run_all.py` temporarily created and deleted a mock directory fixture via `tempfile.TemporaryDirectory()`):
1. `git rev-parse HEAD` (`21783a0e...`), `git ls-files | xargs wc -l` (`22` files), `git log --format`, full reads of `silisense/errors.py`, `silisense/airlock.py`, `silisense/governor.py`, `silisense/holosphere_bridge.py`, `README.md`, `Makefile`, `pyproject.toml`, `.github/workflows/ci.yml`, `LICENSE`, `.gitignore`, `tests/run_all.py`, `tests/test_repo_hygiene_r5.py`.
2. Host `/sys/class/powercap` symlink verification (`ls -l /sys/class/powercap`), leak/slug/claim `git grep`, and `prereg_s115_suite.py` / test target inspection.
3. Stock Python `3.14.8` `-I -B` execution: `import setuptools` (`ModuleNotFoundError`), `tests/run_all.py` (`11/11 OK`), `prereg_s115_suite.py --cpu-preflight --json`, and API probes covering `validate_endpoint_path`, `AudioAuthorizationGate`, `floor_to_exact_f32`, `lyapunov_telescoping_choke`, `Contract4Latch`, `PrecursorThrottleGovernor`, `HoloSphereTuningProfile.profile_sha256()`, and `git status --porcelain --ignored` (clean post-run).
