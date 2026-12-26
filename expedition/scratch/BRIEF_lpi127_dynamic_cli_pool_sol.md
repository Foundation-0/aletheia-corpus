# Mission: `LPI-127` (`SOP-26`) — Dynamic Resource-Adaptive External CLI Pool Cap (`gpt-6.2-sol`)

## Problem Statement & Root Cause
The PI flagged that the static `3`-CLI external pool cap in `aletheia-research` (`K-06`) was only needed during heavy local ML/GPU/RAM experiments (`MemAvailable < 4 GiB`), and needlessly serializes cloud-backed external CLI agents when the host has abundant idle resources (e.g., currently `MemAvailable ~ 19 GiB`, `16` CPU threads, `load1 ~ 1.2`, `heavy_model_loader.lock` idle).

## Recommended Fix to Implement & Verify (Option A — Dynamic Resource-Adaptive Continuous Formula with Safety Clamps)
Inspect the exact pool implementation in:
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`
- Any existing tests in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/tests/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tests/` covering `ext_worker_run.py` or `host_resource_guard.py`.
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (CRITICAL: current size is `23,971 B` with only `29 B` headroom under the strict `< 24,000 B` gate! Keep total bytes STRICTLY `< 24,000 B` — replace `max 3 concurrent peers` concisely without adding net bytes!).

### Exact Design Specification (Pure Stdlib, Zero Floats Drift, Fail-Safe!)
1. **Add `compute_dynamic_ext_cli_slots(...)` (in `host_resource_guard.py` and imported/used by `ext_worker_run.py`, with clean fallback if imported standalone):**
   - Inputs (live host probe via `/proc/meminfo`, `/proc/loadavg`, `os.cpu_count()`, `/proc/pressure/memory` if readable, and heavy lock check `/tmp/heavy_model_loader.lock` + optional active GPU VRAM check ONLY if fast `<100ms` / non-blocking — prefer checking lock files + `/proc` so zero `nvidia-smi` stall!):
     - `mem_avail_gib`: from `/proc/meminfo` `MemAvailable` (kB / 1048576).
     - `nproc`: `os.cpu_count() or 4`.
     - `load1`: 1-minute load average from `/proc/loadavg`.
     - `psi_mem_some10`: `some avg10` from `/proc/pressure/memory` (default `0.0` if unavailable).
     - `heavy_lock_held`: non-blocking `fcntl.flock(LOCK_EX | LOCK_NB)` probe on `/tmp/heavy_model_loader.lock` (or whatever exact path `host_resource_guard.py` already uses for `heavy_model_loader.lock` — inspect and reuse the EXACT constant!).
     - `max_slots`: default `8` (overridable via env `ALETHEIA_EXT_CLI_MAX_SLOTS` clamped to `1..16`, or CLI `--max-pool-slots`).
   - **Exact Deterministic Policy (pure testable function taking explicit snapshot args + live wrapper):**
     - **Extreme pressure:** if `mem_avail_gib < 2.0` or `psi_mem_some10 >= 40.0`: return `1`.
     - **Heavy ML / High pressure clamp:** if `heavy_lock_held` or `mem_avail_gib < 4.0` or `psi_mem_some10 >= 25.0` or `load1 >= 1.25 * nproc`: return `2`.
     - **Adaptive scaling (normal/idle host):**
       - `mem_cap = int((mem_avail_gib - 3.0) // 1.5)` (keeps `3.0 GiB` OS reserve + `1.5 GiB` headroom per external CLI; e.g., `6 GiB -> 2`, `7.5 GiB -> 3`, `9 GiB -> 4`, `12 GiB -> 6`, `15+ GiB -> 8`).
       - `cpu_cap = max(2, int((nproc - load1) * 0.75))` (smoothly backs off if local CPU builds spike).
       - `slots = max(1, min(max_slots, mem_cap, cpu_cap))`
     - Verify concrete operating points:
       - `Mem=0.5 GiB` -> `1`
       - `Mem=3.0 GiB` -> `2`
       - `heavy_lock_held=True, Mem=18 GiB` -> `2`
       - `Mem=7.5 GiB, nproc=16, load1=2.0` -> `3` (exact historical protection band!)
       - `Mem=12.0 GiB, nproc=16, load1=2.0` -> `6`
       - `Mem=19.0 GiB, nproc=16, load1=1.2` -> `8` (`max_slots` cap!)
       - `Mem=19.0 GiB, nproc=16, load1=14.0` -> `2` (CPU backoff!)
       - `PSI=30%, Mem=19.0 GiB` -> `2` (PSI memory-thrash backoff!)
2. **Dynamic Re-Evaluation Inside `ext_worker_run.py` Pool Acquire Loop:**
   - Replace the hard-coded `3` slots with `compute_dynamic_ext_cli_slots()`!
   - Re-evaluate `dynamic_slots` on EVERY wait iteration inside `--pool-wait` so waiting jobs immediately notice freed RAM/slots OR smoothly throttle down if `heavy_model_loader.lock` is taken!
   - Acquire `slot_0.lock .. slot_{dynamic_slots-1}.lock` cleanly (100% backward-compatible with currently held `slot_0..2.lock` files from already-running `gpt-6.3-astra` jobs — DO NOT delete or break existing held lock files!).
   - Print `pool_cap=<dynamic_slots> (mem=<X.X>G load=<Y.Y> heavy=<idle|held>)` cleanly in `--dry-run` and launch summary lines, and update `--pool-wait` help string cleanly.
   - Add `--max-pool-slots` optional flag (`1..16`, default `8`, env `ALETHEIA_EXT_CLI_MAX_SLOTS`).
3. **Comprehensive Tests & Validation (`3x` R4 Parity + Strict Plugin Validation):**
   - Add thorough unit tests (in the plugin's test suite — zero bare `assert`s! Raise `AssertionError` explicitly so `-O` never strips checks!) covering ALL 8+ regimes above + live lock-slot contention + re-evaluation + backward compatibility with existing held `slot_0..2.lock` files!
   - Run tests under **3x R4 parity**: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
   - Verify `ext_worker_run.py --dry-run` reports `pool_cap=8` live on this machine right now (`MemAvailable ~19 GiB`).
   - Update `rules/AGENTS.md` concisely (replacing `max 3 concurrent peers` with `dynamic 1–8 peers` — verify `wc -c AGENTS.md` stays STRICTLY `< 24,000 B`!).
   - Run `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (if `agy` CLI is available) AND `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/epistemic_health_check.py` (or plugin's health/audit scripts) to confirm `0` regressions, `0` `__pycache__` (`PYCACHE=0`), `0` host-path leaks!
4. **Log `LPI-127` (`SOP-26`) Cleanly:**
   - Append `LPI-127` (`VERIFIED`, Option A applied + Option B/C recorded) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` (using relative paths / zero `[REDACTED_SECRET:unix_home_path]` leaks!).
5. **Receipt:**
   - Write concise receipt (`<=20L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi127_dynamic_cli_pool_receipt.txt` with `FILES_MODIFIED`, `LIVE_POOL_CAP_NOW`, `REGIME_TESTS_PASSED`, `R4_PARITY=PASS`, `AGENTS_MD_BYTES`, `PLUGIN_VALIDATE`, `HEALTH_CHECK`, `PYCACHE=0`, `HYGIENE=PASS`.
