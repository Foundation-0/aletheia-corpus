# Systemic Host Guard Hardening (`host_resource_guard.py`, SOP-26 / K-06)

Target file: `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` (and its existing unit test suite — locate via `rg` in `$HOME/.gemini/config/plugins/aletheia-research/` and `$HOME/Projects/expedition/`).

Root causes documented in `kaizen_delta_16/FINDINGS.md` & `SHUTDOWN_HANG_DIAGNOSIS_RECEIPT.md`:
1. `POOL_SPECS["lean"]` currently allows `max_slots: 2`, `default_min_mem_gib: 2.0`, `default_skip_proc_scan: True`, with NO mutual exclusion against `"heavy"` (GPU) and NO `lake` / `leanchecker` process detection. Running 2 concurrent Lean builds alongside heavy/ship workers caused `systemd-oomd` (`60.9/66.6 GiB` swap) + `3.3 GiB` `leanchecker` core dump.
2. `_GPU_RESET_SIGNAL_RE` (`line ~452`) lacks `0x62` / `GCx pre-requisite` / `Xid 119` / `Xid 154` GPU wedge detection patterns (from `nvidia-open-dkms 615.78.08` runtime D3 GSP wedge).

Requirements (CPU-only `CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO Lean builds):
1. Inspect `host_resource_guard.py` thoroughly (preserving full CLI backward compatibility for `ext_worker_run.py` and existing callers!).
2. Implement clean, minimal, fail-closed fixes:
   - Update `POOL_SPECS["lean"]`: `"max_slots": 1`, `"default_min_mem_gib": 12.0` (keep overrideable via `--min-mem-gib`), `"default_skip_proc_scan": False`.
   - Enforce **mutual exclusion between `"heavy"` and `"lean"` pools** cleanly (e.g., acquiring `"lean"` checks that `"heavy"` has 0 active locks/processes and vice versa, waiting cleanly under `--wait-seconds` or failing closed with a clear reason code `HEAVY_LEAN_CONFLICT` if `--wait-seconds 0`).
   - Add `"lake"` and `"leanchecker"` detection cleanly for `"lean"` / cross-pool process scanning (avoiding false positives on commands merely mentioning `lake` in a prompt/log path — inspect `argv[0]` / basename of executable!).
   - Expand `_GPU_RESET_SIGNAL_RE` to also detect `Xid 119`, `Xid 154`, `NVRM.*0x62`, `GCx pre-requisite`, `NV_ERR_TIMEOUT`, and add a lightweight non-blocking check helper (pure unit-testable, zero root/sudo required, fail-open if `/dev/kmsg` or `journalctl` unreadable).
3. Update / add comprehensive unit tests (ZERO bare `assert`s) covering:
   - `POOL_SPECS["lean"]` defaults (`max_slots == 1`, `default_min_mem_gib == 12.0`, `default_skip_proc_scan is False`)
   - `"heavy"` <-> `"lean"` cross-lock exclusion (in temp lock dir, never touching real live locks)
   - `lake` / `leanchecker` process basename matching without false positives on prompt/path strings
   - `_has_gpu_reset_signal` matching `Xid 119`, `Xid 154`, `NVRM ... 0x62`, `GCx pre-requisite`, `[GPU requires reset]` and rejecting normal healthy rows.
4. Run the test suite in ALL THREE isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and run `python3 -I -B host_resource_guard.py --check` / `--status` to verify live host compatibility (`rc=0`, `0` errors).
5. Write concise receipt (`<=25L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/HOST_GUARD_SOP26_PATCH_RECEIPT.md` with exact diff summary, `3x -I` test counts, and live `--status` output.
