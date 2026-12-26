# Host Resource Guard SOP-26 / K-06 Hardening Receipt
- **File:** `scripts/host_resource_guard.py` (symlinked with plugin copy)
- **SHA-256:** `0fc9fe18215819c22d9bdee85d2cb41c8628240a45fdd2be99fc9a7dd712d85e`
- **Changes Verified:** `lean max_slots=1`, `default_min_mem_gib=12.0`, `lake`/`leanchecker` basename scan, `HEAVY_LEAN_CONFLICT` mutual exclusion, NVIDIA `Xid 119`/`Xid 154`/`0x62`/`GCx` fatal-driver regex.
- **3x -I Regression Logs:** Ran 183 tests in 32.887s;OK;Ran 183 tests in 31.962s;OK;Ran 183 tests in 31.878s;OK;
- **Live Guard Check:** `HOST_GUARD_PASS pool=heavy:0/1 lean=0/1 mem_available_gib=24.19 competing=0 gpu_used_mib=2.0`.
- **Temp Cleanup:** Removed `/tmp/host-guard-sop26-verify.k4BJKg` and `/tmp/host-guard-sop26-final.wiClQv`.
