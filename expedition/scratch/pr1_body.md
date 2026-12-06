Three small gaps sit on `main` right now, and each one fails quietly in the wrong environment:

1. **`pyproject.toml` declares `Apache-2.0`, but the repository root has no `LICENSE` file**, so GitHub reports the repository license as unset. Adding the standard Apache License 2.0 text at `LICENSE` aligns the repository metadata with `pyproject.toml`.
2. **`soko_mcp/oracle.py` line 872 checks the Part II blocked-cancel baseline with a bare `assert b_clean.obj[1][4] == "O"`**, which disappears completely under `python3 -O`. If the clean oracle ever regresses on that vector while running optimized, `run_planted_bug_audit()` skips the baseline check instead of rejecting it. Replacing it with an explicit `FAILED_BASELINE` return matches the other baseline checks right above it in `run_planted_bug_audit()` and keeps zero bare `assert` statements across `soko_mcp/`, `mde_soko/`, `tracks/`, and `tools/`.
3. **`mde_soko/compiler.py` (line 479) and `mde_soko/harvester.py` bind `np = None` when `numpy` is absent, then call `np.load(...)` and `np.ascontiguousarray(...)` without checking**, raising `AttributeError: 'NoneType' object has no attribute 'load'` instead of an import error. Adding `_require_numpy()` raises `ModuleNotFoundError` (an `ImportError` subclass) with a clear message before touching disk, while pure-stdlib certificate and WFSL verification functions keep working without `numpy`. Wrapping `np.load(...)` in a context manager also closes the `NpzFile` handle cleanly under `-W error`.

Because `soko_mcp/oracle.py` is inside the locked TCB manifest, this PR also updates `SHA256SUMS` via `python3 -m soko_mcp.integrity --write` and refreshes `mde_soko/spec/lineage.json` along with the four lineage-bound P2-B metadata files (`soko-eval.p2b.binding.json`, `soko-eval.p2b.f16.gguf`, `soko-eval.p2b.warp_bundle.json`, `soko-eval.p2b.wmcp_meta.json`), following the same lineage-refresh pattern as `6f891c2`. The compiled factors, factor digests (`2606b178...`), certificate (`aae2c30c...`), and all three `.wfsl` slabs are unchanged.

### Verification

- `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `tests/test_hygiene_guards_license.py`: `5/5` pass on both Python 3.14 (no `numpy`) and Python 3.12 (with `numpy`).
- `python3 -B -m soko_mcp.integrity`: `21/21` verified.
- `audit_builtin_soko_oracles()`: `LINT_PASS`, `distinct_alpha_skeleton: true`, `0` findings.
- `python3 -B -m mde_soko verify`: `ok: true` (`9/9` zero-byte re-derivation, Plane 1 lineage `ok: true`).
- `tests/test_mde_soko.py` under `-O -B` and `-B -W error`: `9/9` pass.
- Core suites (`test_hygiene_guards_license`, `test_mde_soko`, `test_blocking_fixes`, `test_integrity`, `test_evidence_boundary`, `test_f04_close`, `test_lean4_auditor`, `test_v04_foundation0_synthesis`, `test_mcp_server`): `78/78` pass.
