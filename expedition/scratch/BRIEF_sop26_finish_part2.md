# Finish SOP-26 Lossless Gate, Retire hy4-flash & Register opencode-go/subq-savant-1.5 (Part 2)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_sop26_lossless_gate_and_hy41.md` first for full requirements.
Part 1 ALREADY created:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py` (20,669 B) + symlink in `$HOME/.gemini/config/plugins/aletheia-research/scripts/lossless_coverage_gate.py`
- Updated `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (currently 23,337 B — keep strictly `< 24,000 B`!).

Your job is to inspect what Part 1 wrote, verify/harden it, and cleanly complete ALL remaining items:
1. **Verify & Harden `scripts/lossless_coverage_gate.py`:**
   - Check `py_compile`, `3x` `python3 -I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s, zero warnings).
   - Write comprehensive unit + real-corpus regression tests in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tests/test_lossless_coverage_gate.py` testing:
     (a) `harvest` on real EIM-1 `T^0` primary sources (`[REDACTED_SECRET:unix_home_path]/Projects/math0-sparse-event-coding-bounds/` `.lean` files + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/retro_checks.py` + `DAUGHTER_SITE_FORENSICS.md`),
     (b) `check` against current `math0_eim1_blog_wt` (`content/blog-eim1-mathematical-patterns` files) MUST fail closed (`rc != 0`, `SILENTLY_DROPPED > 0`),
     (c) `check` against a fixture where all items are `SHIPPED_VERBATIM`/`LINKED_WITH_FORMULA`/`EXPLICITLY_DEFERRED` passes (`rc == 0`, `SILENTLY_DROPPED == 0`),
     (d) `check-brief` rejects receipt-only briefs and accepts `T^0`-grounded briefs.
   - Run `pytest` or `unittest` with `python3 -I -B` and verify 100% pass.
2. **Wire Telemetry into `kaizen_mechanical_sync.py`:**
   - Add a lightweight read-only check in `$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` reporting count of `T0_CLAIMS_LEDGER.jsonl` ledgers and any unresolved `SILENTLY_DROPPED > 0` flags without slowing runtime. Test `--skip-corpus --dry-run`.
3. **Retire `hy4-flash` Permanently (`LPI-346`) & Register Live `opencode-go/subq-savant-1.5`:**
   - In `$HOME/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json`, `scripts/select_pareto_model.py`, and `scripts/ext_worker_run.py`:
     - Retire ALL `hy4-flash` variants (`opencode/hy4-flash-free`, `opencode-go/hy4-flash`, `tencent/hy4-flash`, `hy4-flash:free`) and add a fail-closed routing guard in `ext_worker_run.py` blocking any `hy4-flash` (while keeping `tencent/hy4.1-flash` and `hy4.1-flash` active and P1!).
     - Mark `hermes/subquadratic/subq-savant-1.5` as `status: "unavailable_nous_404"` (Nous Portal returned HTTP 404 on 2026-12-25) and add **`opencode-go/subq-savant-1.5`** as the active 4M-context sweep entry in `model_pareto_db.json` AND allow `opencode-go/subq-savant-1.5` in `ext_worker_run.py` `routing_guard` (strictly for 4M retroactive sweeps!).
     - Also ensure `ext_worker_run.py` kills its entire process group (`start_new_session=True` + `os.killpg` on `SIGTERM`/timeout) so cancelling a wrapper task NEVER leaves orphan CLI child processes (fixing the exact `kaizen-delta-19` PID 911468 finding!).
   - Verify `select_pareto_model.py`, `ext_worker_run.py` routing guard tests (test `hy4-flash` -> blocked `rc=2`, `tencent/hy4.1-flash` -> allowed, `opencode-go/subq-savant-1.5` -> allowed), `3x -I -B`, and `agy plugin validate --strict` (if installed) + `aletheia diagnose`.
4. **Update Living Ledgers (`SOP-7` / `SOP-26`):**
   - Log `LPI-346` (Root Cause + Option A implemented & verified + Option B & Option C alternates + `hy4-flash` retirement + `opencode-go/subq-savant-1.5` migration + process-group kill fix) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`.
   - Keep `AGENTS.md` strictly `< 24,000 B`.
5. **Write Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP26_LOSSLESS_GATE_RECEIPT.md` (`<=35` lines) with exact file paths, SHA-256 hashes, test pass counts, real EIM-1 regression counts (`harvested`, `silently_dropped` on current blog), `AGENTS.md` byte size, and `ext_worker_run.py` guard verification outputs.
