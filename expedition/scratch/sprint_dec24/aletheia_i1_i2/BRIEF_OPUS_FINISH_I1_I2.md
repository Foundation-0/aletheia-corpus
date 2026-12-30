# Finish & Verify Aletheia Upgrade Invariants I1 and I2 (Continuation Pass)

Strictly pure deterministic Python & Lean orchestration (ZERO ML/RL/LLM/quant/inference code).

Context: The previous pass already implemented `I1` (`post_compaction_reanchor.py`, `crystal_formula_check.py`, `test_reanchor_i1.py`) and nearly finished `I2` (`aletheia/claims_lock.py`, `tests/test_aletheia_cli.py`, `planted_faults_probe.json`, `probe.claims.lock.json` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i1_i2/`), timing out right at the final test-writing / verification step.

## Required Steps (DO NOT redo completed work — inspect, finish any incomplete edit in `tests/test_aletheia_cli.py` or `claims_lock.py`, verify, and write receipt!)
1. **Verify I1 (`post_compaction_reanchor.py` + `crystal_formula_check.py`):**
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i1_i2/test_reanchor_i1.py` across all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
   - Run `post_compaction_reanchor.py` directly on the live crystal (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md`) & ledger (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`) and verify:
     - `'## Slot 4' in out`, `'## Slot 5' in out`, `'LPI-' in out`, UTF-8 byte length `<= 2900` (for crystal slice), and `p95 latency < 50 ms` over 20 runs!
   - Run `crystal_formula_check.py` in normal mode and confirm exit 0 + size telemetry.
   - Run `agy plugin validate` (check exact flags for strict validation on `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research`) and confirm 0 errors.
2. **Finish & Verify I2 (`aletheia-s168-velocity-engine` `claims_lock.py` + `tests/test_aletheia_cli.py`):**
   - Inspect `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine diff aletheia/claims_lock.py tests/test_aletheia_cli.py`.
   - Complete any unfinished unit test in `tests/test_aletheia_cli.py` (do NOT revert unrelated pre-existing modified files in that repo!).
   - Verify `native_decide` planted fault is rejected as `NONSTANDARD_AXIOM` (`Lean.ofReduceBool`), and `export_mutation` (`natVal + 1` on real exported declaration) is rejected by secondary kernel (or honestly reports `SKIP` if secondary kernel/exporter is absent — never `PASS` on skip!).
   - Run the full relevant test suite (`PYTHONPATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m pytest ...` or `unittest`) + R4 3-mode `py_compile` (`-B`, `-O -B`, `-B -W error`) on `aletheia/claims_lock.py` and `tests/test_aletheia_cli.py`.
   - Clean up any `__pycache__` created inside modified repos if any, while keeping `scratch/sprint_dec24/aletheia_i1_i2/` artifacts intact.
3. **Write Receipt (`<= 40 lines`)** to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i1_i2/OPUS_I1_I2_RECEIPT.md`
   containing:
   - `# VERDICT: PASS` (or `PARTIAL` / `FAIL` with exact cause)
   - I1 exact numbers (`slot4_present`, `slot5_present`, `lpi_present`, `slice_bytes`, `p95_ms`, R4 3-mode RC, `agy plugin validate` RC)
   - I2 exact numbers (`native_decide` fault result, `export_mutation` fault result, test suite pass/fail counts, R4 3-mode RC)
   - Exact list of modified files (distinguishing files edited by this task vs pre-existing dirty files in `aletheia-s168-velocity-engine`).
