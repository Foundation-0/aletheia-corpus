# Task: Probe, Smoke-Test, and Register `hy4.1-flash` as Go-To Fast/Low-Cost Model

The PI has directed:
> "we also have a new go-to fast and low cost model to replace deepseek flash: hy4.1-flash now available on opencode hermes and commandcode (use commandcode first)."

## Required Steps
1. **Probe exact live model identifiers** across the three CLIs (NEVER print secrets/API keys!):
   - **Priority 1 — `commandcode` (`cmd`, v1.100.3):** Check how `commandcode` selects models (`commandcode --help`, `commandcode config`, local cache/installed binary strings if needed, or official CLI non-interactive run) to discover the EXACT valid slug for `hy4.1-flash` (e.g., `hy4.1-flash`, `tencent/hy4.1-flash`, `hy4-1-flash`, etc.). Run a real 1-shot non-interactive smoke test (`timeout 60 ...`) asking for `2+2` and verify HTTP 200 / real text response.
   - **Priority 2 — `opencode`:** Run `opencode models --refresh` (or inspect `opencode models` / config) to discover exact slugs (`opencode/hy4.1-flash*`, `opencode-go/hy4.1-flash*`, `opencode/hy4-flash-free`, etc.). Run a real 1-shot smoke test (`opencode run -m <slug> "Reply OK"`).
   - **Priority 3 — `hermes`:** Query `https://openrouter.ai/api/v1/models` (public endpoint, zero auth needed) and/or check `hermes` provider model listings for `hy4.1-flash` (`tencent/hy4.1-flash`, `tencent/hy4.1-flash:free`, etc.). Run a real 1-shot smoke test via `hermes` non-interactive mode (or `ext_worker_run.py --cli hermes ...`).
2. **Inspect & Update Aletheia Routing Files** (DO NOT touch `AGENTS.md` — it has only 6 bytes headroom below 24,000 B!):
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json`
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` (check if any hardcoded `deepseek-flash` defaults/aliases exist)
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (check CLI model allowlists / aliases / `commandcode` invocation flags!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md`
   Update these files cleanly so **`hy4.1-flash`** is our #1 fast/low-cost default replacing `deepseek-flash`, ordered **`commandcode` (1st) -> `opencode` (2nd) -> `hermes` (3rd)**, using ONLY verified working model IDs!
3. **Verify `ext_worker_run.py` & `select_pareto_model.py`:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` (check its CLI flags first) and verify `hy4.1-flash` on `commandcode` is selected for fast/low-cost/rote tasks.
   - Run a real 1-shot `ext_worker_run.py --cli commandcode --model <verified-slug> --read-only ...` smoke test to prove the wrapper works end-to-end!
   - Ensure `0` syntax errors, valid JSON in `model_pareto_db.json`, and `0` secrets leaked.
4. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/HY41_FLASH_RECEIPT.md` (`<= 35 lines`) containing:
   - Exact verified model slugs + live smoke-test status (`PASS`/`FAIL` + latency) for `commandcode`, `opencode`, and `hermes`.
   - Exact files modified + SHA-256 hashes + `select_pareto_model.py` & `ext_worker_run.py` test verdicts.
   - Any caveats (e.g., if one CLI hasn't exposed `hy4.1-flash` yet or uses a different alias).
