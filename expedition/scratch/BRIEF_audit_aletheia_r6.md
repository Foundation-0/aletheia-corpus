# Brief: Targeted Blinded R6 Verification (`SOP-11`) — `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ ee0456ba`)

## Mission
Run a fast, strict **targeted blinded 2-architecture R6 verification** confirming closure of the `1 P0 + 1 P1 + 8 P2` findings from `verification/reports/AUDIT_WAVE_B_ALETHEIA_R5_DEC04.md` (see `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R6_FIX_RECEIPT.md`) on `feat/cs33-cs34-cite-audit @ ee0456ba0ed761da84ba508d9f84dce13ad90da0` inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`.

## Hard Guardrails (`SOP-11` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPO (`0` edits, `0` pushes, `0` PRs).**
- **External CLI Routing (2 non-Gemini architectures, `$0` flat-rate, fail-closed `rc=2` `scripts/ext_worker_run.py`):**
  1. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36 --max-wall-time 600`)
  (Optional tie-breaker: `hermes` CLI `tencent/hy4` if split.)
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r6/` containing the `8` R6-touched files (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!**
- **Verify Closure:**
  - `P0-1`: RLE 4-class `<=16` `O(N)` views + `O(N)` DP hidden-boundary resegmentation catches `5-Mn`, `>8-Mn`, `5-Cf`, `5-Mn+Cf+Cc+Lo` across Zone-B, CS-33, CS-34 without false positives on benign multilingual/math; `2M` NULs peak RAM `~4 MB`.
  - `P1-1`: single-pass `O(N)` obj index + `O(1)` `alpha_cache` executes `1,000` `/ca` refs in `<0.5s` (measured `0.035s`).
  - `P2-1..8` closed + `3x -I` `run_all 445/445`, `mutate 205/205 (100%)`, Lean `22/22 []` `RC=0`, `audit-check PASS`.
- **Deliverable & Handoff:**
  - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R6_DEC04.md` + `audit-check --safety-scan --include-host-hygiene` (`PASS`) + verify snapshot deleted.
  - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor summary, and exact R6 verdict (`PASS` or residual), then call `swarm_wait`.
