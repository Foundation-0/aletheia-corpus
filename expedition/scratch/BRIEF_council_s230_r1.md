# Brief: `council-s230-r1` — Blinded 2-CLI Non-Claude R1 Audit of `Track S230` (`track-s230-hinged-anna-gpu/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULE: **ZERO Claude models**. Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s230_audit/r1/` containing ONLY `track-s230-hinged-anna-gpu/` files (`chmod -R a-w`, zero `__pycache__`).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): adversarial audit of:
   - Exact hinged spectral floor `lam * max(0, H_min - S_epi)^2` math, analytical `H_min` locking in `PREREG.json` (zero test-set peeking), 3-seed isolation (`101/202/303`), Probe 0 (`ANNA` vs `UNCON` vs `H6` vs `H10` vs `WS`), Task 1 (`H10 100% 3/3 @ 2250` vs `BASE 2617` vs `H6 s101 68%`), Task 2 (`H6 -35% MSE/-67% E_Dir/.231x r` vs `UNCON`, unit-grad MSE floor `~0.0025`), and honest `FALSIFIED` (`KG-1=T/KG-2=F/KG-3=F/KG-4=T`).
   - `PREREG.json` vs `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` `--check` parity (strict JSON types, no `1e999->inf`, NVML energy fields + disclaimer, `0 B` teardown, `32` R5 probes, full AST checks, file I/O hygiene).
   - Classify strictly as `HIGH` / `MED` / `LOW` with exact file/line + minimal counterexample + structural tightening.
3. Also verify `6x -I --check`, `--cpu-selftest`, CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s230-hinged-anna-gpu --safety-scan --include-host-hygiene --strict-ancestors`.
4. Write blinded report to `$HOME/Projects/expedition/verification/reports/AUDIT-S230-HINGED-ANNA-R1.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s230_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, top findings, verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
