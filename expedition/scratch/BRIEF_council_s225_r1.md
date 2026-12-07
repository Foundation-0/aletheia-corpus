# Brief: `council-s225-r1` — Blinded 2-CLI Non-Claude R1 Audit of `Track S225` (`track-s225-kv-600cell-paley-had16/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULE: **ZERO Claude models** (RL/quantization/inference track!). Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash to avoid `VIBE_RC=3`).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse findings rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s225_audit/r1/` containing ONLY `track-s225-kv-600cell-paley-had16/` files (zero `__pycache__`, zero weights, `chmod -R a-w` before running CLIs).
2. Clean prompt to BOTH CLIs: **ZERO model/vendor/tier/CLI names**, **ZERO internal IDs**, ask for adversarial line-by-line audit of:
   - Exact math & implementation of `0-bpw` linear-RoPE `k_bias` separation, Full-128D `H_8 ⊗ Had.16.3`, Paley-128 `Q_128` (`Q^T Q = I`), `V120`/`V720` 600-cell codebooks & effective `bpw` accounting, `18°` vs `22.24°` / `13.52°` vs `13.89°` & `Delta=6` pruning mass computation.
   - `PREREG.json` vs `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` `--check` parity (strict JSON type checks, zero hardcoded `True`, honest `KG1=F`/`KG4=F` reporting, NVML energy fields & disclaimer, `0 B` teardown, R4/R5 controls, file I/O safety).
   - Classify every defect strictly as `HIGH` / `MED` / `LOW` with exact file/line + minimal counterexample + structural tightening.
3. Also verify `3x -I --check` and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s225-kv-600cell-paley-had16 --safety-scan`.
4. Synthesize blinded dual-CLI audit report to `$HOME/Projects/expedition/verification/reports/AUDIT-S225-KV-SHOWDOWN-R1.md` (with full provenance in the report & append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`), verify `audit-check` PASS on the report, then clean up `$HOME/.cache/aletheia-snaps/s225_audit/` (`chmod -R u+w`, delete + `rmdir`).
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with `H/M/L` counts per CLI, top findings, verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
