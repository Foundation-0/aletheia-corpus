# Brief: `council-s225-r2` — Blinded 2-CLI Non-Claude R2 Re-Audit of `Track S225` (`track-s225-kv-600cell-paley-had16/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULE: **ZERO Claude models**. Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s225_audit/r2/` containing ONLY `track-s225-kv-600cell-paley-had16/` files (`chmod -R a-w`, zero `__pycache__`).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): verify full closure of all prior R1 findings (`M1..M3` + `L1..L9`: NVML/SQNR/cal/arm token sum, `>0.5 GiB` VRAM floor, `_validate_calibrated_centroids`, `quant_calls_breakdown`/`arc_L_ans_vec`, temp ordering, SLQW KG-3 chord, AST hardening, NVML `__enter__`/Lock, SafeTensors `fstat`/shape/SHA, PREREG literals, Lloyd tie, SLQW bias docs) AND verify zero regressions or new `HIGH`/`MED` defects, confirming raw GPU measurements (`f4b13bf8f940`) and honest `FALSIFIED` (`KG-1=F/KG-2=T/KG-3=T/KG-4=F`) verdict remain verbatim!
3. Also verify `3x -I --check` and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s225-kv-600cell-paley-had16 --safety-scan --include-host-hygiene --strict-ancestors`.
4. Synthesize blinded R2 report to `$HOME/Projects/expedition/verification/reports/AUDIT-S225-KV-SHOWDOWN-R2.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, and clean up `$HOME/.cache/aletheia-snaps/s225_audit/` (`chmod -R u+w`, delete + `rmdir`).
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, closure status, final R2 verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
