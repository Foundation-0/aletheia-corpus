# Brief: `council-s229-r2` — Blinded 2-CLI Non-Claude R2 Re-Audit of `Track S229` (`track-s229-anna-epijepa-gpu/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULE: **ZERO Claude models**. Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s229_audit/r2/` containing ONLY `track-s229-anna-epijepa-gpu/` files (`chmod -R a-w`, zero `__pycache__`).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): verify closure of ALL R1 findings (`S229-M1`, `S229-M2`, `S229-L1..L10`) and zero regressions or new `HIGH`/`MED` defects, confirming `PREREG.json` (`d097472b`) and raw GPU outcomes (`5ebbcf46`) remain verbatim and honest `FALSIFIED` (`KG-1..4=T/T/F/T`, seed `303` regression surfaced) holds!
3. Also verify `6x -I --check`, `--cpu-selftest` (`40/40` R5), CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s229-anna-epijepa-gpu --safety-scan --include-host-hygiene --strict-ancestors`.
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S229-ANNA-EPIJEPA-R2.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s229_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, closure counts, final R2 verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
