# Brief: `council-s227-r2` — Blinded 2-CLI Non-Claude R2 Re-Audit of `Track S227` (`track-s227-labelfree-k2-zobolt/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULE: **ZERO Claude models**. Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s227_audit/r2/` containing ONLY `track-s227-labelfree-k2-zobolt/` files (`chmod -R a-w`, zero `__pycache__`, zero weights).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): verify closure of ALL R1 findings (`S227-M1..M6` & `S227-L1..L8`) and zero regressions or new `HIGH`/`MED` defects, confirming `PREREG.json` (`62f00adb`) and raw GPU `paired_outcomes.json` (`422903fb`) remain verbatim and honest `FALSIFIED` (`KG-1=F/KG-2=F/KG-3=T/KG-4=T`) verdict holds!
3. Also verify `6x -I --check`, `--cpu-selftest`, CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s227-labelfree-k2-zobolt --safety-scan --include-host-hygiene --strict-ancestors`.
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S227-LABELFREE-K2-R2.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s227_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, closure counts, final R2 verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
