# Brief: `council-s231-r1` — Blinded 2-CLI Non-Claude R1 Audit of `Track S231` (`track-s231-qa-selfdistill-k2/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULE: **ZERO Claude models** (RL/ZO/inference track!). Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 900` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s231_audit/r1/` containing ONLY `track-s231-qa-selfdistill-k2/` files (`chmod -R a-w`, zero `__pycache__`, zero weights).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): adversarial audit of:
   - Strict zero-label isolation in `LF_QA_CHOICE_KL` / `LF_QA_CHOICE_ENT` / `LF_QA_CHOICE_KL_WT2` (`LF_AST_iso=0`, zero test/label leakage), exact 4-choice `head_logprobs` computation (`KL0=0.0452`, `H0=0.1617`, `SNR kl=0.000/ent=0.705/kl+wt2=0.535`), `WT2 25.680 -> 24.875` (`-0.805`), `SUP_L_ANS` (`75.92%`), `R5_SHUF` (`75.46%`), `R5_NOISE` (`75.29%`), `R5_K1_ENT` rollback, `0 B` backprop, `144.5x` var cut, `Q-RGE2` (`0.0064` vs `0.0330`), and honest `FALSIFIED` (`KG-1..4=F/F/F/T`).
   - `PREREG.json` (`24e69a57`) vs `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` `--check` parity (strict JSON types, no `1e999->inf`, NVML energy fields + disclaimer, `0 B` teardown, `51` R5 probes, full AST checks, file I/O hygiene).
   - Classify strictly as `HIGH` / `MED` / `LOW` with exact file/line + minimal counterexample + structural tightening.
3. Also verify `6x -I --check`, `--cpu-selftest` (`51` R5), CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s231-qa-selfdistill-k2 --safety-scan --include-host-hygiene --strict-ancestors`.
4. Write blinded report to `$HOME/Projects/expedition/verification/reports/AUDIT-S231-QA-SELFDISTILL-R1.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s231_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, top findings, verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
