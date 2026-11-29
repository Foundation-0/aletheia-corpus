# Brief: `council-s227-r1` — Blinded 2-CLI Non-Claude R1 Audit of `Track S227` (`track-s227-labelfree-k2-zobolt/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULE: **ZERO Claude models** (RL/ZO/inference track!). Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s227_audit/r1/` containing ONLY `track-s227-labelfree-k2-zobolt/` files (`chmod -R a-w`, zero `__pycache__`, zero weights).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): adversarial audit of:
   - Exact zero-label isolation on `LF_WT2_NLL` / `LF_SELF_KL` / `LF_HYBRID` (zero test-set leakage, why `LF_SELF_KL` had `||theta||=0` — check if real flat KL gradient or bug!), `SUP_L_ANS` (`76.75%`), `R5_NOISE` (`61.00%`), `R5_K1_LF` (`74.08%`), `R5_QRGE1` bias (`0.0392` vs `0.0004`), `0 B` backprop (`0` `.backward()`/`autograd.grad` calls), `239.8x` variance reduction, `2x2` loop interaction (`+0.46pp`).
   - `PREREG.json` vs `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` `--check` parity (strict JSON types, honest `FALSIFIED` `KG-1=F/KG-2=F/KG-3=T/KG-4=T`, NVML energy fields + disclaimer, `0 B` teardown, `26` R5 probes, file I/O safety, AST checks).
   - Classify strictly as `HIGH` / `MED` / `LOW` with exact file/line + minimal counterexample + structural tightening.
3. Also verify `3x -I --check`, `--cpu-selftest`, CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s227-labelfree-k2-zobolt --safety-scan --include-host-hygiene --strict-ancestors`.
4. Write blinded report to `$HOME/Projects/expedition/verification/reports/AUDIT-S227-LABELFREE-K2-R1.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s227_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, top findings incl. `LF_SELF_KL ||theta||=0` diagnosis, verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
