# Brief: `council-s224-r2` — Blinded 2-CLI Non-Claude R2 Re-Audit of `Track S224` (`track-s224-silistack-600cell-lean/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s224_audit/r2/` containing ONLY `track-s224-silistack-600cell-lean/` files (`chmod -R a-w`, zero `__pycache__`, zero `.lake`).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): verify full closure of R1 **`S224-H1`** (explicit `V600` 600 centers, `V720 = V120 ∪ V600`, `qStarV720` in `Z[phi,sqrt(2)]^4`, `9423/10000 < 1/||q*||^2 < 9424/10000`, Machin+Taylor `cos^2(13.6) > 9447/10000` in Lean Thm 7 & Python), **`S224-M1..M5`**, and **`S224-L1..L8`**, AND confirm zero regressions, zero tautologies, zero axioms across all `24/24` pure-`Init` Lean `4.36.0` theorems (`packages=[]`), `30/30` R5, `263/263` `mutate`.
3. Also verify `3x -I --check`, `test_s224.py`, live Lean `lake build` + `leanchecker --fresh` + `VerifyAxioms` (cleaning `.lake` afterwards so disk stays clean), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s224-silistack-600cell-lean --lean-audit --allow-project-import S224 --safety-scan --scripts` (check exact lib name in `lakefile.toml`).
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S224-600CELL-ANNA-R2.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s224_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, closure counts, final R2 verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
