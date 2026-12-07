# Brief: `council-s228-r2` — Blinded 2-CLI Non-Claude R2 Re-Audit of `Track S228` (`track-s228-hexagon-echelon-lean/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Route strictly to **TWO independent external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s228_audit/r2/` containing ONLY `track-s228-hexagon-echelon-lean/` files (`chmod -R a-w`, zero `__pycache__`, zero `.lake`).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): verify full closure of R1 `S228-M1` (dynamic 2×2-minor `rank_witness`, Lean `T21` nonzero 2×2 minor + `mat3Rank=2`, R5 rank-1 test), `S228-M2` (non-vacuous `ZSqrt2` ring in Lean `T23`), and `S228-L1..L6`, AND confirm zero regressions, zero tautologies, zero axioms across all `24/24` pure-`Init` Lean `4.36.0` theorems (`packages=[]`), `28/28` R5, `194/194` `mutate`.
3. Also verify `3x -I --check`, `--test`, live Lean `lake build` + `leanchecker --fresh` + `VerifyAxioms` (cleaning `.lake` afterwards so disk stays clean), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s228-hexagon-echelon-lean --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`.
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S228-HEXAGON-ECHELON-R2.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s228_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, closure counts, final R2 verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
