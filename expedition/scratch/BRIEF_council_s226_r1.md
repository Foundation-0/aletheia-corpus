# Brief: `council-s226-r1` — Blinded 2-CLI Non-Claude R1 Audit of `Track S226` (`track-s226-ddlog-zset-mean-lean/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Route strictly to **TWO independent external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash to avoid `VIBE_RC=3`).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse `1L/thm` rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s226_audit/r1/` containing ONLY `track-s226-ddlog-zset-mean-lean/` files (`chmod -R a-w`, zero `__pycache__`, zero `.lake`).
2. Clean prompt to BOTH CLIs: **ZERO model/vendor/tier/CLI names**, **ZERO internal IDs**, ask for adversarial line-by-line verification of:
   - All `24/24` Lean `4.36.0` theorems (tautologies, vacuous hypotheses, non-triviality of DDlog Z-set abelian group / bilinear join / `distinct` counterexample / `i64` overflow / neg cycle vs DAG / `0hq/mean` rational & Welford / `CoC` / heritage theorems, zero axioms, `VerifyAxioms.lean` coverage, `lakefile.toml` + `lake-manifest.json`).
   - Python exact verifier, R4/R5 tests, strict JSON `--check` parity (`type(a) is type(b)`, `allow_nan=False`, no bare `assert`s, no `float` smuggling, full `ast.walk`, workspace hygiene, live `#print axioms` verification).
   - Classify strictly as `HIGH` / `MED` / `LOW` with file/line + minimal counterexample + structural tightening.
3. Also verify `3x -I --check`, live `lake build` / `#print axioms` check if clean, and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s226-ddlog-zset-mean-lean --lean-audit --safety-scan`.
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S226-DDLOG-MEAN-R1.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS` on the report, clean up `$HOME/.cache/aletheia-snaps/s226_audit/` (`chmod -R u+w`, delete + `rmdir`).
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, top findings, verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
