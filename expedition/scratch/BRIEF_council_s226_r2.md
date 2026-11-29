# Brief: `council-s226-r2` — Blinded 2-CLI Non-Claude R2 Re-Audit of `Track S226` (`track-s226-ddlog-zset-mean-lean/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Route strictly to **TWO independent external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s226_audit/r2/` containing ONLY `track-s226-ddlog-zset-mean-lean/` files (`chmod -R a-w`, zero `__pycache__`, zero `.lake`).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): verify complete closure of R1 `S226-M1` (`220/220` unique CoC AST pairs, `56/56` unique proved ASTs) and `L1..L9` (`negCyclePeriod`/`stratifiedDagNodes`/`kashiSexaBase` wired, `CoCHasSort` var/app/conv, `ddlogNaiveDistinctWeight(0)=0`, `denseRange1ToAux`, T11/T15, full bin64 `naive_scaled_var_bin64=0`, diamond-safe `verify_pr725_lineage`, `re.compile`, `_c15/_c20/_c21`) AND verify zero regressions, zero tautologies, zero axioms across all `24/24` pure-`Init` Lean `4.36.0` theorems (`packages=[]`), `24/24` R5, `253/253` mutate.
3. Also verify `3x -I --check`, `--test`, live Lean `lake build` + `VerifyAxioms` (cleaning `.lake` afterwards so disk stays clean), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s226-ddlog-zset-mean-lean --lean-audit --safety-scan --strict-ancestors`.
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S226-DDLOG-MEAN-R2.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, and clean up `$HOME/.cache/aletheia-snaps/s226_audit/` (`chmod -R u+w`, delete + `rmdir`).
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, R1 closure status, verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
