# Brief: `council-s228-r1` — Blinded 2-CLI Non-Claude R1 Audit of `Track S228` (`track-s228-hexagon-echelon-lean/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Route strictly to **TWO independent external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse `1L/thm` rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s228_audit/r1/` containing ONLY `track-s228-hexagon-echelon-lean/` files (`chmod -R a-w`, zero `__pycache__`, zero `.lake`).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): adversarial verification of:
   - All `24/24` pure-`Init` Lean `4.36.0` theorems (`12` HexagonMath eighth-turn $R$/$\mathbb{Q}(\sqrt{3})$/cutoff $-\frac{4}{3}h_2^{\mathrm{Coul}}$/Delsarte-Mellin LP/Gauss-sum Paley; `9` Echelon fraction-free/rank-preserving/step-bound/nullspace; `3` Al-Samaw'al/Al-Kāshī): zero tautologies, zero vacuous premises, zero axioms (`packages=[]`), `VerifyAxioms.lean` coverage, `lakefile.toml` + `lake-manifest.json`.
   - Python exact verifier, R4/R5 tests (`24/24` R5 must-fail, zero self-throws/range masks), strict JSON `--check` parity (`type(a) is type(b)`, `allow_nan=False`, zero `float`/bare `assert`s, full `ast.walk`, workspace hygiene, live `#print axioms` verification).
   - Classify strictly as `HIGH` / `MED` / `LOW` with exact file/line + minimal counterexample + structural tightening.
3. Also verify `3x -I --check`, `--test`, live Lean `lake build` + `leanchecker --fresh` + `VerifyAxioms` (cleaning `.lake` afterwards so disk stays clean), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s228-hexagon-echelon-lean --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`.
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S228-HEXAGON-ECHELON-R1.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s228_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, top findings, verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
