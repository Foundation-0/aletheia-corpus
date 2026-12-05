# Mission: Targeted R8 Blinded Confirmation (`SOP-11` / `SOP-11b`) — Live `Foundation-0/aletheia#146 @ ad8ea09b7bb4`

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULES:
- **ZERO Claude (`H4`)** — use ONLY `qwen` (`qwen4-max`, `--max-session-turns 36 --max-wall-time 600`) and `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) via `scripts/ext_worker_run.py`.
- **ZERO model/vendor/tier/CLI names inside audit prompts!** Record CLI/model names ONLY in the report and `AUDIT_LOG.md`.
- Snapshot `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (`feat/cs33-cs34-cite-audit @ ad8ea09b7bb4`) into ONE dir `$HOME/.cache/aletheia-snaps/aletheia_r8_audit/` and delete + `rmdir` post-verdict.

## Scope (Delta Only: `643d7b5ada44 -> ad8ea09b7bb4`)
- Verify closure of R7 `P1-1` (`_seek_raw_for_vis` O(need) cursor + `>16`-char hidden collapse), `P1-2` (`scan_unicode_counts` single-pass Counter + `>64`-mark translate collapse), `test_28`/`test_29`, and P2-1/P2-6/P2-7 fixes, with ZERO new P0/P1 regressions (correctness, bypass resistance, RAM `<10 MB`, linear timing).
- Independently verify `3x -I` `run_all.py` (`449/449`), `207/207` `mutate`, Lean `4.36.0` `leanchecker --fresh RC=0`, `audit-check --safety-scan --include-host-hygiene PASS`, and check `gh pr checks 146 -R Foundation-0/aletheia`.

## Post-Verdict Action (`SOP-11b`)
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R8_DEC04.md` and log summary line to `verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/aletheia_r8_audit/`.
- If **UNANIMOUS `PASS` (`P0=0 | P1=0`)**: post concise `[BLINDED PASS]` verification comment on `Foundation-0/aletheia#146` (standalone `gh pr comment`, ZERO model/CLI/internal IDs in public GitHub comments!).
- If **ANY `P0`/`P1` FOUND**: report exact file:line for hotfix.
- Post `<=8L / <=1,500 B` `[done]` to `@coordinator`, then `swarm_wait`.
