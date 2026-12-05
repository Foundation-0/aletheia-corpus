# Brief: Targeted Blinded R5 Verification (`SOP-11`) — `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ ddf331ea3579`)

## Mission
Run a fast, strict **targeted blinded 2-architecture R5 verification** confirming closure of the final **2 P1 + 3 P2** findings from `verification/reports/AUDIT_WAVE_B_ALETHEIA_R4_DEC04.md` (see `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R5_FIX_RECEIPT.md`) on `feat/cs33-cs34-cite-audit @ ddf331ea35792f7af365cced435bd2d2e241d3d7` inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`.

## Hard Guardrails (`SOP-11` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPO (`0` edits, `0` pushes, `0` PRs).**
- **External CLI Routing (2 non-Gemini architectures, `$0` flat-rate, fail-closed `rc=2` `scripts/ext_worker_run.py`):**
  1. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36 --max-wall-time 600`)
  (Optional tie-breaker: `hermes` CLI `tencent/hy4` if split.)
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r5/` containing the `8` R5-touched files (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!**
- **Verify:**
  - `P1-1`: indirect `/ca N G R` & `/CA N G R` resolver (top-level + `/ObjStm` + inline/indirect `/ExtGState`, fail-closed `<=0.05` or unresolvable/malformed).
  - `P1-2`: symmetric `normalize_guard_text_views` across `Cf`/`Cc`/`Lo`/`Mn` for CS-33, CS-34, & Zone-B.
  - `P2-1..3`: `write_lf_text` ancestor `O_DIRECTORY|O_NOFOLLOW`, `walk_regular_files_nofollow` `finally` fd cleanup, `diagnose.py` strict UTF-8 decoding.
  - Confirm `3x -I` `run_all.py 442/442`, `mutate 202/202 (100%)`, Lean `22/22 []` `RC=0`, `audit-check PASS`, zero P0/P1 regressions!
- **Deliverable & Handoff:**
  - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R5_DEC04.md` + `audit-check --safety-scan --include-host-hygiene` (`PASS`) + verify snapshot deleted.
  - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor summary, and exact R5 verdict (`PASS` or residual), then call `swarm_wait`.
